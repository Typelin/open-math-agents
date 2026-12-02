import OMAReductions.R_Erdos1029_erdos_1029_R2_H1_R2

/-!
# Uniform Hypergeometric Vertex-Subsampling for Monochromatic `k`-Cliques

Double-counting monochromatic `k`-cliques over all `m`-element vertex subsets of `Fin M`
yields an induced `m`-vertex subgraph with at most `B` monochromatic `k`-cliques.
-/

-- Credit: @Typelin

open Finset SimpleGraph
open scoped Classical

private lemma card_supersets_eq_choose {M m k : ℕ} (hkm : k ≤ m)
    (S : Finset (Fin M)) (hS : S.card = k) :
    (((Finset.univ : Finset (Fin M)).powersetCard m).filter (fun T => S ⊆ T)).card =
      (M - k).choose (m - k) := by
  have hsub :
      (((Finset.univ : Finset (Fin M)) \ S).powersetCard (m - k)).card =
        (M - k).choose (m - k) := by
    rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ S),
      Finset.card_univ, Fintype.card_fin, hS]
  rw [← hsub]
  refine Finset.card_bij (fun T _ => T \ S) ?_ ?_ ?_
  · intro T hT
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hT
    rw [Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [Finset.mem_sdiff] at hx ⊢
      exact ⟨Finset.mem_univ x, hx.2⟩
    · rw [Finset.card_sdiff_of_subset hT.2, hT.1.2, hS]
  · intro T₁ hT₁ T₂ hT₂ heq
    rw [Finset.mem_filter] at hT₁ hT₂
    calc
      T₁ = (T₁ \ S) ∪ S := (Finset.sdiff_union_of_subset hT₁.2).symm
      _ = (T₂ \ S) ∪ S := by rw [heq]
      _ = T₂ := Finset.sdiff_union_of_subset hT₂.2
  · intro R hR
    rw [Finset.mem_powersetCard] at hR
    have hdisj : Disjoint R S := by
      rw [Finset.disjoint_left]
      intro x hxR hxS
      exact (Finset.mem_sdiff.mp (hR.1 hxR)).2 hxS
    refine ⟨R ∪ S, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.subset_union_right⟩
      rw [Finset.card_union_of_disjoint hdisj, hR.2, hS]
      omega
    · rw [Finset.union_sdiff_cancel_right hdisj]

private lemma sum_filter_subset_eq {M m k : ℕ} (hkm : k ≤ m)
    (ℳ : Finset (Finset (Fin M))) (hℳ : ∀ S ∈ ℳ, S.card = k) :
    ∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard m,
        (ℳ.filter (fun S => S ⊆ T)).card =
      ℳ.card * (M - k).choose (m - k) := by
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  calc
    ∑ S ∈ ℳ, ∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard m, (if S ⊆ T then 1 else 0)
        = ∑ S ∈ ℳ, (((Finset.univ : Finset (Fin M)).powersetCard m).filter (fun T => S ⊆ T)).card := by
            simp_rw [Finset.card_filter]
    _ = ∑ S ∈ ℳ, (M - k).choose (m - k) :=
          Finset.sum_congr rfl (fun S hS => card_supersets_eq_choose hkm S (hℳ S hS))
    _ = ℳ.card * (M - k).choose (m - k) := by simp

private lemma clique_comap_iff {α β : Type*} (H : SimpleGraph β) (f : α ↪ β) (S : Finset α) :
    (H.comap f).IsClique (S : Set α) ↔ H.IsClique ((S.map f : Finset β) : Set β) := by
  constructor
  · intro h x hx y hy hxy
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx hy
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨v, hv, rfl⟩ := hy
    have huv : u ≠ v := fun hEq => hxy (congrArg f hEq)
    exact h hu hv huv
  · intro h u hu v hv huv
    apply h
    · simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe]
      exact ⟨u, hu, rfl⟩
    · simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe]
      exact ⟨v, hv, rfl⟩
    · exact f.injective.ne huv

private lemma compl_comap_eq {α β : Type*} (H : SimpleGraph β) (f : α ↪ β) :
    (H.comap f)ᶜ = Hᶜ.comap f := by
  ext u v
  simp only [SimpleGraph.compl_adj, SimpleGraph.comap_adj]
  exact ⟨fun ⟨hne, hna⟩ => ⟨f.injective.ne hne, hna⟩,
    fun ⟨hne, hna⟩ => ⟨fun h => hne (congrArg f h), hna⟩⟩

theorem OMA.solution : OMA.R_Erdos1029_erdos_1029_R2_H1_R2.H1 := by
  intro M m k B H hkm hmM hdens
  let ℳ : Finset (Finset (Fin M)) :=
    ((Finset.univ : Finset (Fin M)).powersetCard k).filter
      (fun S : Finset (Fin M) =>
        H.IsClique (S : Set (Fin M)) ∨ Hᶜ.IsClique (S : Set (Fin M)))
  let 𝒰 : Finset (Finset (Fin M)) := (Finset.univ : Finset (Fin M)).powersetCard m
  have hℳcard : ∀ S ∈ ℳ, S.card = k := fun S hS =>
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
  have h𝒰card : 𝒰.card = M.choose m := by
    simp [𝒰, Finset.card_powersetCard]
  have hdouble : ∑ T ∈ 𝒰, (ℳ.filter (fun S => S ⊆ T)).card = ℳ.card * (M - k).choose (m - k) :=
    sum_filter_subset_eq hkm ℳ hℳcard
  have hbinom : M.choose m * m.choose k = M.choose k * (M - k).choose (m - k) := by
    simpa [Nat.mul_comm] using (Nat.choose_mul (n := M) (k := m) (s := k) hkm)
  have hsum_le : ∑ T ∈ 𝒰, (ℳ.filter (fun S => S ⊆ T)).card ≤ 𝒰.card * B := by
    have hmul :
        M.choose k * ∑ T ∈ 𝒰, (ℳ.filter (fun S => S ⊆ T)).card ≤ M.choose k * (𝒰.card * B) := by
      rw [hdouble]
      calc
        M.choose k * (ℳ.card * (M - k).choose (m - k))
            = (M.choose k * (M - k).choose (m - k)) * ℳ.card := by ring
        _ = (M.choose m * m.choose k) * ℳ.card := by rw [← hbinom]
        _ = M.choose m * (m.choose k * ℳ.card) := by ring
        _ ≤ M.choose m * (B * M.choose k) := Nat.mul_le_mul_left _ hdens
        _ = M.choose k * (𝒰.card * B) := by rw [h𝒰card]; ring
    exact Nat.le_of_mul_le_mul_left hmul (Nat.choose_pos (hkm.trans hmM))
  have h𝒰pos : 0 < 𝒰.card := by
    rw [h𝒰card]
    exact Nat.choose_pos hmM
  have hexT : ∃ T ∈ 𝒰, (ℳ.filter (fun S => S ⊆ T)).card ≤ B := by
    by_contra! hall
    have hge : 𝒰.card * (B + 1) ≤ ∑ T ∈ 𝒰, (ℳ.filter (fun S => S ⊆ T)).card := by
      calc
        𝒰.card * (B + 1) = ∑ _T ∈ 𝒰, (B + 1) := by simp
        _ ≤ ∑ T ∈ 𝒰, (ℳ.filter (fun S => S ⊆ T)).card :=
            Finset.sum_le_sum (fun T hT => Nat.succ_le_of_lt (hall T hT))
    have : 𝒰.card * (B + 1) ≤ 𝒰.card * B := hge.trans hsum_le
    nlinarith
  obtain ⟨T, hT𝒰, hTle⟩ := hexT
  have hTcard : T.card = m := (Finset.mem_powersetCard.mp hT𝒰).2
  let e : Fin m ≃ T := (Fintype.equivFinOfCardEq (by simpa [Fintype.card_coe] using hTcard)).symm
  let f : Fin m ↪ Fin M := ⟨fun i => (e i).val, fun i j hij => e.injective (Subtype.ext hij)⟩
  refine ⟨H.comap f, ?_⟩
  let 𝒢 : Finset (Finset (Fin m)) :=
    ((Finset.univ : Finset (Fin m)).powersetCard k).filter
      (fun S : Finset (Fin m) =>
        (H.comap f).IsClique (S : Set (Fin m)) ∨ (H.comap f)ᶜ.IsClique (S : Set (Fin m)))
  have hcard_le : 𝒢.card ≤ (ℳ.filter (fun S => S ⊆ T)).card := by
    refine Finset.card_le_card_of_injOn (fun S => S.map f) ?_ ?_
    · intro S hS
      simp only [Finset.mem_coe, 𝒢, ℳ] at hS ⊢
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩, ?_⟩
      · rw [Finset.card_map, hS.1.2]
      · rcases hS.2 with h1 | h2
        · exact Or.inl ((clique_comap_iff H f S).mp h1)
        · rw [compl_comap_eq] at h2
          exact Or.inr ((clique_comap_iff Hᶜ f S).mp h2)
      · intro x hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
        exact (e i).property
    · intro S₁ _ S₂ _ hEq
      exact Finset.map_injective f hEq
  exact hcard_le.trans hTle
