import OMAReductions.R_MeynielConjecture_meyniel_conjecture_R1_H2_R1

/-!
Proof of `MeynielConjecture.meyniel_conjecture.R1.H2.R1.H1`.

Given a natural-number constant `K ≥ 1` such that `copNumber G ^ 2 ≤ K * N` whenever every vertex
has `(G.neighborSet v).ncard ^ 2 < N`, taking `C = √K > 0` yields `copNumber G ≤ C * √N` whenever
every vertex has `(G.neighborSet v).ncard < √N`.
-/

-- Credit: @Typelin

theorem OMA.solution : OMA.R_MeynielConjecture_meyniel_conjecture_R1_H2_R1.H1 := by
  unfold OMA.R_MeynielConjecture_meyniel_conjecture_R1_H2_R1.H1
  rintro ⟨K, hK1, hK⟩
  refine ⟨Real.sqrt (K : ℝ), ?_, ?_⟩
  · exact Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < K by omega))
  · intro N V _ G hconn hcard hdeg
    have hdeg' : ∀ v : V, (G.neighborSet v).ncard ^ 2 < N := by
      intro v
      have hv : ((G.neighborSet v).ncard : ℝ) < Real.sqrt (N : ℝ) := hdeg v
      have hsq : ((G.neighborSet v).ncard : ℝ) ^ 2 < (Real.sqrt (N : ℝ)) ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) (G.neighborSet v).ncard]
      rw [Real.sq_sqrt (Nat.cast_nonneg N)] at hsq
      exact_mod_cast hsq
    have hcop : MeynielConjecture.copNumber G ^ 2 ≤ K * N :=
      hK N V G hconn hcard hdeg'
    have hcopR : ((MeynielConjecture.copNumber G : ℝ)) ^ 2 ≤ (K : ℝ) * (N : ℝ) := by
      exact_mod_cast hcop
    have hsqrt := Real.sqrt_le_sqrt hcopR
    rw [Real.sqrt_sq (Nat.cast_nonneg _), Real.sqrt_mul (Nat.cast_nonneg K)] at hsqrt
    exact hsqrt
