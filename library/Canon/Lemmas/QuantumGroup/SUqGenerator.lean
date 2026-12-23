import Canon.Lemmas.QuantumGroup.Corep.SUqIrreducible

/-!
# The generator `γ` of `SU_q(2)` is not zero

With `γ = 0` the fundamental matrix would be diagonal, so the projection on the first axis would
be a self-intertwiner of the fundamental corepresentation, which is irreducible.
-/

noncomputable section

open Matrix CompactMatrixQuantumGroup

namespace UnitaryCorep

/-- The generator `γ` of `SU_q(2)` is not zero, for every `q ≠ 0`. -/
theorem fund_SUq_one_zero_ne_zero (q : ℝ) (hq : q ≠ 0) : (SUq q hq).fund 1 0 ≠ 0 := by
  intro hg
  have h01 : (SUq q hq).fund 0 1 = -((q : ℂ) • star ((SUq q hq).fund 1 0)) := rfl
  set T : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
  have hT : T.map (algebraMap ℂ (SUq q hq).carrier) * (SUq q hq).fund =
      (SUq q hq).fund * T.map (algebraMap ℂ (SUq q hq).carrier) := by
    rw [hg, star_zero, smul_zero, neg_zero] at h01
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [T, Matrix.mul_apply, Fin.sum_univ_two, hg, h01]
  obtain ⟨a, ha⟩ := (isIrreducible_fundamental_SUq q hq).2
    (homMk (V := fundamental (SUq q hq)) (W := fundamental (SUq q hq)) T hT)
  have hm : T = a • 1 := congrArg Hom.matrix ha
  have h0 := congrFun (congrFun hm 0) 0
  have h1 := congrFun (congrFun hm 1) 1
  simp [T] at h0 h1
  simp [← h0] at h1

end UnitaryCorep
