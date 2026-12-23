import Canon.Other.Proofs.Lemmas.CharacterVariety.HandlebodyDensity.Pair
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The commutator map of `SL(2, ℂ)` is surjective

For `M` other than `±1` there is a matrix `X` such that `X` and `M * X` have one trace other than
`±2`, so are conjugate, which writes `M` as a commutator.

## Main results

* `Canon.CharacterVariety.CharacterRigidity.exists_commutatorElement_eq`
-/

open Matrix Canon.CharacterVariety.HandlebodyDensity
open scoped MatrixGroups commutatorElement

namespace Canon.CharacterVariety.CharacterRigidity

/-- The square of a matrix of `SL₂` has trace the square of its trace less two. -/
lemma sTr_mul_self {R : Type*} [CommRing R] (A : SL(2, R)) : sTr (A * A) = sTr A ^ 2 - 2 := by
  rw [sTr_eq, sTr_eq, mul_entry, mul_entry]
  linear_combination -2 * det_eq A

/-- The commutator with a torus element has trace `2` only if an off-diagonal entry vanishes. -/
lemma sTr_commutator_diag {K : Type*} [Field K] (M : SL(2, K)) (u : Kˣ) :
    sTr ⁅M, diag u⁆ = 2 - ((u : K) - (u : K)⁻¹) ^ 2 * (M.1 0 1 * M.1 1 0) := by
  have hu : (u : K) ≠ 0 := u.ne_zero
  rw [commutatorElement_def, ← map_inv, sTr_eq]
  simp only [mul_entry, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, coe_diag]
  simp
  field_simp
  linear_combination 2 * (u : K) ^ 2 * det_eq M

/-- The matrix with given entries, read by its trace and by the trace of a product. -/
private lemma exists_sTr_pair {R : Type*} [CommRing R] (M : SL(2, R)) {a b c d : R}
    (h : a * d - b * c = 1) : ∃ X : SL(2, R), sTr X = a + d ∧
      sTr (M * X) = M.1 0 0 * a + M.1 0 1 * c + (M.1 1 0 * b + M.1 1 1 * d) := by
  let X : SL(2, R) := ⟨!![a, b; c, d], by rw [Matrix.det_fin_two_of]; exact h⟩
  have hX : X.1 = !![a, b; c, d] := rfl
  refine ⟨X, ?_, ?_⟩
  · simp [sTr_eq, hX]
  · simp [sTr_eq, mul_entry, hX]

/-- Every matrix of `SL(2, ℂ)` is a commutator. -/
theorem exists_commutatorElement_eq (M : SL(2, ℂ)) : ∃ P Q : SL(2, ℂ), ⁅P, Q⁆ = M := by
  by_cases hscalar : M.1 0 1 = 0 ∧ M.1 1 0 = 0 ∧ M.1 0 0 = M.1 1 1
  · obtain ⟨h01, h10, hd⟩ := hscalar
    have h := det_eq M
    rw [h01, zero_mul, sub_zero, ← hd, mul_self_eq_one_iff] at h
    rcases h with h | h
    · exact ⟨1, 1, by ext i j; fin_cases i <;> fin_cases j <;> simp [← hd, h, h01, h10]⟩
    · let P : SL(2, ℂ) := ⟨!![Complex.I, 0; 0, -Complex.I], by simp [Matrix.det_fin_two]⟩
      let Q : SL(2, ℂ) := ⟨!![0, 1; -1, 0], by simp [Matrix.det_fin_two]⟩
      refine ⟨P, Q, Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_⟩
      rw [commutatorElement_def]
      simp only [mul_entry, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
      fin_cases i <;> fin_cases j <;> simp [P, Q, ← hd, h, h01, h10]
  obtain ⟨X, h1, h2⟩ : ∃ X : SL(2, ℂ), sTr X = 5 / 2 ∧ sTr (M * X) = 5 / 2 := by
    by_cases h10 : M.1 1 0 = 0
    · by_cases h01 : M.1 0 1 = 0
      · have hne : M.1 0 0 - M.1 1 1 ≠ 0 := sub_ne_zero.2 fun h => hscalar ⟨h01, h10, h⟩
        set p := (5 / 2 * (1 - M.1 1 1)) / (M.1 0 0 - M.1 1 1) with hp
        obtain ⟨X, h1, h2⟩ := exists_sTr_pair M (a := p) (b := p * (5 / 2 - p) - 1) (c := 1)
          (d := 5 / 2 - p) (by ring)
        refine ⟨X, h1.trans (by ring), h2.trans ?_⟩
        rw [h01, h10, hp]
        field_simp
        ring
      · obtain ⟨X, h1, h2⟩ := exists_sTr_pair M (a := 2) (b := 0)
          (c := (5 / 2 - 2 * M.1 0 0 - M.1 1 1 / 2) / M.1 0 1) (d := 1 / 2) (by ring)
        refine ⟨X, h1.trans (by ring), h2.trans ?_⟩
        rw [h10]
        field_simp
        ring
    · obtain ⟨X, h1, h2⟩ := exists_sTr_pair M (a := 2)
        (b := (5 / 2 - 2 * M.1 0 0 - M.1 1 1 / 2) / M.1 1 0) (c := 0) (d := 1 / 2) (by ring)
      refine ⟨X, h1.trans (by ring), h2.trans ?_⟩
      field_simp
      ring
  obtain ⟨k, hk⟩ := exists_conj_of_sTr_eq (A := X) (B := M * X) (by rw [h1]; norm_num)
    (h1.trans h2.symm)
  exact ⟨k, X, by rw [commutatorElement_def, hk, mul_inv_cancel_right]⟩

end Canon.CharacterVariety.CharacterRigidity
