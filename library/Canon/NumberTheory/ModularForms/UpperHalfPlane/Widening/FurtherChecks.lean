import Canon.NumberTheory.ModularForms.UpperHalfPlane

namespace UpperHalfPlane.FurtherChecks

open scoped MatrixGroups

/-- The centre of `SL(2, ℝ)` is `{1, -1}`: a matrix of `SL(2, ℝ)` commutes with every other one
exactly when it is `1` or `-1`. Hence `PSL(2, ℝ)`, Mathlib's quotient of `SL(2, ℝ)` by its
centre, is the printed quotient `SL(2, ℝ) / {±1}` on which `pslAction` is defined.
Catalogue: nt-def-projective-special-linear-group-psl-2-r. -/
theorem mem_center_SL2_iff :
    ∀ γ : SL(2, ℝ), γ ∈ Subgroup.center SL(2, ℝ) ↔ γ = 1 ∨ γ = -1 := by
  intro γ
  rw [Matrix.SpecialLinearGroup.mem_center_iff, Fintype.card_fin]
  constructor
  · rintro ⟨r, hr, hγ⟩
    have hr' : r = 1 ∨ r = -1 := by
      rw [← mul_self_eq_one_iff, ← sq]
      exact hr
    rcases hr' with rfl | rfl
    · left
      apply Subtype.ext
      rw [← hγ]
      simp
    · right
      apply Subtype.ext
      rw [← hγ, Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one, map_neg,
        map_one]
  · rintro (rfl | rfl)
    · exact ⟨1, by norm_num, by simp⟩
    · refine ⟨-1, by norm_num, ?_⟩
      rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one, map_neg, map_one]

end UpperHalfPlane.FurtherChecks
