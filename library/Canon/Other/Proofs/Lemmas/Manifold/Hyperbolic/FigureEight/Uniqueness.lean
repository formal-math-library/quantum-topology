import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Gluing
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEightRigidity

/-!
# The volume of a space uniformized by the figure-eight group

Riley's group is the one of the rigidity theorem with `u = -ω`, so a space it uniformizes has
exactly one hyperbolic volume, `6 Λ(π/3)`.
-/

noncomputable section

open Set
open scoped MatrixGroups

namespace Canon.UpperHalfSpace3.FigureEight

open EisensteinInt
open scoped QuadraticAlgebra

/-- The figure-eight group in the generators of the rigidity theorem. -/
theorem figureEightGroup_eq_closure : figureEightGroup = Subgroup.closure
    {toIsometryEquiv (translationMatrix 1), toIsometryEquiv (lowerMatrix (-omegaComplex))} := by
  have h1 : toSL meridian = translationMatrix 1 := by
    ext a b
    rw [toSL_apply]
    fin_cases a <;> fin_cases b <;> simp [meridian, translation, translationMatrix]
  have h2 : toSL secondMeridian = lowerMatrix (-omegaComplex) := by
    ext a b
    rw [toSL_apply]
    fin_cases a <;> fin_cases b <;> simp [secondMeridian, lowerMatrix, toComplex_apply]
  simp only [figureEightGroup, toIsometry, MonoidHom.comp_apply, h1, h2]

/-- A space uniformized by the figure-eight group has exactly the volume `6 Λ(π/3)`. -/
theorem hasHyperbolicVolume_iff {X : Type*} [TopologicalSpace X]
    (h : IsUniformizingGroup figureEightGroup X) (v : ℝ) :
    HasHyperbolicVolume X v ↔ v = 2 * regularIdealTetrahedronVolume := by
  have hval : HasHyperbolicVolume X (2 * regularIdealTetrahedronVolume) :=
    ⟨mul_nonneg zero_le_two tetrahedronVolume_nonneg, figureEightGroup, h, _,
      isFundamentalDomain_openCells, hyperbolicMeasure_openCells⟩
  refine ⟨fun hv => ?_, fun hv => hv ▸ hval⟩
  exact HasHyperbolicVolume.eq_of_riley (u := -omegaComplex)
    (by linear_combination omegaComplex_mul_self) figureEightGroup_eq_closure h hv hval

end Canon.UpperHalfSpace3.FigureEight
