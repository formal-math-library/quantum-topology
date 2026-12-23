import Canon.AlgebraicGeometry.Variety.GoodReduction
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.RingTheory.MvPolynomial.Homogeneous

open CategoryTheory Limits AlgebraicGeometry MvPolynomial

namespace NT.Witnesses.AlgebraicGeometry.Variety.GoodReduction

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The grading of `ℤ[x, y]` by total degree. -/
noncomputable abbrev gradingZXY : ℕ → Submodule ℤ (MvPolynomial (Fin 2) ℤ) :=
  homogeneousSubmodule (Fin 2) ℤ

/-- The degree-zero part of `ℤ[x, y]` is the constants: `ℤ → (ℤ[x, y])₀` is surjective. -/
theorem algebraMap_gradeZero_surjective :
    Function.Surjective (algebraMap ℤ (gradingZXY 0)) := by
  rintro ⟨p, hp⟩
  have h0 : p.totalDegree = 0 := (totalDegree_zero_iff_isHomogeneous (p := p)).2 hp
  refine ⟨coeff 0 p, Subtype.ext ?_⟩
  rw [totalDegree_eq_zero_iff_eq_C] at h0
  change _ = p
  conv_rhs => rw [h0]
  simp [SetLike.GradeZero.coe_intCast]

/-- The structure morphism `ℙ¹_ℤ = Proj ℤ[x, y] ⟶ Spec ℤ`. -/
noncomputable def projectiveLineToSpecInt :
    Proj gradingZXY ⟶ Spec (.of ℤ) :=
  Proj.toSpecZero gradingZXY ≫ Spec.map (CommRingCat.ofHom (algebraMap ℤ (gradingZXY 0)))

/-- `ℤ[x, y]` is of finite type over its degree-zero part. -/
instance : Algebra.FiniteType (gradingZXY 0) (MvPolynomial (Fin 2) ℤ) :=
  have : IsScalarTower ℤ (gradingZXY 0) (MvPolynomial (Fin 2) ℤ) :=
    ⟨fun n x y ↦ by
      change ((n • x : gradingZXY 0) : MvPolynomial (Fin 2) ℤ) * y = n • ((x : _) * y)
      simp [mul_assoc, SetLike.GradeZero.coe_intCast]⟩
  Algebra.FiniteType.of_restrictScalars_finiteType ℤ _ _

instance : IsProper projectiveLineToSpecInt := by
  have : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap ℤ (gradingZXY 0)))) := by
    rw [IsFinite.SpecMap_iff]
    exact RingHom.Finite.of_surjective _ algebraMap_gradeZero_surjective
  unfold projectiveLineToSpecInt
  infer_instance

/-- The structure morphism of the generic fibre `ℙ¹_ℚ = ℙ¹_ℤ ×_{Spec ℤ} Spec ℚ ⟶ Spec ℚ`. -/
noncomputable def projectiveLineRat :
    pullback projectiveLineToSpecInt (Spec.map (CommRingCat.ofHom (algebraMap ℤ ℚ))) ⟶
      Spec (.of ℚ) :=
  pullback.snd _ _

/-- `ℙ¹_ℤ = Proj ℤ[x, y]` is an integral model over `ℤ` of the projective line
`ℙ¹_ℚ = ℙ¹_ℤ ×_{Spec ℤ} Spec ℚ`. -/
noncomputable def projectiveLineIntegralModel : IntegralModel ℤ projectiveLineRat where
  model := Proj gradingZXY
  hom := projectiveLineToSpecInt
  isProper := inferInstance
  genericFiberIso := Iso.refl _
  genericFiberIso_hom_comp := by simp [projectiveLineRat]

end NT.Witnesses.AlgebraicGeometry.Variety.GoodReduction
