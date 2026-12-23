import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.GradedAlgebra.Radical
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

open CategoryTheory AlgebraicGeometry

namespace ProjectiveLineChart

section ProjectiveLine

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The homogeneous coordinate ring `ℚ[X₀, X₁]` of `ℙ¹`, graded by total degree. -/
abbrev grading : ℕ → Submodule ℚ (MvPolynomial (Fin 2) ℚ) :=
  MvPolynomial.homogeneousSubmodule (Fin 2) ℚ

/-- The projective line `ℙ¹_ℚ = Proj ℚ[X₀, X₁]`. -/
noncomputable def projectiveLine : Scheme.{0} := Proj grading

/-- The coordinate `X₀` has degree `1`. -/
lemma X_zero_mem : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ∈ grading 1 :=
  MvPolynomial.isHomogeneous_X ℚ 0

/-- The affine line `Spec (ℚ[X₀, X₁]_{(X₀)})₀ = Spec ℚ[X₁/X₀]`. -/
noncomputable def affineLine : Scheme.{0} :=
  Spec (.of <| HomogeneousLocalization.Away grading (MvPolynomial.X 0))

/-- The base `Spec (ℚ[X₀, X₁])₀ = Spec ℚ`. -/
noncomputable def base : Scheme.{0} := Spec (.of <| grading 0)

/-- The structure map `𝔸¹ ⟶ Spec (ℚ[X₀, X₁])₀` of the affine line. -/
noncomputable def affineLineToBase : affineLine ⟶ base :=
  Spec.map (CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom grading _))

/-- The open chart `X₀ ≠ 0` of the projective line. -/
noncomputable def chart : affineLine ⟶ projectiveLine :=
  Proj.awayι grading (MvPolynomial.X 0) X_zero_mem Nat.one_pos

/-- The structure map `ℙ¹ ⟶ Spec (ℚ[X₀, X₁])₀`. -/
noncomputable def toBase : projectiveLine ⟶ base :=
  Proj.toSpecZero grading

/-- The chart is an open immersion. -/
scoped instance isOpenImmersion_chart : IsOpenImmersion chart :=
  inferInstanceAs (IsOpenImmersion (Proj.awayι grading _ X_zero_mem Nat.one_pos))

/-- The chart followed by the structure map of `ℙ¹` is the structure map of `𝔸¹`. -/
theorem chart_toBase : chart ≫ toBase = affineLineToBase :=
  Proj.awayι_toSpecZero _ _ _ _

/-- `ℚ[X₀, X₁]` is a `ℚ`-algebra through its degree-`0` part. -/
local instance : IsScalarTower ℚ (grading 0) (MvPolynomial (Fin 2) ℚ) :=
  IsScalarTower.of_algebraMap_eq (S := grading 0) fun _ => rfl

/-- `ℚ[X₀, X₁]` is of finite type over its degree-`0` part. -/
local instance : Algebra.FiniteType (grading 0) (MvPolynomial (Fin 2) ℚ) :=
  Algebra.FiniteType.of_restrictScalars_finiteType ℚ _ _

/-- The projective line is proper over its base. -/
scoped instance isProper_toBase : IsProper toBase :=
  inferInstanceAs (IsProper (Proj.toSpecZero grading))

/-- The homogeneous prime `(X₀)`: the homogeneous core of the kernel of evaluation at
`(0, 1)`, which contains `X₀` and not `X₁`. -/
noncomputable def idealAtInfinity : HomogeneousIdeal grading :=
  (RingHom.ker (MvPolynomial.eval ![(0 : ℚ), 1])).homogeneousCore grading

/-- `X₁` is not in the ideal at infinity. -/
lemma X_one_not_mem : (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ∉ idealAtInfinity := by
  intro h
  have h' := Ideal.homogeneousCore'_le grading _ h
  simp [RingHom.mem_ker] at h'

/-- The point at infinity `X₀ = 0` of the projective line. -/
noncomputable abbrev pointAtInfinity : projectiveLine where
  asHomogeneousIdeal := idealAtInfinity
  isPrime := (RingHom.ker_isPrime _).homogeneousCore
  not_irrelevant_le h := X_one_not_mem (h (by
    rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply,
      DirectSum.decompose_of_mem_ne grading (MvPolynomial.isHomogeneous_X ℚ 1) one_ne_zero]))

/-- The point at infinity lies outside the chart. -/
theorem pointAtInfinity_not_mem_range : pointAtInfinity ∉ Set.range chart.base := by
  intro h
  have hmem : pointAtInfinity ∈ (Proj.awayι grading _ X_zero_mem Nat.one_pos).opensRange := h
  rw [Proj.opensRange_awayι] at hmem
  exact (Proj.mem_basicOpen grading _ pointAtInfinity).1 hmem
    (Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨1, X_zero_mem⟩
      (by simp [RingHom.mem_ker]))

/-- The chart is not an isomorphism: it misses the point at infinity. -/
theorem not_isIso_chart : ¬ IsIso chart := by
  intro _
  refine pointAtInfinity_not_mem_range ⟨(inv chart).base pointAtInfinity, ?_⟩
  change (inv chart ≫ chart).base pointAtInfinity = pointAtInfinity
  simp

end ProjectiveLine

section FatPoint

/-- The ideal `(x²)` of `ℚ[x]`. -/
noncomputable abbrev squareIdeal : Ideal (Polynomial ℚ) := Ideal.span {Polynomial.X ^ 2}

/-- The fat point `Spec ℚ[x]/(x²)`. -/
noncomputable abbrev fatPoint : Scheme.{0} := Spec (.of (Polynomial ℚ ⧸ squareIdeal))

/-- The affine line `Spec ℚ[x]`. -/
noncomputable abbrev line : Scheme.{0} := Spec (.of (Polynomial ℚ))

/-- The point `Spec ℚ`. -/
noncomputable abbrev point : Scheme.{0} := Spec (.of ℚ)

/-- The structure map `Spec ℚ[x]/(x²) ⟶ Spec ℚ`. -/
noncomputable abbrev fatPointToPoint : fatPoint ⟶ point :=
  Spec.map (CommRingCat.ofHom (algebraMap ℚ _))

/-- The closed subscheme `x² = 0` of the affine line. -/
noncomputable def inclusion : fatPoint ⟶ line :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk squareIdeal))

/-- The structure map `Spec ℚ[x] ⟶ Spec ℚ`. -/
noncomputable abbrev lineToPoint : line ⟶ point :=
  Spec.map (CommRingCat.ofHom (algebraMap ℚ (Polynomial ℚ)))

/-- The fat point is a closed subscheme of the line. -/
scoped instance isClosedImmersion_inclusion : IsClosedImmersion inclusion :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

/-- The affine line is smooth over `ℚ`. -/
scoped instance smooth_lineToPoint : Smooth lineToPoint := by
  unfold lineToPoint
  rw [HasRingHomProperty.Spec_iff (P := @Smooth), CommRingCat.hom_ofHom,
    RingHom.smooth_algebraMap]
  exact ⟨inferInstance, inferInstance⟩

/-- The inclusion followed by the structure map of the line is the structure map of the
fat point. -/
theorem inclusion_lineToPoint : inclusion ≫ lineToPoint = fatPointToPoint := by
  unfold inclusion lineToPoint fatPointToPoint
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]

/-- The inclusion is not an isomorphism: `x²` dies in `ℚ[x]/(x²)`. -/
theorem not_isIso_inclusion : ¬ IsIso inclusion := by
  intro h
  have hinj := (isIso_SpecMap_iff.1 h).1
  have h2 : (Polynomial.X ^ 2 : Polynomial ℚ) = 0 :=
    hinj (by
      change Ideal.Quotient.mk squareIdeal _ = Ideal.Quotient.mk squareIdeal 0
      rw [map_zero, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span rfl)
  exact pow_ne_zero 2 Polynomial.X_ne_zero h2

end FatPoint

end ProjectiveLineChart
