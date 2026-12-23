import Canon.NumberTheory.ModularForms.ModularCurve.Ordinary
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper

open CategoryTheory MvPolynomial DirectSum

noncomputable section

namespace NT.Witnesses.NumberTheory.ModularForms.ModularCurve.Ordinary

section GradedQuotient

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] (I : Ideal A)

/-- The grading on `A ⧸ I` induced by `𝒜`: the image of `𝒜 n`. -/
def quotGrading (n : ℕ) : Submodule R (A ⧸ I) :=
  (𝒜 n).map (Ideal.Quotient.mkₐ R I).toLinearMap

/-- The induced grading is multiplicative. -/
instance quotGrading_gradedMonoid : SetLike.GradedMonoid (quotGrading 𝒜 I) where
  one_mem := ⟨1, SetLike.GradedOne.one_mem, by simp⟩
  mul_mem := by
    rintro i j _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, SetLike.GradedMul.mul_mem ha hb, by simp⟩

/-- The componentwise quotient map `⨁ 𝒜 i → ⨁ (quotGrading i)`. -/
def quotMap : (⨁ i, 𝒜 i) →ₗ[R] ⨁ i, quotGrading 𝒜 I i :=
  DirectSum.lmap fun i => ((Ideal.Quotient.mkₐ R I).toLinearMap.restrict fun x hx =>
    ⟨x, hx, rfl⟩ : 𝒜 i →ₗ[R] quotGrading 𝒜 I i)

omit [GradedAlgebra 𝒜] in
/-- The componentwise quotient map is surjective. -/
theorem quotMap_surjective : Function.Surjective (quotMap 𝒜 I) := by
  refine (DirectSum.lmap_surjective _).2 fun i => ?_
  rintro ⟨_, a, ha, rfl⟩
  exact ⟨⟨a, ha⟩, rfl⟩

omit [GradedAlgebra 𝒜] in
/-- Summing after the quotient map is the quotient of the sum. -/
theorem coe_quotMap (y : ⨁ i, 𝒜 i) :
    DirectSum.coeLinearMap (quotGrading 𝒜 I) (quotMap 𝒜 I y) =
      Ideal.Quotient.mk I (DirectSum.coeLinearMap 𝒜 y) := by
  induction y using DirectSum.induction_on with
  | zero => simp
  | of i x => rw [quotMap, DirectSum.lmap_of, coeLinearMap_of, coeLinearMap_of]; rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Decomposing a sum of homogeneous elements gives back its summands. -/
theorem decompose_coeLinearMap (y : ⨁ i, 𝒜 i) :
    DirectSum.decompose 𝒜 (DirectSum.coeLinearMap 𝒜 y) = y := by
  induction y using DirectSum.induction_on with
  | zero => simp
  | of i x => rw [coeLinearMap_of, decompose_coe]
  | add x y hx hy => rw [map_add, decompose_add, hx, hy]

/-- For a homogeneous ideal `I`, `A ⧸ I` is the internal direct sum of the images of `𝒜 n`. -/
theorem quotGrading_isInternal (hI : I.IsHomogeneous 𝒜) :
    DirectSum.IsInternal (quotGrading 𝒜 I) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x h
    obtain ⟨z, rfl⟩ := quotMap_surjective 𝒜 I x
    have h' := coe_quotMap 𝒜 I z
    change DirectSum.coeLinearMap (quotGrading 𝒜 I) _ = 0 at h
    rw [h, eq_comm, Ideal.Quotient.eq_zero_iff_mem] at h'
    ext i
    have := (hI.mem_iff 𝒜).1 h' i
    rw [decompose_coeLinearMap] at this
    rw [quotMap, DirectSum.lmap_apply, DirectSum.zero_apply]
    exact Ideal.Quotient.eq_zero_iff_mem.2 this
  · intro q
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨y, rfl⟩ := (DirectSum.Decomposition.isInternal 𝒜).2 a
    exact ⟨quotMap 𝒜 I y, coe_quotMap 𝒜 I y⟩

/-- `A ⧸ I` is a graded `R`-algebra when `I` is homogeneous. -/
@[instance_reducible]
def quotGradedAlgebra (hI : I.IsHomogeneous 𝒜) : GradedAlgebra (quotGrading 𝒜 I) :=
  { (quotGrading_isInternal 𝒜 I hI).chooseDecomposition with }

end GradedQuotient

/-- The Weierstrass curve `y² + xy = x³ + 1` over `𝔽₂`. -/
def curve : WeierstrassCurve (ZMod 2) :=
  ⟨1, 0, 0, 0, 1⟩

/-- Its discriminant is `1`. -/
theorem curve_Δ : curve.Δ = 1 := by
  simp only [curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  decide

/-- `y² + xy = x³ + 1` is an elliptic curve over `𝔽₂`. -/
instance curve_isElliptic : curve.IsElliptic :=
  ⟨by rw [curve_Δ]; exact isUnit_one⟩

/-- Its `j`-invariant is nonzero (`a₁ = 1`), so it is ordinary (in characteristic `2`, `E` is
ordinary iff `j ≠ 0`). -/
theorem curve_j_ne_zero : curve.j ≠ 0 := by
  rw [Ne, WeierstrassCurve.j_eq_zero_iff_of_char_two']
  simp [curve]

/-- The homogeneous cubic `F = y²z + xyz - x³ - z³` (`X 0 = x`, `X 1 = y`, `X 2 = z`). -/
def cubicEq : MvPolynomial (Fin 3) (ZMod 2) :=
  X 1 ^ 2 * X 2 + X 0 * X 1 * X 2 - X 0 ^ 3 - X 2 ^ 3

/-- `F` is homogeneous of degree `3`. -/
theorem cubicEq_isHomogeneous : cubicEq.IsHomogeneous 3 := by
  unfold cubicEq
  refine ((((((isHomogeneous_X _ 1).pow 2).mul (isHomogeneous_X _ 2)).add
    (((isHomogeneous_X _ 0).mul (isHomogeneous_X _ 1)).mul (isHomogeneous_X _ 2))).sub
    ((isHomogeneous_X _ 0).pow 3)).sub ((isHomogeneous_X _ 2).pow 3))

/-- The homogeneous coordinate ring `𝔽₂[x, y, z] / (F)`. -/
abbrev cubicRing := MvPolynomial (Fin 3) (ZMod 2) ⧸ Ideal.span {cubicEq}

/-- The grading of `𝔽₂[x, y, z] / (F)` induced by total degree. -/
def cubicGrading (n : ℕ) : Submodule (ZMod 2) cubicRing :=
  (homogeneousSubmodule (Fin 3) (ZMod 2) n).map (Ideal.Quotient.mkₐ (ZMod 2) _).toLinearMap

attribute [local instance] MvPolynomial.gradedAlgebra

/-- `(F)` is a homogeneous ideal of `𝔽₂[x, y, z]`. -/
theorem cubicIdeal_isHomogeneous :
    (Ideal.span {cubicEq}).IsHomogeneous (homogeneousSubmodule (Fin 3) (ZMod 2)) :=
  Ideal.homogeneous_span _ _ fun x hx => by
    rw [Set.mem_singleton_iff.1 hx]
    exact ⟨3, (mem_homogeneousSubmodule 3 _).2 cubicEq_isHomogeneous⟩

/-- `𝔽₂[x, y, z] / (F)` is a graded `𝔽₂`-algebra. -/
instance cubicGradedAlgebra : GradedAlgebra cubicGrading :=
  quotGradedAlgebra (homogeneousSubmodule (Fin 3) (ZMod 2)) _ cubicIdeal_isHomogeneous

/-- The projective cubic `E = Proj 𝔽₂[x, y, z] / (F) ⊆ ℙ²_{𝔽₂}`. -/
abbrev cubicProj : AlgebraicGeometry.Scheme := AlgebraicGeometry.Proj cubicGrading

/-- Its structure morphism `E → Spec 𝔽₂`, through `Spec` of the degree-`0` part. -/
def cubicProjToSpec : cubicProj ⟶ AlgebraicGeometry.Spec (.of (ZMod 2)) :=
  AlgebraicGeometry.Proj.toSpecZero cubicGrading ≫
    AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap (ZMod 2) (cubicGrading 0)))

/-- `𝔽₂ → (𝔽₂[x, y, z] / (F))₀ → 𝔽₂[x, y, z] / (F)` is a scalar tower. -/
instance cubicGrading_isScalarTower : IsScalarTower (ZMod 2) (cubicGrading 0) cubicRing :=
  ⟨fun c a x => smul_mul_assoc c (a : cubicRing) x⟩

/-- `𝔽₂[x, y, z] / (F)` is of finite type over its degree-`0` part. -/
instance cubicRing_finiteType : Algebra.FiniteType (cubicGrading 0) cubicRing :=
  .of_restrictScalars_finiteType (ZMod 2) _ _

/-- The degree-`0` part of `𝔽₂[x, y, z] / (F)` is spanned by the constants. -/
theorem algebraMap_cubicGrading_zero_surjective :
    Function.Surjective (algebraMap (ZMod 2) (cubicGrading 0)) := by
  rintro ⟨_, a, ha, rfl⟩
  have ha' := (MvPolynomial.mem_homogeneousSubmodule 0 a).1 ha
  have h0 : a = MvPolynomial.C (a.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.1
    ((MvPolynomial.totalDegree_zero_iff_isHomogeneous _).2 ha')
  refine ⟨a.coeff 0, Subtype.ext ?_⟩
  change Ideal.Quotient.mk _ (MvPolynomial.C (a.coeff 0)) = Ideal.Quotient.mk _ a
  rw [← h0]

/-- The projective cubic is proper over `𝔽₂` (`Proj` of a finite-type graded algebra, followed
by the closed immersion `Spec (𝔽₂[x, y, z] / (F))₀ → Spec 𝔽₂`). -/
instance cubicProjToSpec_isProper : AlgebraicGeometry.IsProper cubicProjToSpec := by
  have := AlgebraicGeometry.IsClosedImmersion.spec_of_surjective
    (CommRingCat.ofHom (algebraMap (ZMod 2) (cubicGrading 0)))
    algebraMap_cubicGrading_zero_surjective
  unfold cubicProjToSpec
  infer_instance

end NT.Witnesses.NumberTheory.ModularForms.ModularCurve.Ordinary
