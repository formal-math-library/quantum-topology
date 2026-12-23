import Canon.AlgebraicGeometry.AbelianVariety.Albanese
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.FieldTheory.Perfect

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry LaurentPolynomial

namespace NT.Witnesses.AlgebraicGeometry.AbelianVariety.Albanese

/-- If `f : X ⟶ Y` with `X` affine is integral on global sections, then every residue field
extension `κ(x) / κ(f x)` is algebraic. Every element of `κ(x)` is a quotient of values of
global sections of `X`, and those values are integral over `κ(f x)`. -/
theorem isAlgebraic_residueFieldMap {X Y : Scheme.{0}} [IsAffine X] (f : X ⟶ Y)
    (hf : f.appTop.hom.IsIntegral) (x : X) :
    letI := (f.residueFieldMap x).hom.toAlgebra
    Algebra.IsAlgebraic (Y.residueField (f x)) (X.residueField x) := by
  let := (f.residueFieldMap x).hom.toAlgebra
  have hint (a : Γ(X, ⊤)) : IsIntegral (Y.residueField (f x)) (X.Γevaluation x a) := by
    obtain ⟨p, hp, hpa⟩ := hf a
    refine ⟨p.map (Y.Γevaluation (f x)).hom, hp.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap (Y.residueField (f x)) (X.residueField x)).comp
        (Y.Γevaluation (f x)).hom = (X.Γevaluation x).hom.comp f.appTop.hom := by
      ext a
      exact Scheme.Γevaluation_naturality_apply f x a
    rw [hcomp, ← Polynomial.hom_eval₂, hpa, map_zero]
  refine ⟨fun z => ?_⟩
  let hU := isAffineOpen_top X
  let := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x, trivial⟩ : (⊤ : X.Opens))
  have hloc := hU.isLocalization_stalk ⟨x, trivial⟩
  obtain ⟨s, rfl⟩ := X.residue_surjective x z
  obtain ⟨⟨b, c⟩, hbc⟩ := IsLocalization.mk'_surjective
    (hU.primeIdealOf ⟨x, trivial⟩).asIdeal.primeCompl s
  change IsLocalization.mk' _ b c = s at hbc
  have hunit : IsUnit (algebraMap Γ(X, ⊤) (X.presheaf.stalk x) c) :=
    IsLocalization.map_units _ c
  have hs : s = algebraMap Γ(X, ⊤) _ b * (hunit.unit⁻¹ : (X.presheaf.stalk x)ˣ) := by
    rw [← hbc, IsLocalization.mk'_eq_mul_mk'_one]
    congr 1
    apply hunit.mul_left_cancel
    rw [IsUnit.mul_val_inv, IsLocalization.mk'_spec', map_one]
  have hev (a : Γ(X, ⊤)) :
      X.residue x (algebraMap Γ(X, ⊤) _ a) = X.Γevaluation x a := rfl
  have hinv : X.residue x (hunit.unit⁻¹ : (X.presheaf.stalk x)ˣ) = (X.Γevaluation x c)⁻¹ := by
    rw [← hev]
    refine eq_inv_of_mul_eq_one_right ?_
    rw [← map_mul, IsUnit.mul_val_inv, map_one]
  rw [hs, map_mul, hinv, hev]
  exact ((hint b).isAlgebraic).mul ((hint c).isAlgebraic.inv)

/-- The multiplicative group `𝔾_m = Spec ℚ[T, T⁻¹]` over `ℚ`. -/
noncomputable abbrev gmRat : Over (Spec (.of ℚ)) :=
  (Spec (.of (LaurentPolynomial ℚ))).asOver (Spec (.of ℚ))

/-- `𝔾_m` is irreducible: `ℚ[T, T⁻¹]` is a domain. -/
instance irreducibleSpace_gmRat : IrreducibleSpace gmRat.left :=
  inferInstanceAs (IrreducibleSpace (Spec (.of (LaurentPolynomial ℚ))))

/-- `𝔾_m` is affine. -/
instance isAffine_gmRat : IsAffine gmRat.left :=
  inferInstanceAs (IsAffine (Spec (.of (LaurentPolynomial ℚ))))

/-- The comorphism of squaring on `𝔾_m`: the convolution square of the identity of `ℚ[T, T⁻¹]`. -/
noncomputable def sqConv : WithConv (LaurentPolynomial ℚ →ₐ[ℚ] LaurentPolynomial ℚ) :=
  WithConv.toConv (AlgHom.id ℚ _) * WithConv.toConv (AlgHom.id ℚ _)

/-- The squaring map `x ↦ x²` of `𝔾_m` over `ℚ`. -/
noncomputable def gmSquare : gmRat ⟶ gmRat := Spec.mapMulEquiv sqConv

/-- The comorphism of squaring sends `T ^ n` to `T ^ (2 n)`. -/
theorem sqConv_T (n : ℤ) : sqConv.ofConv (T n) = T (2 * n) := by
  rw [two_mul, T_add]
  exact AddMonoidAlgebra.convMul_algHom_single_one _ _ n

/-- The comorphism of squaring is `mapDomain` along `n ↦ 2 n`. -/
theorem sqConv_eq : sqConv.ofConv =
    AddMonoidAlgebra.mapDomainAlgHom ℚ ℚ (AddMonoidHom.mulLeft (2 : ℤ)) := by
  apply AddMonoidAlgebra.algHom_ext
  intro n
  change sqConv.ofConv (T n) = _
  rw [sqConv_T]
  change _ = AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single n 1)
  rw [AddMonoidAlgebra.mapDomain_single]
  rfl
  case single_zero_left => exact Subsingleton.elim _ _

/-- The comorphism `T ↦ T²` of squaring is injective. -/
theorem injective_sqConv : Function.Injective sqConv.ofConv := by
  rw [sqConv_eq]
  exact AddMonoidAlgebra.mapDomain_injective (mul_right_injective₀ (two_ne_zero' ℤ))

/-- `ℚ[T, T⁻¹]` is integral over itself through `T ↦ T²`: `T ^ n` is a root of `X² - T ^ (2 n)`. -/
theorem isIntegral_sqConv : sqConv.ofConv.toRingHom.IsIntegral := by
  have hT (n : ℤ) : sqConv.ofConv.toRingHom.IsIntegralElem (T n) := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C (T n), Polynomial.monic_X_pow_sub_C _ two_ne_zero, ?_⟩
    have : sqConv.ofConv.toRingHom (T n) = T n ^ 2 := by
      change sqConv.ofConv (T n) = _
      rw [sqConv_T, T_pow]; norm_num
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, this, sub_self]
  have hC (a : ℚ) : sqConv.ofConv.toRingHom.IsIntegralElem (C a) := by
    have : (C a : LaurentPolynomial ℚ) = sqConv.ofConv.toRingHom (C a) := by
      change _ = sqConv.ofConv (algebraMap ℚ _ a)
      rw [AlgHom.commutes]; rfl
    rw [this]
    exact RingHom.isIntegralElem_map _
  intro x
  induction x using LaurentPolynomial.induction_on' with
  | add p q hp hq => exact RingHom.IsIntegralElem.add _ hp hq
  | C_mul_T n a => exact (hC a).mul _ (hT n)

/-- The comorphism `T ↦ T²` of squaring is finite (integral and of finite type). -/
theorem finite_sqConv : sqConv.ofConv.toRingHom.Finite := by
  refine RingHom.finite_iff_isIntegral_and_finiteType.2 ⟨isIntegral_sqConv, ?_⟩
  refine RingHom.FiniteType.of_comp_finiteType (f := algebraMap ℚ (LaurentPolynomial ℚ)) ?_
  have : sqConv.ofConv.toRingHom.comp (algebraMap ℚ (LaurentPolynomial ℚ)) =
      algebraMap ℚ (LaurentPolynomial ℚ) := sqConv.ofConv.comp_algebraMap
  rw [this]
  exact RingHom.finiteType_algebraMap.2 inferInstance

/-- The underlying morphism of schemes of squaring is `Spec` of `T ↦ T²`. -/
theorem gmSquare_left :
    gmSquare.left = Spec.map (CommRingCat.ofHom sqConv.ofConv.toRingHom) := rfl

/-- Squaring is the square of the identity in the group `Hom(𝔾_m, 𝔾_m)`. -/
theorem gmSquare_eq : gmSquare = 𝟙 gmRat * 𝟙 gmRat := by
  have h : Spec.mapMulEquiv (WithConv.toConv (AlgHom.id ℚ (LaurentPolynomial ℚ))) = 𝟙 gmRat := by
    ext1
    change Spec.map (CommRingCat.ofHom (RingHom.id _)) = 𝟙 _
    rw [CommRingCat.ofHom_id, Spec.map_id]
  rw [gmSquare, sqConv, map_mul, h]

/-- Squaring is a homomorphism of group schemes (`𝔾_m` is commutative). -/
instance isMonHom_gmSquare : IsMonHom gmSquare := by
  rw [gmSquare_eq]
  exact (endHomSubgroup gmRat).mul_mem (show IsMonHom (𝟙 gmRat) from inferInstance)
    (show IsMonHom (𝟙 gmRat) from inferInstance)

/-- Squaring `x ↦ x²` on `𝔾_m` over `ℚ` is an isogeny, with kernel `μ₂`. -/
theorem isIsogeny_gmSquare : IsIsogeny gmSquare where
  isMonHom := inferInstance
  surjective := by
    refine ⟨?_⟩
    rw [gmSquare_left, Spec.map_base]
    exact isIntegral_sqConv.comap_surjective injective_sqConv
  isFinite_kernel := by
    have : IsFinite (Spec.map (CommRingCat.ofHom sqConv.ofConv.toRingHom)) := by
      rw [IsFinite.SpecMap_iff]
      exact finite_sqConv
    have : IsFinite gmSquare.left := this
    infer_instance

/-- Squaring is integral on global sections: `Γ(𝔾_m)` is `ℚ[T, T⁻¹]` up to the isomorphism
`ΓSpecIso`, and `T ↦ T²` is integral. -/
theorem isIntegral_gmSquare_appTop : gmSquare.left.appTop.hom.IsIntegral := by
  show (Spec.map (CommRingCat.ofHom sqConv.ofConv.toRingHom)).appTop.hom.IsIntegral
  have h := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom sqConv.ofConv.toRingHom)
  have h' : (Spec.map (CommRingCat.ofHom sqConv.ofConv.toRingHom)).appTop =
      (Scheme.ΓSpecIso _).hom ≫ CommRingCat.ofHom sqConv.ofConv.toRingHom ≫
        (Scheme.ΓSpecIso _).inv := by
    rw [← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [h', CommRingCat.hom_comp, CommRingCat.hom_comp]
  refine RingHom.IsIntegral.trans _ _
    (RingHom.isIntegral_of_surjective _ (Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv.surjective)
    (RingHom.IsIntegral.trans _ _ isIntegral_sqConv (RingHom.isIntegral_of_surjective _
      (Scheme.ΓSpecIso _).symm.commRingCatIsoToRingEquiv.surjective))

/-- Every residue field of `𝔾_m` has characteristic zero: it is a `ℚ`-algebra. -/
instance charZero_residueField_gmRat (y : gmRat.left) : CharZero (gmRat.left.residueField y) :=
  charZero_of_injective_ringHom
    ((gmRat.left.Γevaluation y).hom.comp ((Scheme.ΓSpecIso _).inv.hom.comp
      (algebraMap ℚ (LaurentPolynomial ℚ)))).injective

/-- Model: the squaring map `x ↦ x²` of `𝔾_m` over `ℚ` is a separable isogeny. It is an isogeny
of degree `2` with kernel `μ₂`, and its function field extension `ℚ(T) / ℚ(T²)` is algebraic
(the comorphism `T ↦ T²` is integral) in characteristic zero, hence separable.
Catalogue: nt-def-separable-isogeny. -/
theorem isSeparableIsogeny_gmSquare : IsSeparableIsogeny gmSquare where
  toIsIsogeny := isIsogeny_gmSquare
  isSeparable := by
    let := (gmSquare.left.residueFieldMap (genericPoint gmRat.left)).hom.toAlgebra
    have := isAlgebraic_residueFieldMap gmSquare.left isIntegral_gmSquare_appTop
      (genericPoint gmRat.left)
    exact Algebra.IsAlgebraic.isSeparable_of_perfectField

end NT.Witnesses.AlgebraicGeometry.AbelianVariety.Albanese
