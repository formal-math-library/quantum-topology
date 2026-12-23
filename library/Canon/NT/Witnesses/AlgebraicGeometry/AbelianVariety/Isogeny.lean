import Canon.AlgebraicGeometry.AbelianVariety.Isogeny
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.Flat.Rank

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry LaurentPolynomial

namespace NT.Witnesses.AlgebraicGeometry.AbelianVariety.Isogeny

/-- The multiplicative group `𝔾_m = Spec ℚ[T, T⁻¹]` over `ℚ`. -/
noncomputable abbrev gmRat : Over (Spec (.of ℚ)) :=
  (Spec (.of (LaurentPolynomial ℚ))).asOver (Spec (.of ℚ))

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

/-- Squaring `x ↦ x²` on `𝔾_m` over `ℚ` is an isogeny: it is the multiplication-by-`2` map of the
commutative group scheme `𝔾_m`; its comorphism `T ↦ T²` makes `ℚ[T, T⁻¹]` a free module of rank 2
over itself (finite and injective, so `Spec` of it is finite and surjective), and its kernel is
`μ₂ = Spec ℚ[T]/(T² - 1)`, finite over `ℚ`.
Catalogue: nt-def-isogenous-abelian-varieties. -/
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

end NT.Witnesses.AlgebraicGeometry.AbelianVariety.Isogeny
