import Canon.Lemmas.ModularData.FormalCodegree
import Canon.Lemmas.SphericalCover.Braided
import Canon.Lemmas.StandardForms.GlobalDimension.Cyclotomic

/-!
# Galois conjugates of the global dimension and of the squared norms

Let `k` be an algebraically closed field of characteristic zero and `σ` a field automorphism
of `k`.  In a modular category the function `z ↦ σ (d z)` is a character of the fusion rule, so
it is a row `z ↦ S j z / d j` of the S-matrix, and `σ (D) = D / d j ^ 2` for the dimension `D`
of the category (Ostrik's argument for formal codegrees).

* `StandardForms.GlobalDimension.exists_row_ringEquiv_dim`: that row.
* `StandardForms.GlobalDimension.isIntegral_ringEquiv_div_dim`: in a modular category
  `σ (d z) / d z` is an algebraic integer.
* `StandardForms.GlobalDimension.isIntegral_ringEquiv_globalDim_div`: `σ (dim C) / dim C` is an
  algebraic integer for every fusion category `C`, through the Drinfeld centre of the spherical
  cover, a modular category whose dimension is the square of twice that of `C`.
* `StandardForms.GlobalDimension.isIntegral_ringEquiv_squaredNorm_div`: `σ (|X|²) / |X|²` is an
  algebraic integer for every simple object `X` of a braided fusion category, which embeds, in
  its spherical cover, in that centre.
* `StandardForms.GlobalDimension.forall_isIntegral_ringEquiv_div_iff`: all the quotients
  `σ x / x` are algebraic integers exactly when all their inverses are.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe w v u

namespace StandardForms.GlobalDimension

/-- The image of an algebraic integer under a field automorphism is an algebraic integer. -/
theorem isIntegral_ringEquiv_apply {k : Type*} [Field k] {y : k} (hy : IsIntegral ℤ y)
    (σ : k ≃+* k) : IsIntegral ℤ (σ y) :=
  hy.map σ.toRingHom.toIntAlgHom

/-- The quotients `σ x / x` are algebraic integers for all field automorphisms `σ` exactly
when the quotients `x / σ x` are: apply `σ` to the quotient for the inverse of `σ`. -/
theorem forall_isIntegral_ringEquiv_div_iff {k : Type*} [Field k] {x : k} :
    (∀ σ : k ≃+* k, IsIntegral ℤ (σ x / x)) ↔ ∀ σ : k ≃+* k, IsIntegral ℤ (x / σ x) := by
  constructor <;> intro h σ <;>
  · have h1 := isIntegral_ringEquiv_apply (h σ.symm) σ
    rwa [map_div₀, σ.apply_symm_apply] at h1

variable (k : Type w) [Field k] [IsAlgClosed k]

section Modular

variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D] [Fintype (SimpleClass D)] {θ : 𝟭 D ≅ 𝟭 D}

/-- **The row of a conjugate of the dimensions.**  In a modular category with dimensions `d`
and a field automorphism `σ`, the function `z ↦ σ (d z)` is a row `z ↦ S j z / d j` of the
S-matrix, and `σ` takes the dimension `∑ d z ^ 2` of the category to `∑ d z ^ 2 / d j ^ 2`. -/
theorem exists_row_ringEquiv_dim (h : IsModular k θ) (σ : k ≃+* k) :
    ∃ j : SimpleClass D,
      (∀ z : SimpleClass D, σ (ribbonScalarDim k θ z.out) =
        sMatrix k θ j z / ribbonScalarDim k θ j.out) ∧
      σ (∑ z : SimpleClass D, ribbonScalarDim k θ z.out ^ 2) =
        (∑ z : SimpleClass D, ribbonScalarDim k θ z.out ^ 2) /
          ribbonScalarDim k θ j.out ^ 2 := by
  classical
  have := h.1.1
  have hR : IsRibbon θ := h.1.2
  have hd : ∀ x : SimpleClass D, ribbonScalarDim k θ x.out ≠ 0 :=
    fun x => ribbonScalarDim_ne_zero k θ x.out
  have hd1 := ribbonScalarDim_unit_out k θ hR.1
  have hmul : ∀ x y : SimpleClass D, σ (ribbonScalarDim k θ x.out) *
      σ (ribbonScalarDim k θ y.out) =
        ∑ z : SimpleClass D, (fusionCoeff k x.out y.out z.out : k) *
          σ (ribbonScalarDim k θ z.out) := by
    intro x y
    have h1 := ModularData.dim_mul_dim_eq_sum (N := fun x y z : SimpleClass D =>
      fusionCoeff k x.out y.out z.out) (one := SimpleClass.unit k D) (S := sMatrix k θ)
      (d := fun x => ribbonScalarDim k θ x.out) (sMatrix_mul_sMatrix k θ hR.1)
      (sMatrix_symm k θ) (sMatrix_unit_right k θ) hd1 x y
    rw [← map_mul, h1, map_sum]
    exact Finset.sum_congr rfl fun z _ => by rw [map_mul, map_natCast]
  obtain ⟨j, hj⟩ := ModularData.exists_eq_S_div_of_mul_eq_sum
    (M := fun x y z : SimpleClass D => fusionCoeff k x.out y.out z.out)
    (dJ := fun x => ribbonScalarDim k θ x.out) (h.isUnit_det_sMatrix k)
    (SimpleClass.dual_involutive k) (SimpleClass.fusionCoeff_dual_frobenius k)
    (fun x y z => fusionCoeff_comm k x.out y.out z.out) (sMatrix_mul_sMatrix k θ hR.1) hd
    (ψ := fun z => σ (ribbonScalarDim k θ z.out)) hmul
    (fun h0 => by
      have h1 := congrFun h0 (SimpleClass.unit k D)
      simp only [hd1, map_one, Pi.zero_apply, one_ne_zero] at h1)
  refine ⟨j, hj, ?_⟩
  have hrow := ModularData.sum_S_div_mul_S_dual_div
    (M := fun x y z : SimpleClass D => fusionCoeff k x.out y.out z.out)
    (oneJ := SimpleClass.unit k D)
    (dJ := fun x => ribbonScalarDim k θ x.out) (h.isUnit_det_sMatrix k)
    (SimpleClass.dual_involutive k) (SimpleClass.fusionCoeff_dual_unit k)
    (SimpleClass.fusionCoeff_dual_frobenius k)
    (fun x y z => fusionCoeff_comm k x.out y.out z.out) (sMatrix_mul_sMatrix k θ hR.1)
    (sMatrix_symm k θ) (sMatrix_unit_right k θ) (hR.sMatrix_dual_dual k) hd
    (hR.ribbonScalarDim_dual_out k) hd1 j
  rw [← hrow, map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← hj z, ← hj (SimpleClass.dual k z), hR.ribbonScalarDim_dual_out k z, map_pow, sq]

/-- The dimension of a modular category divided by any of its conjugates is the square of a
dimension, hence an algebraic integer. -/
theorem isIntegral_sum_dim_sq_div_ringEquiv (h : IsModular k θ) (σ : k ≃+* k) :
    IsIntegral ℤ ((∑ z : SimpleClass D, ribbonScalarDim k θ z.out ^ 2) /
      σ (∑ z : SimpleClass D, ribbonScalarDim k θ z.out ^ 2)) := by
  classical
  have := h.1.1
  have hR : IsRibbon θ := h.1.2
  obtain ⟨j, -, hj⟩ := exists_row_ringEquiv_dim k h σ
  have hd1 := ribbonScalarDim_unit_out k θ hR.1
  have hint := (ModularData.isIntegral_dim (N := fun x y z : SimpleClass D =>
      fusionCoeff k x.out y.out z.out) (one := SimpleClass.unit k D) (S := sMatrix k θ)
      (d := fun x => ribbonScalarDim k θ x.out) (sMatrix_mul_sMatrix k θ hR.1)
      (sMatrix_symm k θ) (sMatrix_unit_right k θ) hd1 j).pow 2
  by_cases h0 : (∑ z : SimpleClass D, ribbonScalarDim k θ z.out ^ 2) = 0
  · simp [h0, isIntegral_zero]
  rwa [hj, div_div_cancel₀ h0]

/-- **Conjugates of the dimensions in a modular category.**  For a simple object of a modular
category and a field automorphism `σ`, the quotient `σ (d z) / d z` is an algebraic integer:
it is the value `S z j / d z` of a character times the inverse of `d j`, whose square is
`σ D / D`. -/
theorem isIntegral_ringEquiv_div_dim (h : IsModular k θ) (σ : k ≃+* k) (z : SimpleClass D) :
    IsIntegral ℤ (σ (ribbonScalarDim k θ z.out) / ribbonScalarDim k θ z.out) := by
  classical
  have := h.1.1
  have hR : IsRibbon θ := h.1.2
  have hd : ∀ x : SimpleClass D, ribbonScalarDim k θ x.out ≠ 0 :=
    fun x => ribbonScalarDim_ne_zero k θ x.out
  obtain ⟨j, hrow, hj⟩ := exists_row_ringEquiv_dim k h σ
  have hS := ModularData.isIntegral_S_div_dim (N := fun x y z : SimpleClass D =>
      fusionCoeff k x.out y.out z.out) (one := SimpleClass.unit k D) (S := sMatrix k θ)
      (d := fun x => ribbonScalarDim k θ x.out) (sMatrix_mul_sMatrix k θ hR.1)
      (sMatrix_unit_right k θ) hd z j
  have hD : (∑ z : SimpleClass D, ribbonScalarDim k θ z.out ^ 2) ≠ 0 :=
    ModularData.sum_dim_sq_ne_zero (N := fun x y z : SimpleClass D =>
      fusionCoeff k x.out y.out z.out) (dual := SimpleClass.dual k)
      (one := SimpleClass.unit k D) (S := sMatrix k θ)
      (d := fun x => ribbonScalarDim k θ x.out) (h.isUnit_det_sMatrix k)
      (SimpleClass.dual_involutive k) (SimpleClass.fusionCoeff_dual_unit k)
      (SimpleClass.fusionCoeff_dual_frobenius k)
      (fun x y z => fusionCoeff_comm k x.out y.out z.out) (sMatrix_mul_sMatrix k θ hR.1)
      (sMatrix_symm k θ) (sMatrix_unit_right k θ) (hR.sMatrix_dual_dual k) hd
      (hR.ribbonScalarDim_dual_out k) (ribbonScalarDim_unit_out k θ hR.1)
  have hinv : IsIntegral ℤ (ribbonScalarDim k θ j.out)⁻¹ := by
    refine IsIntegral.of_pow (n := 2) two_pos ?_
    have h1 := forall_isIntegral_ringEquiv_div_iff.mpr
      (isIntegral_sum_dim_sq_div_ringEquiv k h) σ
    rw [hj, div_div, mul_comm, ← div_div, div_self hD] at h1
    rwa [inv_pow, ← one_div]
  have h2 := hS.mul hinv
  rw [hrow z, sMatrix_symm k θ j z]
  rwa [div_div, mul_comm (ribbonScalarDim k θ j.out), ← div_div, div_eq_mul_inv _
    (ribbonScalarDim k θ j.out)]

end Modular

variable [CharZero k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

section Spherical

variable [RigidCategory C] [PivotalCategoryB C] [IsSpherical C]

/-- For a spherical fusion category `C` and a field automorphism `σ`, the quotient
`dim C / σ (dim C)` is an algebraic integer: its square is a quotient of that kind for the
Drinfeld centre, a modular category. -/
theorem isIntegral_categoryDim_div_ringEquiv (hC : IsFusion k C) (σ : k ≃+* k) :
    IsIntegral ℤ (PivotalCategoryB.categoryDim k (fun a : SimpleClass C => a.out) /
      σ (PivotalCategoryB.categoryDim k (fun a : SimpleClass C => a.out))) := by
  have hdim : PivotalCategoryB.categoryDim k (fun a : SimpleClass C => a.out) ≠ 0 :=
    PivotalCategoryB.categoryDim_out_ne_zero k
  have hmod : IsModular k (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality) :=
    DrinfeldCenter.isModular_pivotalTwist k hC hdim
  have hfinZ : Finite (SimpleClass (DrinfeldCenter C)) :=
    DrinfeldCenter.finite_simpleClass k hC hdim
  let _ : Fintype (SimpleClass (DrinfeldCenter C)) := Fintype.ofFinite _
  have h := isIntegral_sum_dim_sq_div_ringEquiv k hmod σ
  simp only [ribbonScalarDim_pivotalTwist] at h
  have hsq := DrinfeldCenter.categoryDim_eq_sq k hC hdim
  unfold PivotalCategoryB.categoryDim at hsq
  rw [finsum_eq_sum_of_fintype] at hsq
  rw [hsq, map_pow, ← div_pow] at h
  exact IsIntegral.of_pow two_pos h

/-- For a simple object `X` of a braided spherical fusion category and a field automorphism
`σ`, the quotient `σ (d X) / d X` is an algebraic integer: `X` with its braiding is a simple
object of the Drinfeld centre, a modular category, of the same dimension. -/
theorem isIntegral_ringEquiv_scalarDim_div [BraidedCategory C] (hC : IsFusion k C) (X : C)
    [Simple X] (σ : k ≃+* k) :
    IsIntegral ℤ (σ (PivotalCategoryB.scalarDim k X) / PivotalCategoryB.scalarDim k X) := by
  have hdim : PivotalCategoryB.categoryDim k (fun a : SimpleClass C => a.out) ≠ 0 :=
    PivotalCategoryB.categoryDim_out_ne_zero k
  have hZ : IsFusion k (DrinfeldCenter C) := DrinfeldCenter.isFusion_of_isFusion k hC hdim
  have hmod : IsModular k (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality) :=
    DrinfeldCenter.isModular_pivotalTwist k hC hdim
  have hfinZ : Finite (SimpleClass (DrinfeldCenter C)) :=
    DrinfeldCenter.finite_simpleClass k hC hdim
  let _ : Fintype (SimpleClass (DrinfeldCenter C)) := Fintype.ofFinite _
  have hend : Function.Bijective (algebraMap k (End ((DrinfeldCenter.ofBraided C).obj X))) := by
    have hX := IsLocallyFinite.bijective_algebraMap_end k X
    have hmap : ∀ c : k, (DrinfeldCenter.forget C).map
        (algebraMap k (End ((DrinfeldCenter.ofBraided C).obj X)) c) = algebraMap k (End X) c := by
      intro c
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      exact DrinfeldCenter.forget_map_smul k c (1 : End ((DrinfeldCenter.ofBraided C).obj X))
    constructor
    · intro a b hab
      apply hX.1
      exact (hmap a).symm.trans ((congrArg (DrinfeldCenter.forget C).map hab).trans (hmap b))
    · intro f
      obtain ⟨c, hc⟩ := hX.2 ((DrinfeldCenter.forget C).map f)
      exact ⟨c, DrinfeldCenter.hom_ext ((hmap c).trans hc)⟩
  have hsimple : Simple ((DrinfeldCenter.ofBraided C).obj X) :=
    simple_of_finrank_end_eq_one k _
      ((CategoryTheory.bijective_algebraMap_end_iff_finrank _).mp hend)
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso ((DrinfeldCenter.ofBraided C).obj X)
  have key := isIntegral_ringEquiv_div_dim k hmod σ
    (SimpleClass.mk ((DrinfeldCenter.ofBraided C).obj X))
  rw [ribbonScalarDim_pivotalTwist, PivotalCategoryB.scalarDim_eq_of_iso k e,
    DrinfeldCenter.scalarDim_eq_forget] at key
  exact key

end Spherical

section Fusion

variable [RightRigidCategory C] [IsFusion k C]

/-- For a fusion category `C` and a field automorphism `σ`, the quotient `σ (dim C) / dim C` is
an algebraic integer. -/
theorem isIntegral_ringEquiv_globalDim_div (σ : k ≃+* k) :
    IsIntegral ℤ (σ (globalDim k C) / globalDim k C) := by
  refine forall_isIntegral_ringEquiv_div_iff.mpr (fun σ' => ?_) σ
  have hP : IsFusion k (SphericalCover C) := SphericalCover.isFusion k two_ne_zero
  have h := isIntegral_categoryDim_div_ringEquiv k hP σ'
  rw [← globalDim_eq_categoryDim, SphericalCover.globalDim_eq_two_mul k two_ne_zero, map_mul,
    map_ofNat, mul_div_mul_left _ _ two_ne_zero] at h
  exact h

/-- For a simple object `X` of a braided fusion category and a field automorphism `σ`, the
quotient `σ (|X|²) / |X|²` is an algebraic integer. -/
theorem isIntegral_ringEquiv_squaredNorm_div [BraidedCategory C] (X : C) [Simple X]
    (σ : k ≃+* k) : IsIntegral ℤ (σ (squaredNorm k X) / squaredNorm k X) := by
  have hP : IsFusion k (SphericalCover C) := SphericalCover.isFusion k two_ne_zero
  obtain ⟨A, hA, -, h⟩ := exists_lift_squaredNorm_eq k two_ne_zero X
  rw [h, map_pow, ← div_pow]
  exact (isIntegral_ringEquiv_scalarDim_div k hP A σ).pow 2

end Fusion

end StandardForms.GlobalDimension
