import Canon.TensorCat.Modular
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.FusionRules
import Canon.Lemmas.TensorCat.Premodular
import Canon.Lemmas.Pivotal.DualFamily
import Canon.Lemmas.Pivotal.Ribbon

/-!
# The twist as a scalar

Let `θ` be an automorphism of the identity functor of a braided monoidal category.  This file
collects what is needed of the scalars `TensorCat.twistScalar k θ X` of `θ` on objects whose
endomorphism ring is the ground field `k` (the simple objects of a fusion category over an
algebraically closed field).

For arbitrary objects:

* `TensorCat.twistScalar_ne_zero`: the scalar of `θ_X` is not zero.
* `TensorCat.IsRibbon.twistScalar_rightDual`: for a ribbon structure, `θ_{X^*} = θ_X` as
  scalars.
* `TensorCat.IsTwist.ribbonTrace_twist_tensor`: the trace of `θ_{X ⊗ Y}` is `θ_X θ_Y` times
  the trace of the double braiding.

On the classes of simple objects of a fusion category over an algebraically closed field, with
the unit class `TensorCat.SimpleClass.unit` and the dual class `TensorCat.SimpleClass.dual`:

* `TensorCat.twistScalar_out_ne_zero`, `TensorCat.IsTwist.twistScalar_unit_out`,
  `TensorCat.IsRibbon.twistScalar_dual_out`;
* `TensorCat.IsTwist.twistScalar_mul_twistScalar_mul_sMatrix`: formula (8.48) of
  Etingof–Gelaki–Nikshych–Ostrik, `θ_X θ_Y s_{XY} = ∑_Z N_{XY}^Z θ_Z dim Z`.
-/

open CategoryTheory MonoidalCategory Module

universe w v u

namespace TensorCat

section Scalar

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- The twist of an object whose endomorphism ring is `k` is the multiple of the identity by
its scalar. -/
theorem twistScalar_smul_id (θ : 𝟭 C ≅ 𝟭 C) {X : C}
    (hX : Function.Bijective (algebraMap k (End X))) :
    twistScalar k θ X • 𝟙 X = θ.hom.app X :=
  endScalar_smul_id_eq hX (θ.hom.app X)

/-- The scalar of the twist on an object whose endomorphism ring is `k` is not zero. -/
theorem twistScalar_ne_zero (θ : 𝟭 C ≅ 𝟭 C) {X : C}
    (hX : Function.Bijective (algebraMap k (End X))) : twistScalar k θ X ≠ 0 :=
  endScalar_ne_zero_of_isIso hX (θ.hom.app X)

/-- The scalar of the twist is the same on isomorphic objects. -/
theorem twistScalar_eq_of_iso (θ : 𝟭 C ≅ 𝟭 C) {X Y : C} (e : X ≅ Y) :
    twistScalar k θ X = twistScalar k θ Y :=
  endScalar_app_eq_of_iso k θ.hom e

variable [MonoidalCategory C]

/-- The scalar of a twist on the unit object is `1`, when the unit object is not zero. -/
theorem IsTwist.twistScalar_unit [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} (h : IsTwist θ)
    (h1 : 𝟙 (𝟙_ C) ≠ 0) : twistScalar k θ (𝟙_ C) = 1 := by
  unfold twistScalar
  rw [h.app_unit]
  exact endScalar_id k h1

variable [RightRigidCategory C] [MonoidalPreadditive C]

/-- The dual morphism of a scalar multiple of the identity of `X` is the same multiple of the
identity of the dual of `X`. -/
theorem rightAdjointMate_smul_id [MonoidalLinear k C] (a : k) (X : C) :
    rightAdjointMate (a • 𝟙 X) = a • 𝟙 (Xᘁ : C) := by
  rw [← rightAdjointMate_id]
  simp [rightAdjointMate]

variable [BraidedCategory C]

/-- For a ribbon structure the twist of the dual of `X` has the same scalar as the twist of
`X`, for `X` with endomorphism ring `k`: `θ_{X^*} = θ_X`. -/
theorem IsRibbon.twistScalar_rightDual [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (h : IsRibbon θ)
    {X : C} (hX : Function.Bijective (algebraMap k (End X))) :
    twistScalar k θ (Xᘁ : C) = twistScalar k θ X := by
  have h1 : θ.hom.app (Xᘁ : C) = twistScalar k θ X • 𝟙 (Xᘁ : C) := by
    rw [← h.2 X, ← rightAdjointMate_smul_id, twistScalar_smul_id k θ hX]
  have h2 : 𝟙 (Xᘁ : C) ≠ 0 :=
    Pivotal.id_ne_zero_dual X (Xᘁ : C) (id_ne_zero_of_bijective_algebraMap hX)
  conv_lhs => rw [twistScalar, h1]
  exact endScalar_smul_id k h2 _

/-- The trace of the twist of a tensor product of two objects with endomorphism ring `k` is
the product of the two twist scalars times the trace of the double braiding. -/
theorem IsTwist.ribbonTrace_twist_tensor [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (h : IsTwist θ)
    {X Y : C} (hX : Function.Bijective (algebraMap k (End X)))
    (hY : Function.Bijective (algebraMap k (End Y))) :
    ribbonTrace θ (θ.hom.app (X ⊗ Y)) =
      (twistScalar k θ X * twistScalar k θ Y) • sPairing θ X Y := by
  have h1 : (β_ X Y).hom ≫ (β_ Y X).hom ≫ (θ.hom.app X ⊗ₘ θ.hom.app Y) =
      (twistScalar k θ X * twistScalar k θ Y) • ((β_ X Y).hom ≫ (β_ Y X).hom) := by
    rw [← twistScalar_smul_id k θ hX, ← twistScalar_smul_id k θ hY]
    simp [tensorHom_def, smul_smul, mul_comm]
  rw [h X Y, h1, ribbonTrace_smul]
  rfl

end Scalar

section Classes

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- The scalar of the twist on the representative of a class of simple objects is not zero. -/
theorem twistScalar_out_ne_zero [IsAlgClosed k] [IsLocallyFinite k C] (θ : 𝟭 C ≅ 𝟭 C)
    (a : SimpleClass C) : twistScalar k θ a.out ≠ 0 :=
  twistScalar_ne_zero k θ (IsLocallyFinite.bijective_algebraMap_end k a.out)

variable [MonoidalCategory C] [BraidedCategory C] [IsFusion k C]

/-- The scalar of a twist on the unit class of a fusion category is `1`. -/
theorem IsTwist.twistScalar_unit_out {θ : 𝟭 C ≅ 𝟭 C} (h : IsTwist θ) :
    twistScalar k θ (SimpleClass.unit k C).out = 1 := by
  obtain ⟨e⟩ := SimpleClass.nonempty_unit_out_iso (C := C) k
  have h1 : 𝟙 (𝟙_ C) ≠ 0 := id_ne_zero_of_bijective_algebraMap (k := k) IsTensor.unit_end
  rw [twistScalar_eq_of_iso k θ e]
  exact h.twistScalar_unit k h1

variable [IsAlgClosed k] [RightRigidCategory C]

/-- For a ribbon structure on a fusion category the twist has the same scalar on a class of
simple objects and on its dual class: `θ_{X^*} = θ_X`. -/
theorem IsRibbon.twistScalar_dual_out {θ : 𝟭 C ≅ 𝟭 C} (h : IsRibbon θ) (a : SimpleClass C) :
    twistScalar k θ (SimpleClass.dual k a).out = twistScalar k θ a.out := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨e⟩ := SimpleClass.nonempty_dual_out_iso k a (a.outᘁ : C)
  rw [twistScalar_eq_of_iso k θ e]
  exact h.twistScalar_rightDual k (IsLocallyFinite.bijective_algebraMap_end k a.out)

/-- Formula (8.48) of Etingof–Gelaki–Nikshych–Ostrik for a twist `θ` on a braided fusion
category over an algebraically closed field: `θ_X θ_Y s_{XY} = ∑_Z N_{XY}^Z θ_Z dim Z`, the sum
over the classes of simple objects. -/
theorem IsTwist.twistScalar_mul_twistScalar_mul_sMatrix [Fintype (SimpleClass C)]
    {θ : 𝟭 C ≅ 𝟭 C} (h : IsTwist θ) (x y : SimpleClass C) :
    twistScalar k θ x.out * twistScalar k θ y.out * sMatrix k θ x y =
      ∑ z : SimpleClass C, (fusionCoeff k x.out y.out z.out : k) *
        (twistScalar k θ z.out * ribbonScalarDim k θ z.out) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hu : Function.Bijective (algebraMap k (End (𝟙_ C))) := IsTensor.unit_end
  have hb := fun z : SimpleClass C => IsLocallyFinite.bijective_algebraMap_end k z.out
  have h1 := h.ribbonTrace_twist_tensor k (hb x) (hb y)
  have h2 := endScalar_ribbonTrace_app_eq_sum k θ (𝟭 C) θ.hom (x.out ⊗ y.out)
  have h3 : ∀ z : SimpleClass C, ribbonTrace θ (θ.hom.app z.out) =
      twistScalar k θ z.out • ribbonDim θ z.out := fun z => by
    conv_lhs => rw [← twistScalar_smul_id k θ (hb z)]
    exact ribbonTrace_smul θ _ _
  rw [h1, endScalar_smul hu] at h2
  rw [sMatrix, h2]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [h3, endScalar_smul hu]
  rfl

end Classes

end TensorCat
