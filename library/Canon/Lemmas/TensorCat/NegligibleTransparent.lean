/-
Objects whose classes centralize each other in the quotient by the negligible morphisms.
-/
import Canon.TensorCat.Centralizer
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.NegligibleQuotient
import Canon.Lemmas.TensorCat.PivotalDim
import Canon.Lemmas.TensorCat.QuotientBraided

/-!
# Transparency modulo the negligible morphisms

Let `C` be a pivotal braided linear monoidal category over a field `k`, and `Q` its quotient by
the tensor ideal of negligible morphisms.  This file reads two facts about the classes of
objects in `Q` as equations between traces in `C` itself.

* If the classes of `X` and `Y` centralize each other in `Q`, the double braiding of `X` and `Y`
  and the identity of `X ⊗ Y` have the same left trace and the same right trace
  (`TensorIdeal.leftTrace_braiding_comp_braiding_of_centralize`,
  `TensorIdeal.rightTrace_braiding_comp_braiding_of_centralize`): their difference is
  negligible.  For a general tensor ideal `I`, the classes centralize each other exactly when
  this difference is a member of `I` (`TensorIdeal.centralize_quotientFunctor_obj_iff`).
* If `C` is spherical and the class of `X` is not zero and has only scalar endomorphisms, the
  dimension of `X` is not zero (`TensorIdeal.leftTrace_id_ne_zero_of_forall_exists_eq_smul`);
  over an algebraically closed field this holds when the class of `X` is a simple object of a
  locally finite quotient, a fusion category for instance
  (`TensorIdeal.leftTrace_id_ne_zero_of_simple_quotient`,
  `TensorIdeal.rightTrace_id_ne_zero_of_simple_quotient`).

Together they give the comparison of scalars used for transparent objects
(`TensorIdeal.eq_of_centralize_of_rightTrace_eq_smul`): if the trace of the double braiding of
`X` and `Y` is `a` times the dimension of `X`, the dimension of `Y` is `b`, the dimension of `X`
is not zero and the classes of `X` and `Y` centralize each other in `Q`, then `a = b`.
-/

universe w v u

namespace CategoryTheory

open MonoidalCategory PivotalCategoryB

namespace TensorIdeal

section Braided

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  (I : TensorIdeal k C)

/-- The classes of two objects centralize each other in the quotient by a tensor ideal exactly
when the double braiding of the two objects differs from the identity by a member of the
ideal. -/
theorem centralize_quotientFunctor_obj_iff (X Y : C) :
    TensorCat.Centralize (I.quotientFunctor.obj X) (I.quotientFunctor.obj Y) ↔
      (β_ X Y).hom ≫ (β_ Y X).hom - 𝟙 (X ⊗ Y) ∈ I.hom (X ⊗ Y) (X ⊗ Y) := by
  rw [← quotientFunctor_map_eq_iff, Functor.map_comp, Functor.map_id]
  rfl

end Braided

section Negligible

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- A member of the negligible ideal has right trace zero against every morphism in the opposite
direction. -/
theorem rightTrace_comp_of_mem_negligible {X Y : C} {f : X ⟶ Y}
    (hf : f ∈ (negligible k C).hom X Y) (g : Y ⟶ X) : rightTrace (f ≫ g) = 0 := by
  by_cases h : ∃ J : TensorIdeal k C, ∀ (X Y : C) (f : X ⟶ Y),
      f ∈ J.hom X Y ↔ ∀ g : Y ⟶ X, leftTrace (f ≫ g) = 0
  · obtain ⟨J, hJ⟩ := h
    rw [negligible_eq_of_forall_mem_iff J hJ] at hf
    exact (J.forall_mem_iff_rightTrace_of_forall_mem_iff_leftTrace hJ X Y f).1 hf g
  · rw [negligible_eq_bot_of_not_exists h, mem_bot_iff] at hf
    rw [hf, Limits.zero_comp, rightTrace_zero]

/-- Two endomorphisms that differ by a negligible morphism have the same left trace. -/
theorem leftTrace_eq_of_sub_mem_negligible {X : C} {f g : X ⟶ X}
    (h : f - g ∈ (negligible k C).hom X X) : leftTrace f = leftTrace g := by
  have h1 := leftTrace_comp_of_mem_negligible h (𝟙 X)
  rw [Category.comp_id] at h1
  have h2 : f = (f - g) + g := (sub_add_cancel f g).symm
  rw [h2, leftTrace_add, h1, zero_add]

/-- Two endomorphisms that differ by a negligible morphism have the same right trace. -/
theorem rightTrace_eq_of_sub_mem_negligible {X : C} {f g : X ⟶ X}
    (h : f - g ∈ (negligible k C).hom X X) : rightTrace f = rightTrace g := by
  have h1 := rightTrace_comp_of_mem_negligible h (𝟙 X)
  rw [Category.comp_id] at h1
  have h2 : f = (f - g) + g := (sub_add_cancel f g).symm
  rw [h2, rightTrace_add, h1, zero_add]

section Centralize

variable [BraidedCategory C]

/-- **Transparency modulo the negligible morphisms, left trace.**  In a pivotal braided linear
monoidal category, if the classes of `X` and `Y` in the quotient by the negligible morphisms
centralize each other, then the left trace of the double braiding of `X` and `Y` is the left
trace of the identity of `X ⊗ Y`: the difference of the two morphisms is negligible. -/
theorem leftTrace_braiding_comp_braiding_of_centralize (X Y : C)
    (h : TensorCat.Centralize ((negligible k C).quotientFunctor.obj X)
      ((negligible k C).quotientFunctor.obj Y)) :
    leftTrace ((β_ X Y).hom ≫ (β_ Y X).hom) = leftTrace (𝟙 (X ⊗ Y)) :=
  leftTrace_eq_of_sub_mem_negligible
    (((negligible k C).centralize_quotientFunctor_obj_iff X Y).1 h)

/-- **Transparency modulo the negligible morphisms, right trace.**  In a pivotal braided linear
monoidal category, if the classes of `X` and `Y` in the quotient by the negligible morphisms
centralize each other, then the right trace of the double braiding of `X` and `Y` is the right
trace of the identity of `X ⊗ Y`. -/
theorem rightTrace_braiding_comp_braiding_of_centralize (X Y : C)
    (h : TensorCat.Centralize ((negligible k C).quotientFunctor.obj X)
      ((negligible k C).quotientFunctor.obj Y)) :
    rightTrace ((β_ X Y).hom ≫ (β_ Y X).hom) = rightTrace (𝟙 (X ⊗ Y)) :=
  rightTrace_eq_of_sub_mem_negligible
    (((negligible k C).centralize_quotientFunctor_obj_iff X Y).1 h)

end Centralize

section Dimension

variable [IsSpherical C]

/-- In a spherical linear category, an object whose class modulo the negligible morphisms is
not zero and has only scalar endomorphisms has a nonzero dimension: otherwise every
endomorphism of the object would have trace zero, and its identity would be negligible. -/
theorem leftTrace_id_ne_zero_of_forall_exists_eq_smul (X : C)
    (hX : 𝟙 ((negligible k C).quotientFunctor.obj X) ≠ 0)
    (hend : ∀ f : (negligible k C).quotientFunctor.obj X ⟶ (negligible k C).quotientFunctor.obj X,
      ∃ c : k, f = c • 𝟙 ((negligible k C).quotientFunctor.obj X)) :
    leftTrace (𝟙 X) ≠ 0 := by
  intro h0
  apply hX
  rw [← Functor.map_id, quotientFunctor_map_eq_zero_iff,
    mem_negligible_iff_forall_leftTrace_comp_eq_zero]
  intro g
  rw [Category.id_comp]
  obtain ⟨c, hc⟩ := hend ((negligible k C).quotientFunctor.map g)
  have h1 : g - c • 𝟙 X ∈ (negligible k C).hom X X := by
    rw [← quotientFunctor_map_eq_iff, hc, Functor.map_smul, Functor.map_id]
  rw [leftTrace_eq_of_sub_mem_negligible h1, leftTrace_smul, h0, smul_zero]

variable [IsAlgClosed k]

/-- **The dimension of an object that is simple modulo the negligible morphisms.**  Let `C` be
a spherical linear category over an algebraically closed field whose quotient by the negligible
morphisms is locally finite, a fusion category for instance.  If the class of `X` in the
quotient is simple, the dimension of `X`, the left trace of its identity in `C`, is not zero. -/
theorem leftTrace_id_ne_zero_of_simple_quotient
    [TensorCat.IsLocallyFinite k (negligible k C).Quotient]
    (X : C) (hX : Simple ((negligible k C).quotientFunctor.obj X)) :
    leftTrace (𝟙 X) ≠ 0 :=
  leftTrace_id_ne_zero_of_forall_exists_eq_smul X (id_nonzero _) fun f =>
    (TensorCat.exists_smul_id_eq (TensorCat.IsLocallyFinite.bijective_algebraMap_end k _) f).imp
      fun _ hc => hc.symm

/-- The right trace of the identity of an object of a spherical linear category over an
algebraically closed field whose class modulo the negligible morphisms is a simple object of a
locally finite quotient is not zero. -/
theorem rightTrace_id_ne_zero_of_simple_quotient
    [TensorCat.IsLocallyFinite k (negligible k C).Quotient]
    (X : C) (hX : Simple ((negligible k C).quotientFunctor.obj X)) :
    rightTrace (𝟙 X) ≠ 0 := by
  rw [← IsSpherical.leftTrace_eq_rightTrace]
  exact leftTrace_id_ne_zero_of_simple_quotient X hX

end Dimension

section Scalars

variable [IsSpherical C] [BraidedCategory C]

/-- **Comparison of scalars for objects transparent modulo the negligible morphisms.**  Let `C`
be a spherical braided linear category whose unit object has only scalar endomorphisms, and let
the classes of `X` and `Y` in the quotient by the negligible morphisms centralize each other.
If the trace of the double braiding of `X` and `Y` is `a` times the dimension of `X`, the
dimension of `Y` is the scalar `b`, and the dimension of `X` is not zero, then `a = b`. -/
theorem eq_of_centralize_of_rightTrace_eq_smul
    (hunit : Function.Bijective (algebraMap k (End (𝟙_ C)))) {X Y : C}
    (h : TensorCat.Centralize ((negligible k C).quotientFunctor.obj X)
      ((negligible k C).quotientFunctor.obj Y))
    (hX : leftTrace (𝟙 X) ≠ 0) {a b : k}
    (ha : rightTrace ((β_ X Y).hom ≫ (β_ Y X).hom) = a • rightTrace (𝟙 X))
    (hb : rightTrace (𝟙 Y) = b • 𝟙 (𝟙_ C)) : a = b := by
  have h1 := leftTrace_braiding_comp_braiding_of_centralize X Y h
  rw [IsSpherical.leftTrace_eq_rightTrace, ha, ← IsSpherical.leftTrace_eq_rightTrace,
    leftTrace_id_tensor k hunit, IsSpherical.leftTrace_eq_rightTrace (𝟙 Y), hb] at h1
  have h2 : leftTrace (𝟙 X) = scalarDim k X • 𝟙 (𝟙_ C) :=
    (TensorCat.endScalar_smul_id_eq hunit (dim X)).symm
  have h3 : scalarDim k X ≠ 0 := by
    intro h0
    exact hX (by rw [h2, h0, zero_smul])
  rw [h2, smul_smul, smul_smul] at h1
  have h4 := TensorCat.smul_id_injective k (TensorCat.id_ne_zero_of_bijective_algebraMap hunit) h1
  exact mul_right_cancel₀ h3 (h4.trans (mul_comm _ _))

end Scalars

end Negligible

end TensorIdeal

end CategoryTheory
