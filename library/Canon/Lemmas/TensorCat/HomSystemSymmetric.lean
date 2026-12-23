/-
The symmetric structure of the category of a system of morphism spaces, and the linear
category of the ordered group of the integers, which is not semisimple.
-/
import Canon.Lemmas.TensorCat.HomSystem
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Canon.TensorCat.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Symmetry of the category of a system of morphism spaces

When the labels form a commutative monoid, the category `H.Cat` of a system of morphism
spaces in a commutative algebra is symmetric: the braiding of two objects has the value `1`.

For the system of the ordered group of the integers over a field `k`, with the scalars from
`a` to `b` when `a ≤ b` and zero otherwise, no object is simple, so the category is not
semisimple, although the endomorphisms of every object are the scalars.

* `TensorCat.HomSystem.symmetricCategory`: the symmetric structure.
* `TensorCat.HomSystem.not_simple_ofLE_int`: no object of the category of the ordered group of
  the integers is simple.
* `TensorCat.HomSystem.not_isSemisimple_ofLE_int`: this category is not semisimple.
* `TensorCat.HomSystem.bijective_algebraMap_end_ofLE`: the endomorphisms of its objects are
  the scalars.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe u₁ u₂ u₃

namespace HomSystem

section Comm

variable {k : Type u₁} [CommRing k] {S : Type u₂} [CommRing S] [Algebra k S]
  {A : Type u₃} [AddCommMonoid A] {H : HomSystem k S A}

/-- For a commutative monoid of labels the category of a system of morphism spaces is
symmetric: the braiding of two objects has the value `1`. -/
instance symmetricCategory : SymmetricCategory H.Cat where
  braiding X Y := isoOfEq (add_comm X.as Y.as)
  braiding_naturality_right X _ _ f := hom_ext (by simp)
  braiding_naturality_left f X := hom_ext (by simp)
  hexagon_forward X Y Z := hom_ext (by simp)
  hexagon_reverse X Y Z := hom_ext (by simp)
  symmetry X Y := hom_ext (by simp)

@[simp] theorem braiding_hom_val (X Y : H.Cat) : (β_ X Y).hom.1 = 1 := rfl

@[simp] theorem braiding_inv_val (X Y : H.Cat) : (β_ X Y).inv.1 = 1 := rfl

end Comm

section Int

variable {k : Type u₁} [Field k]

/-- No object of the linear category of the ordered group of the integers is simple: the
morphism with value `1` from the object `a - 1` to the object `a` is a monomorphism, not
zero, and not an isomorphism. -/
theorem not_simple_ofLE_int (X : (ofLE k k ℤ).Cat) : ¬ Simple X := by
  intro h
  let Y : (ofLE k k ℤ).Cat := ⟨X.as - 1⟩
  let f : Y ⟶ X := homMk 1 (mem_ofLE_of_le (sub_le_self X.as zero_le_one) 1)
  have hmono : Mono f := ⟨fun g g' hgg' => hom_ext (by
    have h1 := congrArg Subtype.val hgg'
    simpa [f] using h1)⟩
  have hne : f ≠ 0 := fun h0 => one_ne_zero (α := k) (congrArg Subtype.val h0)
  have hiso : IsIso f := (Simple.mono_isIso_iff_nonzero f).2 hne
  have hinv : inv f = 0 :=
    eq_zero_of_not_le _ (not_le.2 (sub_one_lt X.as))
  have hid : (𝟙 Y : Y ⟶ Y) = 0 := by
    rw [← IsIso.hom_inv_id f, hinv, Limits.comp_zero]
  exact one_ne_zero (α := k) (congrArg Subtype.val hid)

/-- The linear category of the ordered group of the integers over a field is not semisimple:
it has no simple object, and its unit object is not zero. -/
theorem not_isSemisimple_ofLE_int : ¬ IsSemisimple (ofLE k k ℤ).Cat := by
  intro h
  have h0 := (h.isSemisimpleObject (𝟙_ (ofLE k k ℤ).Cat)).isZero_of_forall_not_simple
    not_simple_ofLE_int
  exact one_ne_zero (α := k) (congrArg Subtype.val ((Limits.IsZero.iff_id_eq_zero _).1 h0))

/-- The endomorphisms of every object of the linear category of a preordered monoid over a
field are the scalars. -/
theorem bijective_algebraMap_end_ofLE {A : Type u₃} [AddMonoid A] [Preorder A] [AddLeftMono A]
    [AddRightMono A] (X : (ofLE k k A).Cat) :
    Function.Bijective (algebraMap k (End X)) := by
  constructor
  · intro c c' h
    have h1 := congrArg Subtype.val h
    rwa [algebraMap_end_val, algebraMap_end_val] at h1
  · intro f
    exact ⟨f.1, hom_ext (by rw [algebraMap_end_val]; rfl)⟩

end Int

end HomSystem

end TensorCat
