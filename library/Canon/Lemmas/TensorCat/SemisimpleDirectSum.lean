/-
Semisimple objects as finite direct sums of simple objects.
-/
import Canon.Lemmas.TensorCat.SimpleBicone
import Canon.TensorCat.Basic

/-!
# Semisimple objects and finite direct sums of simple objects

`TensorCat.IsSemisimpleObject X` says that `X` is isomorphic to the point of a bilimit bicone
over a family of simple objects indexed by some `Fin n`. The lemmas here are its basic API.

* `TensorCat.IsSemisimpleObject.of_bicone`, `TensorCat.IsSemisimpleObject.exists_bicone`: the
  definition, read in the two directions.
* `TensorCat.exists_bicone_simple`: the decomposition of an object of a semisimple category.
* `TensorCat.IsSemisimpleObject.of_iso`, `TensorCat.IsSemisimpleObject.of_binaryBicone`:
  semisimple objects are closed under isomorphism and binary direct sums.
* `TensorCat.IsSemisimpleObject.exists_simple_retract`: a semisimple object that is not zero
  has a simple direct summand.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits

universe w v u

variable {C : Type u} [Category.{v} C]

/-- The point of a bilimit bicone over a finite family of simple objects, and every object
isomorphic to it, is semisimple. -/
theorem IsSemisimpleObject.of_bicone [HasZeroMorphisms C] {X : C}
    (h : ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ i, Simple (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt)) :
    IsSemisimpleObject X :=
  h

/-- A semisimple object is isomorphic to the point of a bilimit bicone over a family of simple
objects indexed by some `Fin n`. -/
theorem IsSemisimpleObject.exists_bicone [HasZeroMorphisms C] {X : C}
    (h : IsSemisimpleObject X) :
    ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ i, Simple (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt) :=
  h

/-- Being semisimple is invariant under isomorphism. -/
theorem IsSemisimpleObject.of_iso [HasZeroMorphisms C] {X Y : C} (e : X ≅ Y)
    (h : IsSemisimpleObject X) : IsSemisimpleObject Y :=
  exists_bicone_simple_of_iso e h

/-- If `X` is a biproduct of `Y` and `Z` (in the form of a binary bicone that is a bilimit)
and `Y`, `Z` are semisimple, then `X` is semisimple: the two families of simple summands,
taken together, have `X` as direct sum. -/
theorem IsSemisimpleObject.of_binaryBicone [Preadditive C] {Y Z : C}
    (c : BinaryBicone Y Z) (hc : c.IsBilimit) (hY : IsSemisimpleObject Y)
    (hZ : IsSemisimpleObject Z) : IsSemisimpleObject c.pt :=
  exists_bicone_of_binaryBicone (fun S => Simple S) c hc hY hZ

/-- A semisimple object that is not a zero object has a simple direct summand: a simple
object `S` with morphisms `i : S ⟶ X` and `p : X ⟶ S` such that `i ≫ p = 𝟙 S`. -/
theorem IsSemisimpleObject.exists_simple_retract [HasZeroMorphisms C] {X : C}
    (h : IsSemisimpleObject X) (hX : ¬ IsZero X) :
    ∃ (S : C) (_ : Simple S) (i : S ⟶ X) (p : X ⟶ S), i ≫ p = 𝟙 S := by
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := h
  rcases n with _ | n
  · refine absurd ((IsZero.iff_id_eq_zero _).2 ?_) hX
    have h0 : 𝟙 b.pt = 0 := hb.isColimit.hom_ext fun ⟨i⟩ => i.elim0
    rw [← e.hom_inv_id, ← Category.comp_id e.hom, h0, comp_zero, zero_comp]
  · exact ⟨S 0, hS 0, b.ι 0 ≫ e.inv, e.hom ≫ b.π 0, by simp⟩

/-- In a category without simple objects the only semisimple objects are the zero objects. -/
theorem IsSemisimpleObject.isZero_of_forall_not_simple [HasZeroMorphisms C] {X : C}
    (h : IsSemisimpleObject X) (hC : ∀ S : C, ¬ Simple S) : IsZero X := by
  by_contra hX
  obtain ⟨S, hS, -⟩ := h.exists_simple_retract hX
  exact hC S hS

section Linear

variable [Preadditive C] (k : Type w) [Field k] [Linear k C]

/-- In a semisimple category every object is a direct sum of finitely many simple objects.
This is the form used in a category that is also locally finite over a field `k`. -/
theorem exists_bicone_simple [IsLocallyFinite k C] [IsSemisimple C] (X : C) :
    ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ i, Simple (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt) :=
  IsSemisimple.isSemisimpleObject X

end Linear

end TensorCat
