/-
Witt equivalence as the congruence modulo Drinfeld centres.
-/
import Canon.Lemmas.TensorCat.WittGroup.ClassGroup

/-!
# Witt equivalence and the congruence modulo Drinfeld centres

The monoid of braided equivalence classes of non-degenerate braided fusion categories carries the
congruence `wittCon` that identifies two classes when their products with the classes of some
Drinfeld centres are equal. On the classes of two categories it is Witt equivalence, and every
member of the monoid is the class of a category, so the congruence is determined by Witt
equivalence.

* `SharedLemmasB.wittCon_mk_iff_isWittEquivalent`: the congruence is Witt equivalence.
* `SharedLemmasB.wittCon_iff`: the same for arbitrary members of the monoid.
-/

open TensorCat TensorCat.NondegenerateBraidedFusionCat

universe v

namespace SharedLemmasB

variable {k : Type v} [Field k] [IsAlgClosed k] [CharZero k]

attribute [local instance] category preadditive linear monoidalCategory braidedCategory

/-- Two non-degenerate braided fusion categories have congruent classes exactly when they are Witt
equivalent. -/
theorem wittCon_mk_iff_isWittEquivalent (C D : NondegenerateBraidedFusionCat.{v, v} k) :
    wittCon k (BraidedClass.mk C) (BraidedClass.mk D) ↔ IsWittEquivalent k C.Obj D.Obj :=
  (Con.eq _).symm.trans wittClass_eq_iff_isWittEquivalent

/-- Two members of the monoid of classes are congruent exactly when the categories of which they
are the classes are Witt equivalent, whichever categories are chosen. -/
theorem wittCon_iff (x y : BraidedClass k) :
    wittCon k x y ↔ ∃ C D : NondegenerateBraidedFusionCat.{v, v} k,
      BraidedClass.mk C = x ∧ BraidedClass.mk D = y ∧ IsWittEquivalent k C.Obj D.Obj := by
  constructor
  · intro h
    obtain ⟨C, rfl⟩ := BraidedClass.mk_surjective x
    obtain ⟨D, rfl⟩ := BraidedClass.mk_surjective y
    exact ⟨C, D, rfl, rfl, (wittCon_mk_iff_isWittEquivalent C D).1 h⟩
  · rintro ⟨C, D, rfl, rfl, h⟩
    exact (wittCon_mk_iff_isWittEquivalent C D).2 h

end SharedLemmasB
