import Canon.Other.Proofs.Category.Semisimple.Defs

/-!
# Semisimple categories and isomorphism classes of simple objects

The basic properties of the classes of simple objects: two classes agree exactly when the objects
are isomorphic, and a representative of a class is determined up to isomorphism.
-/

universe v u

namespace Canon

open CategoryTheory Limits

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

namespace SimpleClass

theorem mk_eq_mk_iff {X Y : C} [Simple X] [Simple Y] : mk X = mk Y ↔ Nonempty (X ≅ Y) :=
  Quotient.eq (r := simpleObjectSetoid C)

theorem mk_surjective (s : SimpleClass C) : ∃ (X : C) (_ : Simple X), mk X = s := by
  obtain ⟨⟨X, hX⟩, rfl⟩ := Quotient.mk_surjective (s := simpleObjectSetoid C) s
  exact ⟨X, hX, rfl⟩

@[simp]
theorem mk_rep (s : SimpleClass C) : mk s.rep = s :=
  Quotient.out_eq s

theorem rep_mk (X : C) [Simple X] : Nonempty ((mk X).rep ≅ X) :=
  mk_eq_mk_iff.mp (mk_rep (mk X))

theorem eq_of_iso {s t : SimpleClass C} (e : s.rep ≅ t.rep) : s = t := by
  rw [← mk_rep s, ← mk_rep t]
  exact mk_eq_mk_iff.mpr ⟨e⟩

end SimpleClass

end Canon
