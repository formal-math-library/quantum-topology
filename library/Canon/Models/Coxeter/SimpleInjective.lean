import Canon.Lemmas.Coxeter.GeometricLiftable
import Mathlib.GroupTheory.Coxeter.Basic

/-!
# The simple reflections of a Coxeter system are distinct

The reflections of the geometric representation at distinct indices differ, so the simple
reflections of any Coxeter system are pairwise distinct.
-/

namespace CoxeterSimple

/-- The simple reflections of a Coxeter system are pairwise distinct. -/
theorem simple_injective {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) : Function.Injective cs.simple := by
  intro i j h
  apply refl_injective M
  rw [← geomRep_simple M cs i, ← geomRep_simple M cs j, h]

/-- Simple reflections at distinct indices are distinct. -/
theorem simple_ne {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    {i j : B} (h : i ≠ j) : cs.simple i ≠ cs.simple j :=
  (simple_injective cs).ne h

/-- The set of simple reflections has as many elements as the index type. -/
theorem card_range_simple {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) : Nat.card (Set.range cs.simple) = Nat.card B :=
  Nat.card_range_of_injective (simple_injective cs)

end CoxeterSimple
