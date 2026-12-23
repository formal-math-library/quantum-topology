/-
Part of the Canon library: an invariant of order two that tells the trefoil from the trivial
knot.
-/
import Canon.Lemmas.Kontsevich.TrefoilDegreeTwo

/-!
# An invariant of order two separates the trefoil from the trivial knot

The term of degree two of the final Kontsevich integral is a Vassiliev invariant of order at
most two whose symbol sends the chord diagram of two crossing chords to its class, which is not
zero. The left trefoil and three trivial knots form the positive resolution of a singular knot
with this chord diagram, so the invariant takes different values on the left trefoil and on the
trivial knot (`Vassiliev.exists_isVassilievOfOrderLE_two_apply_leftTrefoil_ne`).
-/

open scoped Manifold

namespace Vassiliev

open Knot Kontsevich ChordDiagram

/-- There is a Vassiliev invariant of knots of order at most two that takes different values on
the left trefoil and on the trivial knot. -/
theorem exists_isVassilievOfOrderLE_two_apply_leftTrefoil_ne :
    ∃ v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 →
        ReducedSpace.degree ℂ 1 2,
      Link.IsVassilievOfOrderLE 2 v ∧ v leftTrefoil ≠ v unknot := by
  obtain ⟨v, -, hV, hS, -⟩ := exists_finalIntegral_degree_isSymbol_of
    (fun _ _ hK hK' h => Invariance.finalIntegral_eq_of_isotopic hK hK' h) 2
  refine ⟨v, hV, fun h => ?_⟩
  have hX : (OnCircles.mk (k := 1) ![[0, 1, 0, 1]] (by decide)).order = 2 := by decide
  have key := apply_leftTrefoil_sub_apply_unknot v hV.1 (by decide) (hS ⟨_, hX⟩)
  rw [h, sub_self] at key
  have key' : (0 : ReducedSpace ℂ 1) =
      ReducedSpace.of ℂ (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) := congrArg Subtype.val key
  exact ReducedSpace.of_cross_ne_zero ℂ (by decide) key'.symm

end Vassiliev
