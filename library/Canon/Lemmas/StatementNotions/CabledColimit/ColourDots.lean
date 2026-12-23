/-
Dots in the theory of colourings.
-/
import Canon.Lemmas.FloerLinks.CabledHomology.ColouringCap
import Canon.Lemmas.Lasagna.TwoHandle.KhR.CapValue

/-!
# Dots in the theory of colourings

In the lasagna algebra of colourings a class of the round unknot is a dot if and only if its values
at the constant colourings have the sum `1`.

## Main results

* `FloerLinks.ColouringTheory.isDot_iff`.
-/

open scoped Manifold ContDiff DirectSum
open Lasagna Metric Set

noncomputable section

namespace FloerLinks.ColouringTheory

variable {C : Type} {R : Type} [CommRing R]

/-- The empty diagram has the value `1`. -/
theorem values_noBalls [Finite C] (c : LocallyConstant emptySphereLink.carrier C) :
    values C R _ _ ((colouringTheory C R).evaluate Diagram.noBalls (fun e => e.elim)
      fun e => e.elim) c = 1 := by
  have : IsEmpty Diagram.noBalls.surface.carrier := isEmpty_coe_sort.2 Diagram.noBalls_carrier
  exact (congrFun (values_evaluation Diagram.noBalls (fun e => e.elim) fun e => e.elim) c).trans
    (stateSum_of_isEmpty Diagram.noBalls _ c)

/-- The unit spans the module of the empty link. -/
theorem unitSpans_colouringTheory [Finite C] : (colouringTheory C R).UnitSpans := by
  intro p y
  obtain ⟨_⟩ := nonempty_unique_colouring (C := C) emptySphereLink.carrier
  refine ⟨values C R _ p y default, ?_⟩
  rw [Theory.unitClass, ← DirectSum.lof_eq_of R, ← DirectSum.lof_eq_of R, ← map_smul,
    DirectSum.lof_eq_of, DirectSum.lof_eq_of]
  refine of_eq_of_values_eq (funext fun c => ?_)
  refine Eq.trans ?_ (congrFun (map_smul (values C R _ _) _ _) c).symm
  refine Eq.trans ?_ (congrArg (_ * ·) (values_noBalls c)).symm
  exact (congrArg (values C R _ p y) (Subsingleton.elim c default)).trans (mul_one _).symm

/-- **Dots in the theory of colourings** are the classes whose values at the constant colourings of
the unknot have the sum `1`. -/
theorem isDot_iff [Fintype C] {x : (colouringTheory C R).space roundUnknot (0, ((1 : ℕ) : ℤ) - 1)} :
    (colouringTheory C R).IsDot x ↔
      ∑ y, values C R roundUnknot _ x (LocallyConstant.const _ y) = 1 := by
  refine ⟨fun h => sum_values_of_cap h, fun h => ?_⟩
  obtain ⟨E, hE, _⟩ := exists_connected_cap
  refine Theory.isDot_of_evaluate unitSpans_colouringTheory (E := E) hE
    (of_eq_of_values_eq (funext fun c => ?_))
  exact (congrFun (values_evaluation E (fun _ => (0, ((1 : ℕ) : ℤ) - 1)) fun _ => x) c).trans
    ((stateSum_of_connectedSpace E _ c).trans (h.trans (values_noBalls c).symm))

end FloerLinks.ColouringTheory

end
