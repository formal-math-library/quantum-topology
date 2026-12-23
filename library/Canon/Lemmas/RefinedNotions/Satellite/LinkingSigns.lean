/-
Linking numbers of a link diagram with two orientations.
-/
import Canon.Diagram.Linking

/-!
# Linking numbers and orientations

Two orientations of a link diagram agree or are opposite along each component.  So the linking
number of two components is the same in both, up to a sign that is the product of a sign for each
component.

## Main results

* `RefinedNotions.exists_linking_eq_sign_mul`: the linking numbers with two orientations.
-/

open Diagram

namespace RefinedNotions

/-- Two orientations of a diagram agree along a whole component or are opposite along it. -/
theorem exists_out_eq_bne {P : PD} (o u : P.Orientation) :
    ∃ ε : P.Component → Bool, ∀ d, o.out d = (u.out d != ε (P.componentOf d)) := by
  refine ⟨Sum.elim (Quotient.lift (fun d => o.out d != u.out d) fun d d' h => ?_) fun _ => false,
    fun d => ?_⟩
  · induction h with
    | rel d d' h =>
      rcases h with rfl | rfl
      · show (o.out d != u.out d) = (o.out (P.edge d) != u.out (P.edge d))
        rw [o.out_edge, u.out_edge]
        cases o.out d <;> cases u.out d <;> rfl
      · show (o.out d != u.out d) = (o.out (P.opp d) != u.out (P.opp d))
        rw [o.out_opp, u.out_opp]
        cases o.out d <;> cases u.out d <;> rfl
    | refl => rfl
    | symm _ _ _ h => exact h.symm
    | trans _ _ _ _ _ h h' => exact h.trans h'
  · show o.out d = (u.out d != (o.out d != u.out d))
    cases o.out d <;> cases u.out d <;> rfl

/-- **Linking numbers with two orientations**: they are the same up to a sign that is the product of
a sign for each of the two components. -/
theorem exists_linking_eq_sign_mul (P : PD) (o u : P.Orientation) :
    ∃ ε : P.Component → Bool, ∀ a b,
      P.linking o a b = (if ε a = ε b then 1 else -1) * P.linking u a b := by
  obtain ⟨ε, hε⟩ := exists_out_eq_bne o u
  refine ⟨ε, fun a b => ?_⟩
  unfold PD.linking
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  obtain ⟨rfl, rfl⟩ := (Finset.mem_filter.1 hc).2
  unfold PD.sign PD.overComponent PD.underComponent
  rw [hε, hε]
  cases P.oddOver c <;> cases u.out (c, 0) <;> cases u.out (c, 1) <;>
    cases h0 : ε (P.componentOf (c, 0)) <;> cases h1 : ε (P.componentOf (c, 1)) <;> simp [h0, h1]

end RefinedNotions
