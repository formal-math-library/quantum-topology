import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockData
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.Plane

/-!
# The shadow of a block

The shadows of the ten arcs of a block meet exactly in the ten crossings of `arcCrossing`, with
the arc on top, the sense and the order along an arc that the diagram of the block has.

## Main definitions

* `Canon.CraneYetter.arcVisits`: the crossings along each arc;
* `Canon.CraneYetter.HasBlockShadow`: the condition on the arcs.
-/

open Set

noncomputable section

namespace Canon.CraneYetter

/-- The crossings on an arc in their order along it in a positive block. -/
def arcVisits : Fin 10 → List (Fin 10) :=
  ![[], [0, 1, 2], [9], [8, 0], [6, 7, 8, 9], [6], [5], [4, 7], [2, 3, 4, 5], [1, 3]]

/-- The shadows of the arcs cross as `arcCrossing` lists and nowhere else. -/
structure HasBlockShadow (b : Bool) (B : BlockArcs) : Prop where
  crossing : ∀ c, ∃ s t : ℝ, s ∈ Ioo (0 : ℝ) 1 ∧ t ∈ Ioo (0 : ℝ) 1 ∧
    groundPoint (B.arc (arcCrossing c).1 s) = groundPoint (B.arc (arcCrossing c).2 t) ∧
    B.arc (arcCrossing c).2 t 2 < B.arc (arcCrossing c).1 s 2 ∧
    (0 < Link.planeCross (deriv (fun r => groundPoint (B.arc (arcCrossing c).1 r)) s)
      (deriv (fun r => groundPoint (B.arc (arcCrossing c).2 r)) t) ↔ crossingLeft b c = true) ∧
    Link.planeCross (deriv (fun r => groundPoint (B.arc (arcCrossing c).1 r)) s)
      (deriv (fun r => groundPoint (B.arc (arcCrossing c).2 r)) t) ≠ 0
  only : ∀ j j' s t, groundPoint (B.arc j s) = groundPoint (B.arc j' t) → (j = j' ∧ s = t) ∨
    ∃ c, (arcCrossing c = (j, j') ∨ arcCrossing c = (j', j)) ∧ s ∈ Ioo (0 : ℝ) 1
  /-- The crossings along each arc are met in the order of `arcVisits` in a positive block and
  in the other in a negative one. -/
  ordered : ∀ j c c' : Fin 10, [c, c'].Sublist (arcVisits j) → ∀ i i' s s' t t',
    (arcCrossing c = (j, i) ∨ arcCrossing c = (i, j)) →
    (arcCrossing c' = (j, i') ∨ arcCrossing c' = (i', j)) →
    groundPoint (B.arc j s) = groundPoint (B.arc i t) →
    groundPoint (B.arc j s') = groundPoint (B.arc i' t') →
    if b then s < s' else s' < s
  unique : ∀ j j' s t s' t', j ≠ j' → groundPoint (B.arc j s) = groundPoint (B.arc j' t) →
    groundPoint (B.arc j s') = groundPoint (B.arc j' t') → s = s' ∧ t = t'

end Canon.CraneYetter

end
