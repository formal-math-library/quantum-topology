/-
Digging along the arcs of a tangle in a cobordism of squares.
-/
import Canon.FiniteTypeFoundations.BottomTopTangle.Presents

/-!
# Cobordisms dug from a tangle

A tangle in a cobordism of squares is dug out of it: the exterior of its arcs is a cobordism of
surfaces, each handle of which is the side of a tunnel.

## Main definitions

* `StatementNotions.IsDugFrom M B`: digging along the arcs of `B` gives the cobordism `M`.
-/

open FiniteTypeFoundations
open scoped unitInterval

noncomputable section

namespace StatementNotions

/-- The cobordism `M` with `F_s` at the bottom and `F_t` at the top is **dug from** the tangle `B`
of `t` top and `s` bottom arcs in a cobordism of squares: it is the exterior of the arcs, the
squares of `F_s` and `F_t` being the horizontal faces and each handle the side of the tunnel along
the arc of the same number, from one foot to the other, so that a circle round the handle is a
meridian of the arc. -/
def IsDugFrom {s t : ℕ} (M : Cobordism t s) (B : BottomTopTangle t s) : Prop :=
  ∃ j : C(M.carrier, B.carrier),
    Topology.IsEmbedding j ∧ Set.range j = B.exterior ∧
    (∀ p, j (M.side p) = B.side p) ∧
    (∀ (q : standardSurface s) (q' : standardSurface 0),
      (q' : Space) = q → j (M.bottom q) = B.bottom q') ∧
    (∀ (q : standardSurface t) (q' : standardSurface 0),
      (q' : Space) = q → j (M.top q) = B.top q') ∧
    (∀ (i : Fin s) (x : I) (θ : ℝ) (q : standardSurface s),
      (q : Space) = handleTubePoint i x θ →
        j (M.bottom q) =
          B.tube (.inr i) (TubeDomain.of x (Circle.exp θ) (by rw [Circle.norm_coe]; norm_num))) ∧
    ∀ (i : Fin t) (x : I) (θ : ℝ) (q : standardSurface t),
      (q : Space) = handleTubePoint i x θ →
        j (M.top q) =
          B.tube (.inl i)
            (TubeDomain.of (unitInterval.symm x) (Circle.exp θ) (by rw [Circle.norm_coe]; norm_num))

end StatementNotions

end
