import Canon.Other.Proofs.Knot.Diagram.Projection

/-!
# Braided links

A link is braided when its vertical projection turns strictly anticlockwise about the origin,
that is, when it is a closed braid with the vertical axis as axis.
-/

namespace Canon.Link

/-- The shadow of every component has positive angular momentum about the origin everywhere. -/
def IsBraided (L : Link) : Prop :=
  ∀ i t, 0 < planeCross (L.shadow i t) (deriv (L.shadow i) t)

/-- The shadow of a braided link misses the axis. -/
theorem IsBraided.shadow_ne_zero {L : Link} (h : L.IsBraided) (i : Fin L.numComponents) (t : ℝ) :
    L.shadow i t ≠ 0 := fun h0 => by
  simpa [h0, planeCross] using h i t

end Canon.Link
