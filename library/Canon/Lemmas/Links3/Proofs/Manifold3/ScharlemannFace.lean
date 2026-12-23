import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.SpherePair.Graphs.CycleFace
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.SpherePair.Graphs.NoMonogon
import Canon.Knot.LabelledGraph

/-!
# Scharlemann cycles of the intersection of two spheres

A Scharlemann cycle of the proof is a disc on a sphere in a manifold with a knot, whose rim runs
along the trace of a second sphere and whose corners lie between two neighbouring points of the dual
knot.  An official Scharlemann cycle in the labelled graph in which the two spheres meet is such a
disc.
-/

open Canon.SpherePair

namespace Published3.Links.ScharlemannFace

/-- The official labelled graph with the edges, the vertex signs and the label signs of a labelled
graph of the proof. -/
def toKnot {V : Type*} {m : ℕ} (Γ : Canon.LabelledGraph V m) : Knot.LabelledGraph V m where
  partner := Γ.edgePerm
  partner_partner := Γ.edge_edge
  vertexSign v := if Γ.sign v then 1 else -1
  labelSign i := if Γ.parity i then 1 else -1
  parity_rule d :=
    (by decide : ∀ a b c e : Bool, (a == b) ≠ (c == e) →
      ((if c then 1 else -1) * if e then 1 else -1 : ℤˣ) =
        -((if a then 1 else -1) * if b then 1 else -1)) _ _ _ _ (Γ.parity_rule d)

variable {S : Gluing} {L : S.GoodLevels} (D : L.Drawing)

/-- An official Scharlemann cycle in the labelled graph drawn on the sphere about the knot gives a
Scharlemann cycle of the proof. -/
theorem nonempty_scharlemannCycle {p : ℕ} {v : ZMod p → ZMod L.level.points.card}
    {i : ZMod (S.framing.natAbs * L.dualLevel.points.card)}
    (h : (toKnot D.knotMap).IsScharlemannCycle (D.knotDraw.cornerRegion D.knotMap) Set.univ v i) :
    Nonempty (S.ScharlemannCycle L.level L.dualLevel) := by
  obtain ⟨hp0, -, hv, -, hsign, hedge, hface⟩ := h
  have : NeZero p := ⟨hp0⟩
  have hp : 1 < p := by
    by_contra hp
    obtain rfl : p = 1 := by omega
    obtain ⟨c, hc, hcr⟩ := D.exists_ne_cornerRegion_eq_knot (v 0, i)
    obtain ⟨k, rfl⟩ := (hface c).1 hcr
    exact hc (congrArg (v · , i) (Subsingleton.elim k 0))
  refine D.nonempty_scharlemannCycle hp hv (fun k => ?_) hedge hface
  exact (by decide : ∀ a b : Bool, (if a then 1 else -1 : ℤˣ) = (if b then 1 else -1) → a = b) _ _
    (hsign k)

end Published3.Links.ScharlemannFace
