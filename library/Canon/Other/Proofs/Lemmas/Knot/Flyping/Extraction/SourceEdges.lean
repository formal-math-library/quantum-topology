import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.LayoutCells
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.TargetTimes
import Canon.Other.Proofs.Lemmas.Manifold.PLDisc.ChainPoint

/-!
# The edges of the link on the polygons of the routes

Between two visits that follow one another a component of the routes of a layout runs along one
edge of the link, forwards if it sets off over the crossing and backwards otherwise. Counted from
an upper visit, the intervals between the visits run forwards and backwards in turn, and each edge
of the link is that of one interval.

## Main definitions

* `Canon.UnorientedDiagram.Layout.IsValid.linkEdge`: the edge along the route of a visit.

## Main results

* `Canon.UnorientedDiagram.Layout.IsValid.polygon_eq_link`,
  `Canon.UnorientedDiagram.Layout.IsValid.curve_eq_link`: the polygon along an edge.
* `Canon.UnorientedDiagram.Layout.IsValid.existsUnique_linkEdge`: each edge is run once.
* `Canon.UnorientedDiagram.Layout.IsValid.IsTargetTimes.exists_visit`: the intervals from an
  upper visit.
-/

noncomputable section

open Set
open Canon.Flyping Canon.PLDisc

namespace Canon.UnorientedDiagram.Layout.IsValid

variable {D : UnorientedDiagram} {P : D.Layout} (hP : P.IsValid)
  {E : LinkDiagram} (e : Fin E.numCrossings ≃ Fin D.numCrossings) (r : Fin E.numCrossings → Bool)
  (hedge : ∀ x, slotEquiv e r (E.edge x) = D.edge (slotEquiv (D := E.toUnorientedDiagram) e r x))

/-- The edge of the link along the route from a visit, named by the slot at its over end. -/
def linkEdge (w : Fin E.numCrossings × Bool) : Fin D.numCrossings × Bool :=
  let x := slotEquiv (D := E.toUnorientedDiagram) e r (E.visitOut w)
  let y := if startsOver e r w then x else D.edge x
  (y.1, decide (y.2 = 3))

omit hP in
/-- The over end of the edge along the route from a visit. -/
theorem overSlot_linkEdge (halt : D.IsAlternating) (w : Fin E.numCrossings × Bool) :
    Frame.overSlot (linkEdge e r w) =
      if startsOver e r w then slotEquiv (D := E.toUnorientedDiagram) e r (E.visitOut w)
      else D.edge (slotEquiv (D := E.toUnorientedDiagram) e r (E.visitOut w)) := by
  have key : ∀ y : Fin D.numCrossings × Fin 4, (y.2 : ℕ) % 2 = 1 →
      Frame.overSlot (y.1, decide (y.2 = 3)) = y := by
    rintro ⟨c, s⟩ hs
    fin_cases s <;> simp_all [Frame.overSlot]
  refine key _ ?_
  have h := halt (slotEquiv (D := E.toUnorientedDiagram) e r (E.visitOut w))
  by_cases hw : startsOver e r w
  · rw [if_pos hw]
    simpa [startsOver] using hw
  · rw [if_neg hw]
    simp [startsOver] at hw
    omega

include hP in
/-- An edge of the link is as long as the path from its visit. -/
theorem linkLength_linkEdge (h : D.IsAlternating) (hsph : (Frame.ofDiagram h).IsSpherical)
    (hred : (Frame.ofDiagram h).IsReduced) (w : Fin E.numCrossings × Bool) :
    (hP.layoutCells h hsph hred).linkLength (linkEdge e r w) =
      (hP.routeDrawing e r hedge).length w := by
  show P.routeLength _ = P.routeLength _
  rw [overSlot_linkEdge e r h]
  split_ifs
  exacts [rfl, hP.routeLength_edge _]

omit hP in
include hedge in
/-- Each edge of the link is that along the route from one visit. -/
theorem linkEdge_bijective (halt : D.IsAlternating) :
    Function.Bijective (linkEdge e r) := by
  refine (Fintype.bijective_iff_injective_and_card _).2
    ⟨fun w w' hww => ?_, by simpa using Fintype.card_congr e⟩
  have hkey := congrArg Frame.overSlot hww
  rw [overSlot_linkEdge e r halt, overSlot_linkEdge e r halt] at hkey
  have hne : ∀ v v', slotEquiv (D := E.toUnorientedDiagram) e r (E.visitOut v) ≠
      D.edge (slotEquiv (D := E.toUnorientedDiagram) e r (E.visitOut v')) := fun v v' h => by
    rw [← hedge] at h
    have := congrArg E.isOutgoing ((slotEquiv (D := E.toUnorientedDiagram) e r).injective h)
    simp [E.isOutgoing_visitOut, E.isOutgoing_edge] at this
  have heq : slotEquiv (D := E.toUnorientedDiagram) e r (E.visitOut w) =
      slotEquiv (D := E.toUnorientedDiagram) e r (E.visitOut w') := by
    split_ifs at hkey
    exacts [hkey, absurd hkey (hne _ _), absurd hkey.symm (hne _ _),
      by simpa using congrArg D.edge hkey]
  simpa using congrArg E.slotVisit ((slotEquiv (D := E.toUnorientedDiagram) e r).injective heq)

variable (h : D.IsAlternating) (hsph : (Frame.ofDiagram h).IsSpherical)
  (hred : (Frame.ofDiagram h).IsReduced)

include hP in
/-- **The polygon along an edge of the link**: from a visit to the next it takes the places of
the edge, forwards from an upper visit and backwards from a lower one. -/
theorem polygon_eq_link {i : Fin (hP.routeDrawing e r hedge).numPolygons} {m : ℕ}
    {w : Fin E.numCrossings × Bool}
    (hm : (hP.routeDrawing e r hedge).place i m = (hP.routeDrawing e r hedge).atVisit w) {a : ℕ}
    (ha : a ≤ (hP.layoutCells h hsph hred).linkLength (linkEdge e r w)) :
    (hP.routeDrawing e r hedge).polygon i (m + a) =
      (hP.layoutCells h hsph hred).link (linkEdge e r w) (if startsOver e r w then a
        else (hP.layoutCells h hsph hred).linkLength (linkEdge e r w) - a) := by
  rw [hP.linkLength_linkEdge e r hedge h hsph hred] at ha ⊢
  rw [(hP.routeDrawing e r hedge).polygon_visit_add hm ha]
  show P.spotPoint (P.routeSpot _ a) = P.spotPoint (P.routeSpot _ _)
  rw [overSlot_linkEdge e r h]
  split_ifs
  · rfl
  · exact congrArg P.spotPoint (hP.routeSpot_edge ha).symm

include hP in
/-- **The curve along an edge of the link**: between two visits that follow one another the
component runs at unit speed over the edge. -/
theorem curve_eq_link {i : Fin (hP.routeDrawing e r hedge).numPolygons} {m : ℕ}
    {w : Fin E.numCrossings × Bool}
    (hm : (hP.routeDrawing e r hedge).place i m = (hP.routeDrawing e r hedge).atVisit w) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) ((hP.layoutCells h hsph hred).linkLength (linkEdge e r w))) :
    Polygon.curve ((hP.routeDrawing e r hedge).size i) ((hP.routeDrawing e r hedge).polygon i)
        (Polygon.uniformTime ((hP.routeDrawing e r hedge).size i)) (max · 0)
        (((m : ℝ) + s) / (hP.routeDrawing e r hedge).size i) =
      chainPoint ((hP.layoutCells h hsph hred).link (linkEdge e r w))
        ((hP.layoutCells h hsph hred).linkLength (linkEdge e r w))
        (if startsOver e r w then s
          else (hP.layoutCells h hsph hred).linkLength (linkEdge e r w) - s) := by
  obtain ⟨a, ha, ha₀, ha₁⟩ := exists_piece ((hP.layoutCells h hsph hred).linkLength_pos _) hs
  have hlen := hP.linkLength_linkEdge e r hedge h hsph hred w
  rw [show (m : ℝ) + s = ((m + a : ℕ) : ℝ) + (s - a) by push_cast; ring,
    (hP.routeDrawing e r hedge).curve_visit_add hm (show a < _ from hlen ▸ ha)
      ⟨by linarith, by linarith⟩, ← (hP.routeDrawing e r hedge).polygon_visit_add hm (hlen ▸ ha.le),
    ← (hP.routeDrawing e r hedge).polygon_visit_add hm (show a + 1 ≤ _ from hlen ▸ ha),
    hP.polygon_eq_link e r hedge h hsph hred hm ha.le,
    hP.polygon_eq_link e r hedge h hsph hred hm ha]
  generalize hL : (hP.layoutCells h hsph hred).linkLength (linkEdge e r w) = L at *
  by_cases hw : startsOver e r w
  · simp only [if_pos hw]
    rw [chainPoint_eq_lineMap ha ha₀ ha₁]
  · simp only [if_neg hw]
    obtain ⟨j, hj⟩ : ∃ j, L = a + 1 + j := ⟨L - (a + 1), by omega⟩
    have hj' : (L : ℝ) = a + 1 + j := by exact_mod_cast hj
    rw [chainPoint_eq_lineMap (i := j) (show j < L by omega) (by linarith) (by linarith),
      show L - a = j + 1 by omega, show L - (a + 1) = j by omega, hj',
      AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module]
    module

include hP h in
/-- **Each edge of the link is run once**: when on every component the visits at the offsets `vt`
from `start` follow one another up to its size, each edge is that of just one interval. -/
theorem existsUnique_linkEdge {start : Fin (hP.routeDrawing e r hedge).numPolygons → ℕ}
    {vt : Fin (hP.routeDrawing e r hedge).numPolygons → ℕ → ℕ}
    {W : Fin (hP.routeDrawing e r hedge).numPolygons → ℕ → Fin E.numCrossings × Bool}
    (h0 : ∀ i, vt i 0 = 0)
    (hlast : ∀ i, vt i ((hP.routeDrawing e r hedge).visitCount i) =
      (hP.routeDrawing e r hedge).size i)
    (hvisit : ∀ i, ∀ l < (hP.routeDrawing e r hedge).visitCount i,
      (hP.routeDrawing e r hedge).place i (start i + vt i l) =
        (hP.routeDrawing e r hedge).atVisit (W i l) ∧
      vt i (l + 1) = vt i l + (hP.routeDrawing e r hedge).length (W i l))
    (k : Fin D.numCrossings × Bool) :
    ∃! p : Σ i, Fin ((hP.routeDrawing e r hedge).visitCount i), linkEdge e r (W p.1 p.2) = k := by
  obtain ⟨v, rfl⟩ := (linkEdge_bijective e r hedge h).2 k
  obtain ⟨p, hp, hu⟩ := (hP.routeDrawing e r hedge).existsUnique_visit h0 hlast hvisit v
  exact ⟨p, congrArg _ hp, fun q hq => hu q ((linkEdge_bijective e r hedge h).1 hq)⟩

variable {hP e r hedge} in
/-- **The intervals from an upper visit.** The visits of target times follow one another, upper
ones at even and lower ones at odd numbers, so their intervals run forwards and backwards over
edges of the link in turn. -/
theorem IsTargetTimes.exists_visit {i : Fin (hP.routeDrawing e r hedge).numPolygons} {start : ℕ}
    {S : GermSchedule} {vt : ℕ → ℕ} (hT : hP.IsTargetTimes e r hedge i start S vt) {l : ℕ}
    (hl : l < (hP.routeDrawing e r hedge).visitCount i) :
    ∃ w, (hP.routeDrawing e r hedge).place i (start + vt l) =
        (hP.routeDrawing e r hedge).atVisit w ∧
      vt (l + 1) = vt l + (hP.routeDrawing e r hedge).length w ∧
      startsOver e r w = decide (Even l) := by
  have hc := hT.visitCount
  obtain ⟨w, hw, hover⟩ := hT.visit l (by omega)
  refine ⟨w, hw, ?_, hover⟩
  obtain ⟨w', hw', -⟩ := hT.visit (l + 1) (by omega)
  have hmono : StrictMono vt := strictMono_nat_of_lt_succ fun n => by
    have := hT.vt_lt n
    omega
  have hsz : vt (l + 1) ≤ (hP.routeDrawing e r hedge).size i :=
    (hmono.monotone (show l + 1 ≤ 2 * S.halfEdges + 2 by omega)).trans_eq hT.vt_last
  have hlt : vt l < vt (l + 1) := hmono (Nat.lt_succ_self l)
  rcases lt_trichotomy (vt (l + 1)) (vt l + (hP.routeDrawing e r hedge).length w) with g | g | g
  · -- no visit inside a path
    have := (hP.routeDrawing e r hedge).place_visit_add hw (a := vt (l + 1) - vt l) (by omega)
    rw [show start + vt l + (vt (l + 1) - vt l) = start + vt (l + 1) by omega, hw'] at this
    simp only [LinkDiagram.PathDrawing.atVisit, Sigma.mk.inj_iff] at this
    obtain ⟨rfl, h2⟩ := this
    have := congrArg Fin.val (eq_of_heq h2)
    simp only at this
    omega
  · exact g
  · -- none is left out
    have := (hP.routeDrawing e r hedge).place_visit_length hw
    rw [add_assoc] at this
    obtain ⟨l', hl', e'⟩ := hT.visit_only (vt l + (hP.routeDrawing e r hedge).length w) (by omega)
      (by rw [this]; rfl)
    rcases Nat.lt_or_ge l l' with g' | g'
    · have := hmono.monotone (show l + 1 ≤ l' by omega)
      omega
    · have := hmono.monotone g'
      have := (hP.routeDrawing e r hedge).two_le_length w
      omega

end Canon.UnorientedDiagram.Layout.IsValid
