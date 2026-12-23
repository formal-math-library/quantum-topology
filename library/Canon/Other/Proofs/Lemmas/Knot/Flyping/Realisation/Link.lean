import Canon.Other.Proofs.Lemmas.Knot.DiagramIso
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Realisation.RouteSteps
import Canon.Other.Proofs.Lemmas.Knot.PolygonDiagram.Projection
import Canon.Other.Proofs.Lemmas.Knot.UnorientedRepresents

/-!
# The link of a layout

In an orientation of the code of a layout each visit of a crossing sets off along the route of
the edge by which it leaves. Lifted to the vertices of the surfaces, these routes are a path
drawing of the oriented code. So their polygons, one for each component, are embedded, disjoint
and cover all the routes.

## Main definitions

* `Canon.UnorientedDiagram.Layout.IsValid.routeDrawing`: the drawing.

## Main results

* `Canon.UnorientedDiagram.Layout.IsValid.iUnion_pointSet_routeDrawing`: the routes are covered.
-/

noncomputable section

open Set

namespace Canon.UnorientedDiagram.Layout

variable {D : UnorientedDiagram} {P : D.Layout}

/-- A lattice point as a point of the plane. -/
private def latticePlane (v : ℤ × ℤ) : EuclideanSpace ℝ (Fin 2) := !₂[(v.1 : ℝ), (v.2 : ℝ)]

/-- Two unit steps of the lattice meet only when they are one side. -/
private theorem lattice_step_meet {v w : ℤ × ℤ} {a b : Fin 4} {s t : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1)
    (h : latticePlane v + s • (latticePlane (v + axisVector a) - latticePlane v) =
      latticePlane w + t • (latticePlane (w + axisVector b) - latticePlane w)) :
    (w = v ∧ b = a ∧ t = s) ∨ (w = v + axisVector a ∧ b = a + 2) := by
  obtain ⟨hs0, hs1⟩ := hs
  obtain ⟨ht0, ht1⟩ := ht
  have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) h
  have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) h
  simp [latticePlane] at h1 h2
  obtain ⟨n, hn⟩ : ∃ n, w.1 = v.1 + n := ⟨w.1 - v.1, by ring⟩
  obtain ⟨m, hm⟩ : ∃ m, w.2 = v.2 + m := ⟨w.2 - v.2, by ring⟩
  rw [hn] at h1
  rw [hm] at h2
  push_cast at h1 h2
  have hb : ∀ k : Fin 4, |((axisVector k).1 : ℝ)| ≤ 1 ∧ |((axisVector k).2 : ℝ)| ≤ 1 := by
    intro k; fin_cases k <;> simp [axisVector]
  obtain ⟨a1, a2⟩ := hb a
  obtain ⟨b1, b2⟩ := hb b
  have bound : ∀ (k : ℤ) (α β : ℝ), |α| ≤ 1 → |β| ≤ 1 → (k : ℝ) = s * α - t * β →
      -1 ≤ k ∧ k ≤ 1 := fun k α β hα hβ e => by
    obtain ⟨α1, α2⟩ := abs_le.1 hα
    obtain ⟨β1, β2⟩ := abs_le.1 hβ
    have l1 : ((-2 : ℤ) : ℝ) < k := by push_cast; nlinarith
    have l2 : (k : ℝ) < ((2 : ℤ) : ℝ) := by push_cast; nlinarith
    have l3 : (-2 : ℤ) < k := by exact_mod_cast l1
    have l4 : k < (2 : ℤ) := by exact_mod_cast l2
    omega
  obtain ⟨n1, n2⟩ := bound n _ _ a1 b1 (by linarith)
  obtain ⟨m1, m2⟩ := bound m _ _ a2 b2 (by linarith)
  obtain ⟨v1, v2⟩ := v
  obtain ⟨w1, w2⟩ := w
  simp only at hn hm
  subst hn hm
  fin_cases a <;> fin_cases b <;> simp [axisVector] at h1 h2 ⊢ <;>
    interval_cases n <;> interval_cases m <;> push_cast at h1 h2 <;>
    first | omega | (exfalso; linarith) | (simp; linarith)

namespace IsValid

variable (hP : P.IsValid)
include hP

/-- Seen from above a vertex of a route is its lattice point. -/
private theorem shadow_routeSpot {x : Fin D.numCrossings × Fin 4} {i : ℕ}
    (hi : i ≤ P.routeLength x) :
    LinkDiagram.planar (P.spotPoint (P.routeSpot x i)) = latticePlane (P.routePoint x i) := by
  have hend : ∀ y, LinkDiagram.planar (P.spotPoint (endSpot y)) =
      latticePlane (P.crossingPoint y.1) := fun y => by
    refine PiLp.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;>
      simp only [(LinkDiagram.planar_apply _).1, (LinkDiagram.planar_apply _).2] <;>
      simp only [endSpot] <;> split_ifs <;>
      simp [spotPoint, spacePoint, toPlane, latticePlane]
  rw [routeSpot]
  split_ifs with h0 h1
  · rw [hend, h0, IsValid.routePoint_zero]
  · refine PiLp.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;>
      simp only [(LinkDiagram.planar_apply _).1, (LinkDiagram.planar_apply _).2] <;>
      simp [spotPoint, spacePoint, toPlane, latticePlane]
  · rw [hend, show i = P.routeLength x by omega, hP.routePoint_length]

/-- A step of a route seen from above. -/
private theorem shadow_step {x : Fin D.numCrossings × Fin 4} {i : ℕ} (hi : i < P.routeLength x) :
    LinkDiagram.planar (P.spotPoint (P.routeSpot x i)) = latticePlane (P.routePoint x i) ∧
      LinkDiagram.planar (P.spotPoint (P.routeSpot x (i + 1))) =
        latticePlane (P.routePoint x i + axisVector (P.routeStep x i)) := by
  rw [hP.shadow_routeSpot hi.le, hP.shadow_routeSpot (Nat.succ_le_of_lt hi),
    IsValid.routePoint_succ hi]
  exact ⟨rfl, rfl⟩

omit hP in
/-- The difference of two lattice points a step apart. -/
private theorem latticePlane_sub (v : ℤ × ℤ) (d : Fin 4) :
    latticePlane (v + axisVector d) - latticePlane v =
      !₂[((axisVector d).1 : ℝ), ((axisVector d).2 : ℝ)] := by
  refine PiLp.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;> simp [latticePlane]

variable {E : LinkDiagram} (e : Fin E.numCrossings ≃ Fin D.numCrossings)
  (r : Fin E.numCrossings → Bool)
  (hedge : ∀ x, slotEquiv e r (E.edge x) = D.edge (slotEquiv (D := E.toUnorientedDiagram) e r x))
include hedge

omit hP in
/-- The edge by which a visit leaves ends where the next visit enters. -/
private theorem edge_visitOut (w : Fin E.numCrossings × Bool) :
    D.edge (slotEquiv (D := E.toUnorientedDiagram) e r (E.visitOut w)) =
      slotEquiv (D := E.toUnorientedDiagram) e r (E.visitIn (E.visitPerm w)) := by
  rw [← hedge, E.visitIn_visitPerm]

omit hP in
/-- No two visits leave by one edge. -/
private theorem visitOut_ne_edge (w w' : Fin E.numCrossings × Bool) :
    slotEquiv (D := E.toUnorientedDiagram) e r (E.visitOut w') ≠
      D.edge (slotEquiv (D := E.toUnorientedDiagram) e r (E.visitOut w)) := fun h => by
  rw [← hedge] at h
  have := congrArg E.isOutgoing ((slotEquiv (D := E.toUnorientedDiagram) e r).injective h)
  rw [E.isOutgoing_visitOut, E.isOutgoing_edge, E.isOutgoing_visitOut] at this
  exact Bool.noConfusion this

omit hP hedge in
/-- The slot by which a visit leaves tells the visit. -/
private theorem visitOut_injective {w w' : Fin E.numCrossings × Bool}
    (h : slotEquiv (D := E.toUnorientedDiagram) e r (E.visitOut w) =
      slotEquiv (D := E.toUnorientedDiagram) e r (E.visitOut w')) : w = w' := by
  simpa using congrArg E.slotVisit ((slotEquiv (D := E.toUnorientedDiagram) e r).injective h)

/-- **The routes draw the code.** -/
def routeDrawing : E.PathDrawing where
  length w := P.routeLength (slotEquiv (D := E.toUnorientedDiagram) e r (E.visitOut w))
  vertex w i := P.spotPoint
    (P.routeSpot (slotEquiv (D := E.toUnorientedDiagram) e r (E.visitOut w)) i)
  two_le_length w := (hP.two_lt_routeLength _).le
  vertex_length w := by
    congr 1
    have h := hP.two_lt_routeLength (slotEquiv (D := E.toUnorientedDiagram) e r (E.visitOut w))
    rw [routeSpot, if_neg (by omega), if_neg (lt_irrefl _), edge_visitOut e r hedge w, routeSpot,
      if_pos rfl, E.visitOut_eq_opposite (E.visitPerm w)]
    obtain ⟨c, s⟩ := E.visitIn (E.visitPerm w)
    simp only [endSpot, slotEquiv, UnorientedDiagram.opposite, Equiv.coe_fn_mk]
    by_cases hr : r c = true <;> simp only [hr] <;> fin_cases s <;> simp
  shadow_vertex w w' a b ha hb h := by
    rw [(hP.shadow_step ha).1, (hP.shadow_step hb).1] at h
    have hv : P.routePoint (slotEquiv (D := E.toUnorientedDiagram) e r (E.visitOut w)) a =
        P.routePoint (slotEquiv (D := E.toUnorientedDiagram) e r (E.visitOut w')) b := by
      have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) h
      have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) h
      simp [latticePlane] at h1 h2
      exact Prod.ext h1 h2
    rcases hP.eq_or_eq_edge_of_routePoint ha hb hv with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | h1
    · exact .inl ⟨visitOut_injective e r h1, h2⟩
    · exact .inr ⟨h1, h2, e.injective h3⟩
    · exact absurd h1 (visitOut_ne_edge e r hedge w w')
  shadow_meets c := by
    rw [hP.shadow_routeSpot (Nat.zero_le _), hP.shadow_routeSpot (Nat.zero_le _),
      IsValid.routePoint_zero, IsValid.routePoint_zero]
    rfl
  shadow_step w w' a b ha hb s hs t ht h := by
    rw [(hP.shadow_step ha).1, (hP.shadow_step ha).2, (hP.shadow_step hb).1,
      (hP.shadow_step hb).2] at h
    set x := slotEquiv (D := E.toUnorientedDiagram) e r (E.visitOut w) with hx
    set y := slotEquiv (D := E.toUnorientedDiagram) e r (E.visitOut w') with hy
    rcases lattice_step_meet hs ht h with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · obtain ⟨e1, e2⟩ := hP.eq_of_routeStep hb ha h1 h2
      exact ⟨visitOut_injective e r e1.symm, e2.symm, h3.symm⟩
    · have hk : P.routeLength x - 1 - a < P.routeLength (D.edge x) := by
        rw [hP.routeLength_edge]; omega
      have := (hP.eq_of_routeStep hb hk (x := y) (y := D.edge x) ?_ ?_).1
      · exact absurd this (visitOut_ne_edge e r hedge w w')
      · rw [hP.routePoint_edge x (by omega),
          show P.routeLength x - (P.routeLength x - 1 - a) = a + 1 by omega,
          IsValid.routePoint_succ ha, h1]
      · rw [hP.routeStep_edge x (by omega),
          show P.routeLength x - 1 - (P.routeLength x - 1 - a) = a by omega, h2]
  straight w := by
    set x := slotEquiv (D := E.toUnorientedDiagram) e r (E.visitOut w) with hx
    set y := slotEquiv (D := E.toUnorientedDiagram) e r (E.visitOut (E.visitPerm w)) with hy
    have hl := hP.two_lt_routeLength x
    have hl' := hP.two_lt_routeLength y
    obtain ⟨e1, e2⟩ := hP.shadow_step (x := x) (i := P.routeLength x - 1) (by omega)
    rw [show P.routeLength x - 1 + 1 = P.routeLength x by omega] at e2
    obtain ⟨f1, f2⟩ := hP.shadow_step (x := y) (i := 0) (by omega)
    rw [e1, e2, f1, f2, latticePlane_sub, latticePlane_sub, hP.routeStep_last, hP.routeStep_zero]
    have harm : P.armDirection y = P.armDirection (D.edge x) + 2 := by
      rw [hy, hx, edge_visitOut e r hedge w, E.visitOut_eq_opposite (E.visitPerm w)]
      obtain ⟨c, s⟩ := E.visitIn (E.visitPerm w)
      simp only [armDirection, slotEquiv, UnorientedDiagram.opposite, Equiv.coe_fn_mk]
      omega
    rw [harm]
  higher c := by
    have key : ∀ b, P.spotPoint (P.routeSpot (slotEquiv (D := E.toUnorientedDiagram) e r
        (E.visitOut (c, xor b (E.isPositive c)))) 0) 2 = if b then 1 else -1 := fun b => by
      rw [routeSpot, if_pos rfl]
      cases b <;> cases hd : E.isPositive c <;> cases hr : r c <;>
        simp [LinkDiagram.visitOut, LinkDiagram.outSlot, slotEquiv, endSpot, spotPoint,
          spacePoint, hd, hr]
    rw [key, key]
    norm_num
  turn c := by
    intro u
    have key : ∀ b, u b = !₂[((axisVector (P.armDirection (slotEquiv (D := E.toUnorientedDiagram)
        e r (E.visitOut (c, xor b (E.isPositive c)))))).1 : ℝ),
        ((axisVector (P.armDirection (slotEquiv (D := E.toUnorientedDiagram)
        e r (E.visitOut (c, xor b (E.isPositive c)))))).2 : ℝ)] := fun b => by
      have hl := hP.two_lt_routeLength
        (slotEquiv (D := E.toUnorientedDiagram) e r (E.visitOut (c, xor b (E.isPositive c))))
      obtain ⟨f1, f2⟩ := hP.shadow_step (i := 0)
        (x := slotEquiv (D := E.toUnorientedDiagram) e r (E.visitOut (c, xor b (E.isPositive c))))
        (by omega)
      show LinkDiagram.planar _ - LinkDiagram.planar _ = _
      rw [f1, f2, latticePlane_sub, hP.routeStep_zero]
    rw [key, key]
    simp only [LinkDiagram.visitOut, LinkDiagram.outSlot, slotEquiv, armDirection,
      Equiv.coe_fn_mk, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    cases hd : E.isPositive c <;> cases hr : r c <;>
      generalize P.first (e c) = f <;> fin_cases f <;>
      simp [axisVector, Link.planeCross, show (-1 + 2 : Fin 4) = 1 from rfl,
        show (-3 + 2 : Fin 4) = 3 from rfl]

/-- A step of the drawing seen from above is a unit step of its route. -/
theorem step_routeDrawing (x : (hP.routeDrawing e r hedge).Place) :
    (hP.routeDrawing e r hedge).step x =
      !₂[((axisVector (P.routeStep (slotEquiv (D := E.toUnorientedDiagram) e r (E.visitOut x.1))
          x.2)).1 : ℝ),
        ((axisVector (P.routeStep (slotEquiv (D := E.toUnorientedDiagram) e r (E.visitOut x.1))
          x.2)).2 : ℝ)] := by
  rw [LinkDiagram.PathDrawing.step, LinkDiagram.PathDrawing.point_next]
  obtain ⟨e1, e2⟩ := hP.shadow_step
    (x := slotEquiv (D := E.toUnorientedDiagram) e r (E.visitOut x.1)) (i := x.2) x.2.2
  show LinkDiagram.planar (P.spotPoint _) - LinkDiagram.planar (P.spotPoint _) = _
  rw [e1, e2, latticePlane_sub]

/-- **The polygons cover the routes of all slots.** -/
theorem iUnion_pointSet_routeDrawing :
    ⋃ i, Polygon.pointSet ((hP.routeDrawing e r hedge).size i)
        ((hP.routeDrawing e r hedge).polygon i) =
      ⋃ x, ⋃ a ∈ Iio (P.routeLength x),
        segment ℝ (P.spotPoint (P.routeSpot x a)) (P.spotPoint (P.routeSpot x (a + 1))) := by
  rw [(hP.routeDrawing e r hedge).iUnion_pointSet]
  ext v
  simp only [routeDrawing, mem_iUnion]
  refine ⟨fun ⟨w, a, ha, hv⟩ => ⟨_, a, ha, hv⟩, ?_⟩
  rintro ⟨x, a, ha, hv⟩
  obtain ⟨z, rfl⟩ := (slotEquiv (D := E.toUnorientedDiagram) e r).surjective x
  rcases Bool.eq_false_or_eq_true (E.isOutgoing z) with hz | hz
  · exact ⟨E.slotVisit z, a, by rwa [E.visitOut_slotVisit hz], by rwa [E.visitOut_slotVisit hz]⟩
  · set x := slotEquiv (D := E.toUnorientedDiagram) e r z with hx
    have hout : slotEquiv (D := E.toUnorientedDiagram) e r
        (E.visitOut (E.slotVisit (E.edge z))) = D.edge x := by
      rw [E.visitOut_slotVisit (by rw [E.isOutgoing_edge, hz]; rfl), hedge]
    have ha' : a < P.routeLength x := ha
    have spot : ∀ i ≤ P.routeLength x,
        P.routeSpot x i = P.routeSpot (D.edge x) (P.routeLength x - i) :=
      fun i hi => (hP.routeSpot_edge hi).symm
    refine ⟨E.slotVisit (E.edge z), P.routeLength x - 1 - a, ?_, ?_⟩
    · rw [mem_Iio, hout, hP.routeLength_edge]; omega
    · rw [hout, segment_symm, show P.routeLength x - 1 - a + 1 = P.routeLength x - a by omega,
        ← spot a ha'.le,
        show P.routeLength x - 1 - a = P.routeLength x - (a + 1) by omega, ← spot _ ha']
      exact hv

end IsValid

end Canon.UnorientedDiagram.Layout
