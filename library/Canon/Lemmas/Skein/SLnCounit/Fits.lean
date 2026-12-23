/-
Drawings that are roomy enough to be resolved.
-/
import Canon.Lemmas.Skein.SLnCounit.Smooth
import Canon.RibbonGraph.EmptyBoundary

/-!
# Room for resolving a drawing

A drawing with a choice fits a size `η`, a margin `δ` and radii of balls about its vertices when
the pieces of the size `η` at the vertices lie in their balls, the balls avoid one another and
everything else, and the continuations beyond the level `1/2` stay apart.  The points of the
resolved edges are then of three kinds: points of a continuation, points of a leg in its ball, and
points of the drawing.

## Main definitions

* `Skein.SLnCounit.Fits`: the conditions.

## Main results

* `Skein.SLnCounit.Fits.edge_cases`: the three kinds of points.
-/

open Set RibbonGraphB Metric
open scoped ContDiff Topology

noncomputable section

namespace Skein.SLnCounit

variable {n : ℕ} {N : Net n}

/-- The time of an edge at the time `u` measured into it from the end `b`, and conversely. -/
def intoTime (b : Bool) (u : ℝ) : ℝ :=
  endTime b - outward b * u

/-- Measuring from an end twice gives the time back. -/
@[simp]
theorem intoTime_intoTime (b : Bool) (u : ℝ) : intoTime b (intoTime b u) = u := by
  cases b <;> simp [intoTime, endTime, outward]

/-- The time from the tail is the time. -/
theorem intoTime_false (u : ℝ) : intoTime false u = u := by
  simp [intoTime, endTime, outward]

/-- The time from the head. -/
theorem intoTime_true (u : ℝ) : intoTime true u = 1 - u := by
  simp [intoTime, endTime, outward]

/-- At a vertex all legs have the point of the vertex. -/
theorem pos_eq_vertexPos [NeZero n] {D : Drawing N} (hD : D.reading.IsPlaced)
    {x : Fin N.edges × Bool} {v : Fin N.vertices} (hx : N.attach x = .inr v) :
    D.reading.pos x = vertexPos D v ∧ D.reading.frame x = vertexFrame D v :=
  hD.joined x _ v hx (N.legEquiv v 0).2

/-- **The drawing `D` with the choice `C` leaves room for being resolved** at the size `η`, with
the margin `δ` and balls of the radii `r` about the vertices. -/
structure Fits [NeZero n] (D : Drawing N) (C : Choice N) (η δ : ℝ) (r : Fin N.vertices → ℝ) :
    Prop where
  good : D.IsGood
  adapted : C.IsAdapted D
  scale : C.IsScale D η
  margin : 2 * η ≤ δ
  margin_le : δ ≤ 1 / 3
  straight : ∀ x : Fin N.edges × Bool, ∀ s, |s - endTime x.2| ≤ δ →
    D.edge x.1 s = D.reading.pos x + (s - endTime x.2) • D.reading.vel x ∧
      D.edgeFraming x.1 s = D.reading.frame x
  ball_subset : ∀ v, ∀ p ∈ closedBall (vertexPos D v) (r v), p ∈ openCube ∧ p.2.2 < 1 / 2
  ball_disjoint : ∀ v w, v ≠ w →
    Disjoint (closedBall (vertexPos D v) (r v)) (closedBall (vertexPos D w) (r w))
  ball_loop : ∀ v i, ∀ s ∈ Icc (0 : ℝ) 1, D.loop i s ∉ closedBall (vertexPos D v) (r v)
  ball_edge : ∀ v j, ∀ s ∈ Icc (0 : ℝ) 1, D.edge j s ∈ closedBall (vertexPos D v) (r v) →
    ∃ e, N.attach (j, e) = .inr v ∧ |s - endTime e| ≤ δ
  piece_mem : ∀ x v, N.attach x = .inr v → ∀ u ∈ Icc 0 η,
    endPiece D C η x u ∈ closedBall (vertexPos D v) (r v)
  plaque_mem : ∀ v, ∀ q ∈ unitSquare,
    resolvedPlaque D C η v q ∈ closedBall (vertexPos D v) (r v)
  collar_fst : ∀ i, η * |(D.away (N.freeEnd i)).1| <
    min (D.reading.pos (N.freeEnd i)).1 (1 - (D.reading.pos (N.freeEnd i)).1)
  collar_snd : ∀ i, η * |(D.away (N.freeEnd i)).2.1| <
    min (D.reading.pos (N.freeEnd i)).2.1 (1 - (D.reading.pos (N.freeEnd i)).2.1)
  collar_gap : ∀ i k, i ≠ k →
    η * (|(D.away (N.freeEnd i)).1| + |(D.away (N.freeEnd k)).1|) <
      |(D.reading.pos (N.freeEnd i)).1 - (D.reading.pos (N.freeEnd k)).1|

variable [NeZero n] {D : Drawing N} {C : Choice N} {η δ : ℝ} {r : Fin N.vertices → ℝ}

namespace Fits

variable (h : Fits D C η δ r)
include h

/-- The size is positive. -/
theorem pos : 0 < η :=
  h.scale.1

/-- Up to the margin the piece at an end is on the edge, once past the size. -/
theorem endPiece_eq_edge {x : Fin N.edges × Bool} {u : ℝ} (hu : η ≤ u) (hu' : u ≤ δ) :
    endPiece D C η x u = D.edge x.1 (intoTime x.2 u) := by
  have habs : |intoTime x.2 u - endTime x.2| ≤ δ := by
    cases x.2 <;> simp [intoTime, endTime, outward, abs_of_nonneg (h.pos.le.trans hu), hu']
  rw [endPiece_eq_line h.good.toIsShaped h.adapted h.scale x hu, (h.straight x _ habs).1,
    Drawing.away, smul_smul]
  congr 2
  simp only [intoTime]
  ring

/-- Up to the margin the framing at an end is that of the edge. -/
theorem endPieceFraming_eq_edge {x : Fin N.edges × Bool} {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ δ) :
    endPieceFraming D x u = D.edgeFraming x.1 (intoTime x.2 u) := by
  have habs : |intoTime x.2 u - endTime x.2| ≤ δ := by
    cases x.2 <;> simp [intoTime, endTime, outward, abs_of_nonneg hu, hu']
  rw [endPieceFraming_eq h.good.toIsShaped x hu, (h.straight x _ habs).2]

/-- Near an end a resolved edge is the piece there. -/
theorem resolvedEdge_intoTime (x : Fin N.edges × Bool) {u : ℝ} (hu : u < 2 * η) :
    resolvedEdge D C η x.1 (intoTime x.2 u) = endPiece D C η x u ∧
      resolvedFraming D η x.1 (intoTime x.2 u) = endPieceFraming D x u := by
  obtain ⟨j, b⟩ := x
  have := h.margin
  have := h.margin_le
  have := h.pos
  cases b
  · simp [resolvedEdge, resolvedFraming, intoTime_false, hu]
  · have h1 : ¬ (1 - u < 2 * η) := by linarith
    have h2 : 1 - 2 * η < 1 - u := by linarith
    simp [resolvedEdge, resolvedFraming, intoTime_true, h1, h2]

/-- Away from the ends a resolved edge is the edge. -/
theorem resolvedEdge_of_mem (j : Fin N.edges) {s : ℝ} (hs : s ∈ Icc η (1 - η)) :
    resolvedEdge D C η j s = D.edge j s ∧ resolvedFraming D η j s = D.edgeFraming j s := by
  have := h.margin
  by_cases h1 : s < 2 * η
  · obtain ⟨e1, e2⟩ := h.resolvedEdge_intoTime (j, false) (u := s) h1
    rw [intoTime_false] at e1 e2
    rw [e1, e2, h.endPiece_eq_edge hs.1 (by linarith),
      h.endPieceFraming_eq_edge (h.pos.le.trans hs.1) (by linarith)]
    simp [intoTime_false]
  · by_cases h2 : 1 - 2 * η < s
    · obtain ⟨e1, e2⟩ := h.resolvedEdge_intoTime (j, true) (u := 1 - s) (by linarith)
      have hs2 := hs.2
      rw [intoTime_true, sub_sub_cancel] at e1 e2
      rw [e1, e2, h.endPiece_eq_edge (by linarith) (by linarith),
        h.endPieceFraming_eq_edge (by linarith [h.pos]) (by linarith)]
      simp [intoTime_true]
    · simp [resolvedEdge, resolvedFraming, h1, h2]

/-- A resolved edge is, about every time, an end piece or the edge. -/
theorem resolvedEdge_eventually (j : Fin N.edges) (s : ℝ) :
    (∃ b, intoTime b s < 2 * η ∧ ∀ᶠ t in 𝓝 s,
        resolvedEdge D C η j t = endPiece D C η (j, b) (intoTime b t) ∧
          resolvedFraming D η j t = endPieceFraming D (j, b) (intoTime b t)) ∨
      (s ∈ Icc (2 * η) (1 - 2 * η) ∧ ∀ᶠ t in 𝓝 s,
        resolvedEdge D C η j t = D.edge j t ∧ resolvedFraming D η j t = D.edgeFraming j t) := by
  by_cases h1 : ∃ b, intoTime b s < 2 * η
  · obtain ⟨b, hb⟩ := h1
    have hc : Continuous (intoTime b) := by unfold intoTime; fun_prop
    refine .inl ⟨b, hb, (hc.continuousAt.eventually (eventually_lt_nhds hb)).mono fun t ht => ?_⟩
    have e := h.resolvedEdge_intoTime (j, b) ht
    rwa [intoTime_intoTime] at e
  · have h1 : ∀ b, 2 * η ≤ intoTime b s := fun b => not_lt.1 fun hb => h1 ⟨b, hb⟩
    have ha := h1 false
    have hb := h1 true
    rw [intoTime_false] at ha
    rw [intoTime_true] at hb
    refine .inr ⟨⟨ha, by linarith⟩, ?_⟩
    filter_upwards [Ioo_mem_nhds (by linarith [h.pos] : η < s)
      (by linarith [h.pos] : s < 1 - η)] with t ht
    exact h.resolvedEdge_of_mem j (Ioo_subset_Icc_self ht)

omit [NeZero n] h in
/-- The part of an edge at an end starts beyond the end. -/
theorem startTime_nonpos (hD : D.IsShaped) (x : Fin N.edges × Bool) : startTime D x ≤ 0 := by
  unfold startTime
  cases hx : N.attach x with
  | inl i => exact (collarTime_neg (away_level_neg hD hx)).le
  | inr v => exact le_rfl

/-- The outgoing velocity at an end point descends. -/
theorem away_neg {x : Fin N.edges × Bool} {i : Fin N.ends} (hx : N.attach x = .inl i) :
    (D.away x).2.2 < 0 :=
  away_level_neg h.good.toIsShaped hx

/-- **The three kinds of points of a resolved edge**: a point of a continuation, a point of a leg
in its ball, or a point of the edge away from the vertices. -/
theorem edge_cases (j : Fin N.edges) {s : ℝ}
    (hs : s ∈ Icc (startTime D (j, false)) (1 - startTime D (j, true))) :
    (∃ b i, N.attach (j, b) = .inl i ∧ intoTime b s ∈ Icc (collarTime (D.away (j, b))) 0 ∧
      resolvedEdge D C η j s = endPiece D C η (j, b) (intoTime b s) ∧
      1 / 2 ≤ (resolvedEdge D C η j s).2.2) ∨
    (∃ b v, N.attach (j, b) = .inr v ∧ intoTime b s ∈ Icc 0 η ∧
      resolvedEdge D C η j s = endPiece D C η (j, b) (intoTime b s) ∧
      resolvedEdge D C η j s ∈ closedBall (vertexPos D v) (r v)) ∨
    (s ∈ Ioo 0 1 ∧ (∀ b v, N.attach (j, b) = .inr v → η ≤ intoTime b s) ∧
      resolvedEdge D C η j s = D.edge j s ∧ (resolvedEdge D C η j s).2.2 < 1 / 2) := by
  have hη := h.pos
  have hm := h.margin
  have hm' := h.margin_le
  by_cases hend : ∃ b, intoTime b s ≤ η ∧
      ((∀ v, N.attach (j, b) ≠ .inr v) → intoTime b s ≤ 0)
  · obtain ⟨b, hb, hb0⟩ := hend
    have hstart : startTime D (j, b) ≤ intoTime b s := by
      cases b
      · rw [intoTime_false]; exact hs.1
      · rw [intoTime_true]; linarith [hs.2]
    have e := h.resolvedEdge_intoTime (j, b) (u := intoTime b s) (by linarith)
    rw [intoTime_intoTime] at e
    cases hx : N.attach (j, b) with
    | inl i =>
      have hu0 := hb0 fun v hv => by rw [hx] at hv; cases hv
      have hst : startTime D (j, b) = collarTime (D.away (j, b)) := by
        unfold startTime; rw [hx]
      refine .inl ⟨b, i, hx, ⟨hst ▸ hstart, hu0⟩, e.1, ?_⟩
      rw [e.1, endPiece_of_inl D C η hx]
      show (1 : ℝ) / 2 ≤ 1 / 2 + _
      nlinarith [h.away_neg hx]
    | inr v =>
      have hst : startTime D (j, b) = 0 := by unfold startTime; rw [hx]
      exact .inr (.inl ⟨b, v, hx, ⟨hst ▸ hstart, hb⟩, e.1,
        e.1 ▸ h.piece_mem _ v hx _ ⟨hst ▸ hstart, hb⟩⟩)
  · have hkey : ∀ b, 0 < intoTime b s ∧ ∀ v, N.attach (j, b) = .inr v → η < intoTime b s := by
      intro b
      refine ⟨not_le.1 fun hle => hend ⟨b, by linarith, fun _ => hle⟩, fun v hv => ?_⟩
      exact not_le.1 fun hle => hend ⟨b, hle, fun hne => absurd hv (hne v)⟩
    have h0 := (hkey false).1
    have h1 := (hkey true).1
    rw [intoTime_false] at h0
    rw [intoTime_true] at h1
    have hs01 : s ∈ Ioo (0 : ℝ) 1 := ⟨h0, by linarith⟩
    have heq : resolvedEdge D C η j s = D.edge j s := by
      by_cases hin : ∃ b, intoTime b s < η
      · obtain ⟨b, hb⟩ := hin
        obtain ⟨hpos, hvert⟩ := hkey b
        have e := h.resolvedEdge_intoTime (j, b) (u := intoTime b s) (by linarith)
        rw [intoTime_intoTime] at e
        cases hx : N.attach (j, b) with
        | inl i =>
          rw [e.1, endPiece_of_inl D C η hx, collarPoint_of_nonneg hη
            (((N.attach_eq_inl _ i).1 hx) ▸ h.good.placed.end_level i) (h.away_neg hx) hpos.le]
          have habs : |s - endTime b| ≤ δ := by
            have : intoTime b s ≤ δ := by linarith
            cases b <;> simp only [intoTime, endTime, outward] at this hpos ⊢ <;>
              · rw [abs_le]; constructor <;> norm_num at * <;> linarith
          rw [(h.straight (j, b) s habs).1, Drawing.away, smul_smul]
          congr 2
          cases b <;> simp [intoTime, endTime, outward]
        | inr v => linarith [hvert v hx]
      · have hin : ∀ b, η ≤ intoTime b s := fun b => not_lt.1 fun hb => hin ⟨b, hb⟩
        have ha := hin false
        have hb := hin true
        rw [intoTime_false] at ha
        rw [intoTime_true] at hb
        exact (h.resolvedEdge_of_mem j ⟨ha, by linarith⟩).1
    refine .inr (.inr ⟨hs01, fun b v hv => ((hkey b).2 v hv).le, heq, ?_⟩)
    rw [heq]
    refine h.good.placed.edge_below j s (Ioo_subset_Icc_self hs01) fun b i hb => ?_
    cases b <;> simp [endTime] at hb <;> linarith

end Fits

end Skein.SLnCounit

end
