/-
Resolved drawings moved by a box below the wall and carried along tracks above it.
-/
import Canon.Lemmas.RibbonGraph.DiagramMap
import Canon.Lemmas.RibbonGraph.MovingPoints
import Canon.Lemmas.Skein.SLnCounit.ResolvedDiagram

/-!
# Moved resolved drawings

A placement moves a resolved drawing into a box of the square, rescales the levels, and replaces
the continuations above the level `3/5` by tracks: positions of the end points as functions of
the level.  If the tracks are disjoint, continue the box and rest near the top, the moved data
form a ribbon diagram.  Its points below the middle level are moved points of the resolved
drawing, the others are points of the tracks.

## Main definitions

* `Skein.SLnCounit.collarTrack`: the continuation as a function of the level.
* `Skein.SLnCounit.Placement`, `Skein.SLnCounit.Placement.IsAdmissible`: placements.
* `Skein.SLnCounit.movedShape`: the moved data.

## Main results

* `Skein.SLnCounit.Placement.exists_diagram`: they form a diagram.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff Topology

noncomputable section

universe u

namespace Skein.SLnCounit

open SLnSkein

variable {n : ℕ} {N : Net n}

/-- The position of the continuation of the end `i` over the level `t`. -/
def collarTrack (D : Drawing N) (η : ℝ) (i : Fin N.ends) (t : ℝ) : ℝ × ℝ :=
  ((collarPoint η (D.reading.pos (N.freeEnd i)) (D.away (N.freeEnd i)) (slot N.ends i)
      ((t - 1 / 2) / (D.away (N.freeEnd i)).2.2)).1,
    (collarPoint η (D.reading.pos (N.freeEnd i)) (D.away (N.freeEnd i)) (slot N.ends i)
      ((t - 1 / 2) / (D.away (N.freeEnd i)).2.2)).2.1)

/-- The level of the piece at the end `x` at the time `s` of its edge. -/
def endLevel (D : Drawing N) (x : Fin N.edges × Bool) (s : ℝ) : ℝ :=
  1 / 2 + intoTime x.2 s * (D.away x).2.2

/-- A placement: a box of the square, a change of the levels and tracks of the end points. -/
structure Placement (N : Net n) where
  /-- The box. -/
  block : Block
  /-- The new level of a level. -/
  height : ℝ → ℝ
  /-- The position of an end point over an old level. -/
  track : Fin N.ends → ℝ → ℝ × ℝ

namespace Placement

variable (P : Placement N)

/-- The map of space of a placement. -/
def space (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (P.block.1.1 + P.block.2.1.1 * p.1, P.block.1.2 + P.block.2.2.2 * p.2.1, P.height p.2.2)

/-- The map of space on vectors at a point. -/
def spaceDeriv (p : ℝ × ℝ × ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  (P.block.2.1.1 • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    ((P.block.2.2.2 •
        (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      (deriv P.height p.2.2 •
        (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))

variable (D : Drawing N) (η : ℝ)

/-- The correction of a piece at an end that carries it onto its track. -/
def shift (x : Fin N.edges × Bool) (s : ℝ) : ℝ × ℝ × ℝ :=
  match N.attach x with
  | .inl i => ((P.track i (endLevel D x s)).1 -
        (P.block.1.1 + P.block.2.1.1 * (collarTrack D η i (endLevel D x s)).1),
      (P.track i (endLevel D x s)).2 -
        (P.block.1.2 + P.block.2.2.2 * (collarTrack D η i (endLevel D x s)).2), 0)
  | .inr _ => 0

/-- The correction of a framing at an end that makes it the first direction at the top. -/
def frameShift (x : Fin N.edges × Bool) (s : ℝ) : ℝ × ℝ × ℝ :=
  match N.attach x with
  | .inl _ => ((1 - P.block.2.1.1) * smoothStep (6 / 10) (7 / 10) (endLevel D x s) *
      (collarFraming (D.reading.frame x).1 (D.away x) (intoTime x.2 s)).1, 0, 0)
  | .inr _ => 0

variable (C : Choice N)

/-- The moved ribbon of an edge. -/
def movedEdge (j : Fin N.edges) (σ : ℝ) : ℝ × ℝ × ℝ :=
  P.space (resolvedEdge D C η j (edgeTime D j σ)) + P.shift D η (j, false) (edgeTime D j σ) +
    P.shift D η (j, true) (edgeTime D j σ)

/-- The framing of the moved ribbon of an edge. -/
def movedFraming (j : Fin N.edges) (σ : ℝ) : ℝ × ℝ × ℝ :=
  P.spaceDeriv (resolvedEdge D C η j (edgeTime D j σ))
      (resolvedFraming D η j (edgeTime D j σ)) +
    P.frameShift D (j, false) (edgeTime D j σ) + P.frameShift D (j, true) (edgeTime D j σ)

/-- **A placement is admissible for a drawing at a size**: the box lies in the square, the
levels increase from `0` to `1`, and the tracks are smooth, continue the box up to the level
`3/5`, stay disjoint in the square above the middle level and rest near the top. -/
structure IsAdmissible : Prop where
  isRect : P.block.IsRect
  height_contDiff : ContDiff ℝ ∞ P.height
  height_deriv : ∀ t, 0 < deriv P.height t
  height_zero : P.height 0 = 0
  height_one : P.height 1 = 1
  track_contDiff : ∀ i, ContDiff ℝ ∞ (P.track i)
  track_low : ∀ i t, t ≤ 6 / 10 → P.track i t =
    (P.block.1.1 + P.block.2.1.1 * (collarTrack D η i t).1,
      P.block.1.2 + P.block.2.2.2 * (collarTrack D η i t).2)
  track_mem : ∀ i, ∀ t ∈ Icc (1 / 2 : ℝ) 1, P.track i t ∈ openSquare
  track_injective : ∀ i k, ∀ t ∈ Icc (1 / 2 : ℝ) 1, P.track i t = P.track k t → i = k
  track_top : ∃ δ > 0, ∀ i t, 1 - δ ≤ t → P.track i t = P.track i 1

end Placement

variable {R : Type u} [CommRing R] [NeZero n] (v : Rˣ)

/-- The end points of a placement on the top. -/
def Placement.targetPts (P : Placement N) : Set ((ℝ × ℝ) × (ℝ × ℝ) × VectorCat R n v × Bool) :=
  range fun i => (P.track i 1, (1, 0), colour v, (N.freeEnd i).2)

/-- **The moved data** of a resolved drawing. -/
def movedShape (P : Placement N) (D : Drawing N) (C : Choice N) (η : ℝ) :
    Shape (VectorCat R n v) :=
  Shape.mk (resolvedGraph C) (resolvedColouring v C)
    (Fin.addCases (fun i s => P.space (D.loop i s)) (fun j σ => P.movedEdge D η C j σ))
    (Fin.addCases (fun i s => P.spaceDeriv (D.loop i s) (D.loopFraming i s))
      (fun j σ => P.movedFraming D η C j σ))
    fun c q => P.space (resolvedPlaque D C η c q)

variable {D : Drawing N} {C : Choice N} {η δ : ℝ} {r : Fin N.vertices → ℝ} {P : Placement N}

omit [NeZero n] in
/-- The collar point in terms of its level. -/
theorem collarPoint_eq_collarTrack (D : Drawing N) (η : ℝ) (i : Fin N.ends)
    (hw : (D.away (N.freeEnd i)).2.2 ≠ 0) (u : ℝ) :
    collarPoint η (D.reading.pos (N.freeEnd i)) (D.away (N.freeEnd i)) (slot N.ends i) u =
      ((collarTrack D η i (1 / 2 + u * (D.away (N.freeEnd i)).2.2)).1,
        (collarTrack D η i (1 / 2 + u * (D.away (N.freeEnd i)).2.2)).2,
        1 / 2 + u * (D.away (N.freeEnd i)).2.2) := by
  simp only [collarTrack, add_sub_cancel_left, mul_div_assoc, div_self hw, mul_one]
  rfl

omit [NeZero n] in
/-- The continuation is smooth in the level. -/
theorem contDiff_collarTrack (D : Drawing N) (hη : η ≠ 0) (i : Fin N.ends) :
    ContDiff ℝ ∞ (collarTrack D η i) := by
  refine contDiff_iff_contDiffAt.2 fun t => ?_
  have h := contDiffAt_collarPoint (hη := fun _ : ℝ => η)
    (hp := fun _ => D.reading.pos (N.freeEnd i)) (hw := fun _ => D.away (N.freeEnd i))
    (hq := fun _ => slot N.ends i)
    (hu := fun t => (t - 1 / 2) / (D.away (N.freeEnd i)).2.2) (a := t) contDiffAt_const
    contDiffAt_const contDiffAt_const contDiffAt_const
    ((contDiffAt_id.sub contDiffAt_const).div_const _) hη
  exact h.fst.prodMk h.snd.fst

omit [NeZero n] in
/-- The level of a piece is smooth in the time. -/
theorem contDiff_endLevel (D : Drawing N) (x : Fin N.edges × Bool) :
    ContDiff ℝ ∞ (endLevel D x) := by
  unfold endLevel intoTime
  fun_prop

omit [NeZero n] in
/-- The two times measured into an edge add up to one. -/
theorem intoTime_not (b : Bool) (s : ℝ) : intoTime (!b) s = 1 - intoTime b s := by
  cases b <;> simp [intoTime_true, intoTime_false]

namespace Placement

omit [NeZero n] in
/-- Where the level of an end is low, there is no correction. -/
theorem shift_eq_zero (hP : P.IsAdmissible D η) {x : Fin N.edges × Bool} {s : ℝ}
    (hlow : ∀ i, N.attach x = .inl i → endLevel D x s ≤ 6 / 10) :
    P.shift D η x s = 0 ∧ P.frameShift D x s = 0 := by
  unfold Placement.shift Placement.frameShift
  cases hx : N.attach x with
  | inl i =>
    simp [hP.track_low i _ (hlow i hx),
      smoothStep_of_le (show (6 / 10 : ℝ) < 7 / 10 by norm_num) (hlow i hx)]
  | inr c => exact ⟨rfl, rfl⟩

omit [NeZero n] in
/-- The corrections are smooth. -/
theorem contDiff_shift (hP : P.IsAdmissible D η) (hη : η ≠ 0) (x : Fin N.edges × Bool) :
    ContDiff ℝ ∞ (P.shift D η x) ∧ ContDiff ℝ ∞ (P.frameShift D x) := by
  have hl := contDiff_endLevel D x
  unfold Placement.shift Placement.frameShift
  cases N.attach x with
  | inl i =>
    have ht := (hP.track_contDiff i).comp hl
    have hc := (contDiff_collarTrack D hη i).comp hl
    exact ⟨(ht.fst.sub (contDiff_const.add (contDiff_const.mul hc.fst))).prodMk
        ((ht.snd.sub (contDiff_const.add (contDiff_const.mul hc.snd))).prodMk contDiff_const),
      ((contDiff_const.mul ((contDiff_smoothStep _ _).comp hl)).mul
        (contDiff_iff_contDiffAt.2 fun s => (contDiffAt_collarFraming contDiffAt_const
          contDiffAt_const (hu := intoTime x.2)
          (by unfold intoTime; fun_prop)).fst)).prodMk contDiff_const⟩
  | inr c => exact ⟨contDiff_const, contDiff_const⟩

omit [NeZero n] in
/-- The derivative of the map of space. -/
theorem hasFDerivAt_space (hP : P.IsAdmissible D η) (p : ℝ × ℝ × ℝ) :
    HasFDerivAt P.space (P.spaceDeriv p) p := by
  have hz : HasFDerivAt (fun q : ℝ × ℝ × ℝ => P.height q.2.2)
      (deriv P.height p.2.2 •
        (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    ((hP.height_contDiff.differentiable (by simp) p.2.2).hasDerivAt).comp_hasFDerivAt p
      (hasFDerivAt_snd.snd)
  exact ((hasFDerivAt_fst.const_mul _).const_add _).prodMk
    (((hasFDerivAt_snd.fst.const_mul _).const_add _).prodMk hz)

omit [NeZero n] in
/-- The map of space is smooth. -/
theorem contDiff_space (hP : P.IsAdmissible D η) : ContDiff ℝ ∞ P.space :=
  (contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk
    ((contDiff_const.add (contDiff_const.mul contDiff_snd.fst)).prodMk
      (hP.height_contDiff.comp contDiff_snd.snd))

omit [NeZero n] in
/-- The map of space on vectors depends smoothly on the point and the vector. -/
theorem contDiff_spaceDeriv (hP : P.IsAdmissible D η) {f g : ℝ → ℝ × ℝ × ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun s => P.spaceDeriv (f s) (g s) :=
  (contDiff_const.mul hg.fst).prodMk ((contDiff_const.mul hg.snd.fst).prodMk
    (((contDiff_infty_iff_deriv.1 hP.height_contDiff).2.comp hf.snd.snd).mul hg.snd.snd))

omit [NeZero n] in
/-- The new levels increase. -/
theorem strictMono_height (hP : P.IsAdmissible D η) : StrictMono P.height :=
  strictMono_of_deriv_pos hP.height_deriv

omit [NeZero n] in
/-- The map of space is injective. -/
theorem space_injective (hP : P.IsAdmissible D η) : Function.Injective P.space := by
  intro p q he
  obtain ⟨h1, h2, h3⟩ := Prod.mk.inj he |>.imp id Prod.mk.inj
  exact Prod.ext (mul_left_cancel₀ hP.isRect.2.2.1.ne' (add_left_cancel h1))
    (Prod.ext (mul_left_cancel₀ hP.isRect.2.2.2.1.ne' (add_left_cancel h2))
      (P.strictMono_height hP |>.injective h3))

omit [NeZero n] in
/-- The derivative of the map of space is injective. -/
theorem spaceDeriv_injective (hP : P.IsAdmissible D η) (p : ℝ × ℝ × ℝ) :
    Function.Injective (P.spaceDeriv p) := by
  intro a b he
  have h1 : _ = _ := congrArg Prod.fst he
  have h2 : _ = _ := congrArg (fun z => z.2.1) he
  have h3 : _ = _ := congrArg (fun z => z.2.2) he
  exact Prod.ext (mul_left_cancel₀ hP.isRect.2.2.1.ne' h1)
    (Prod.ext (mul_left_cancel₀ hP.isRect.2.2.2.1.ne' h2)
      (mul_left_cancel₀ (hP.height_deriv _).ne' h3))

omit [NeZero n] in
/-- The map of space keeps the orientation. -/
theorem det3_spaceDeriv_pos (hP : P.IsAdmissible D η) (p : ℝ × ℝ × ℝ) :
    0 < det3 (P.spaceDeriv p (1, 0, 0)) (P.spaceDeriv p (0, 1, 0))
      (P.spaceDeriv p (0, 0, 1)) := by
  have h := mul_pos (mul_pos hP.isRect.2.2.1 hP.isRect.2.2.2.1) (hP.height_deriv p.2.2)
  simpa [spaceDeriv, det3, mul_assoc] using h

omit [NeZero n] in
/-- The map of space keeps the open cube. -/
theorem space_mem_openCube (hP : P.IsAdmissible D η) {p : ℝ × ℝ × ℝ} (hp : p ∈ openCube) :
    P.space p ∈ openCube := by
  obtain ⟨⟨hx, hy⟩, hz⟩ := hp
  obtain ⟨-, -, ha, hb, ha0, ha1, hb0, hb1⟩ := hP.isRect
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> simp only [space]
  · nlinarith [mul_pos ha hx.1]
  · nlinarith [mul_pos ha (sub_pos.2 hx.2)]
  · nlinarith [mul_pos hb hy.1]
  · nlinarith [mul_pos hb (sub_pos.2 hy.2)]
  · have := P.strictMono_height hP hz.1
    rwa [hP.height_zero] at this
  · have := P.strictMono_height hP hz.2
    rwa [hP.height_one] at this

variable (h : Fits D C η δ r) (hP : P.IsAdmissible D η)
include h hP

/-- Where the levels of the ends of an edge are low, the moved edge is the image of the edge. -/
theorem movedEdge_eventually {j : Fin N.edges} {σ : ℝ}
    (hlow : ∀ b i, N.attach (j, b) = .inl i → 0 ≤ intoTime b (edgeTime D j σ)) :
    ∀ᶠ τ in 𝓝 σ, P.movedEdge D η C j τ = P.space (resolvedEdge D C η j (edgeTime D j τ)) ∧
      P.movedFraming D η C j τ = P.spaceDeriv (resolvedEdge D C η j (edgeTime D j τ))
        (resolvedFraming D η j (edgeTime D j τ)) := by
  have hev : ∀ b, ∀ᶠ τ in 𝓝 σ, ∀ i, N.attach (j, b) = .inl i →
      endLevel D (j, b) (edgeTime D j τ) ≤ 6 / 10 := fun b => by
    cases hx : N.attach (j, b) with
    | inl i =>
      have hc : Continuous fun τ => endLevel D (j, b) (edgeTime D j τ) := by
        unfold endLevel intoTime edgeTime
        fun_prop
      have h0 : endLevel D (j, b) (edgeTime D j σ) < 6 / 10 := by
        have h1 := mul_nonpos_of_nonneg_of_nonpos (hlow b i hx) (h.away_neg hx).le
        rw [endLevel]
        linarith
      exact (hc.continuousAt.eventually (eventually_lt_nhds h0)).mono fun τ ht k _ => ht.le
    | inr c => exact Filter.Eventually.of_forall fun τ i hi => by cases hi
  filter_upwards [hev false, hev true] with τ h0 h1
  simp [movedEdge, movedFraming, shift_eq_zero hP h0, shift_eq_zero hP h1]

/-- On a continuation the moved edge runs over its track. -/
theorem movedEdge_collar {j : Fin N.edges} {b : Bool} {i : Fin N.ends}
    (hx : N.attach (j, b) = .inl i) {σ : ℝ} (hu : intoTime b (edgeTime D j σ) ≤ 0) :
    P.movedEdge D η C j σ =
        ((P.track i (endLevel D (j, b) (edgeTime D j σ))).1,
          (P.track i (endLevel D (j, b) (edgeTime D j σ))).2,
          P.height (endLevel D (j, b) (edgeTime D j σ))) ∧
      P.movedFraming D η C j σ = ((P.block.2.1.1 + (1 - P.block.2.1.1) *
          smoothStep (6 / 10) (7 / 10) (endLevel D (j, b) (edgeTime D j σ))) *
        (collarFraming (D.reading.frame (j, b)).1 (D.away (j, b))
          (intoTime b (edgeTime D j σ))).1, 0, 0) := by
  set s := edgeTime D j σ
  have hfe : N.freeEnd i = (j, b) := (N.attach_eq_inl _ i).1 hx
  obtain ⟨e1, e2⟩ := h.resolvedEdge_intoTime (j, b)
    (show intoTime b s < 2 * η by linarith [h.pos])
  rw [intoTime_intoTime] at e1 e2
  have hoth : P.shift D η (j, !b) s = 0 ∧ P.frameShift D (j, !b) s = 0 :=
    shift_eq_zero hP fun k hk => by
      have hnn : 0 ≤ intoTime (!b) s := by rw [intoTime_not]; linarith
      have h1 := mul_nonpos_of_nonneg_of_nonpos hnn (h.away_neg hk).le
      rw [endLevel]
      linarith
  have hsplit : P.movedEdge D η C j σ = P.space (resolvedEdge D C η j s) + P.shift D η (j, b) s ∧
      P.movedFraming D η C j σ = P.spaceDeriv (resolvedEdge D C η j s)
        (resolvedFraming D η j s) + P.frameShift D (j, b) s := by
    cases b <;> simp only [Bool.not_false, Bool.not_true] at hoth <;>
      simp [movedEdge, movedFraming, s, hoth.1, hoth.2]
  have hw : (D.away (N.freeEnd i)).2.2 ≠ 0 := hfe ▸ (h.away_neg hx).ne
  have hpt : resolvedEdge D C η j s =
      ((collarTrack D η i (endLevel D (j, b) s)).1, (collarTrack D η i (endLevel D (j, b) s)).2,
        endLevel D (j, b) s) := by
    rw [e1, endPiece_of_inl D C η hx]
    have := collarPoint_eq_collarTrack D η i hw (intoTime b s)
    rw [hfe] at this
    exact this
  refine ⟨?_, ?_⟩
  · rw [hsplit.1, hpt]
    simp [space, shift, hx]
  · rw [hsplit.2, e2, endPieceFraming_of_inl D hx]
    simp only [spaceDeriv, frameShift, hx, collarFraming, ContinuousLinearMap.prod_apply,
      smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, Prod.mk_add_mk,
      mul_zero, add_zero]
    refine Prod.ext ?_ rfl
    simp only []
    ring

omit hP in
/-- **The two kinds of points of a moved edge**: a point of a track, or a moved point below the
middle level. -/
theorem movedEdge_cases (j : Fin N.edges) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    (∃ b i, N.attach (j, b) = .inl i ∧
      intoTime b (edgeTime D j σ) ∈ Icc (collarTime (D.away (j, b))) 0 ∧
      endLevel D (j, b) (edgeTime D j σ) ∈ Icc (1 / 2 : ℝ) 1) ∨
    ((resolvedEdge D C η j (edgeTime D j σ)).2.2 < 1 / 2 ∧
      ∀ b i, N.attach (j, b) = .inl i → 0 ≤ intoTime b (edgeTime D j σ)) := by
  rcases h.edge_cases j (Fits.edgeTime_mem h.good.toIsShaped j hσ) with
    ⟨b, i, hx, hu, -, -⟩ | ⟨b, c, hx, hu, -, hm⟩ | ⟨h01, -, -, hz⟩
  · refine Or.inl ⟨b, i, hx, hu, ?_, ?_⟩ <;> rw [endLevel]
    · nlinarith [hu.2, h.away_neg hx]
    · have := collarPoint_level_time (h.away_neg hx)
      nlinarith [mul_le_mul_of_nonpos_right hu.1 (h.away_neg hx).le]
  · refine Or.inr ⟨(h.ball_subset c _ hm).2, fun b' i hi => ?_⟩
    rcases Bool.eq_or_eq_not b' b with rfl | rfl
    · rw [hx] at hi
      cases hi
    · rw [intoTime_not]
      linarith [hu.2, h.margin, h.margin_le, h.pos]
  · refine Or.inr ⟨hz, fun b i _ => ?_⟩
    cases b
    · rw [intoTime_false]; exact h01.1.le
    · rw [intoTime_true]; linarith [h01.2]

/-- The moved ribbons are regular. -/
theorem movedEdge_independent (hc : ∀ j, ContDiff ℝ ∞ (P.movedEdge D η C j)) (j : Fin N.edges)
    {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![deriv (P.movedEdge D η C j) σ, P.movedFraming D η C j σ] := by
  set L := 1 - startTime D (j, true) - startTime D (j, false)
  have hL : L ≠ 0 := (Fits.edgeSpeed_pos h.good.toIsShaped j).ne'
  rcases movedEdge_cases h j hσ with ⟨b, i, hx, hu, ht⟩ | ⟨-, hlow⟩
  · have hd : HasDerivAt (P.movedEdge D η C j) (deriv (P.movedEdge D η C j) σ) σ :=
      ((hc j).differentiable (by simp) σ).hasDerivAt
    have hz : (deriv (P.movedEdge D η C j) σ).2.2 ≠ 0 := by
      set g : ℝ → ℝ := fun τ => P.height (endLevel D (j, b) (edgeTime D j τ))
      have hg : HasDerivAt g (deriv P.height (endLevel D (j, b) (edgeTime D j σ)) *
          ((-outward b) * (L * (D.away (j, b)).2.2))) σ := by
        have h1 : HasDerivAt (fun τ => endLevel D (j, b) (edgeTime D j τ))
            ((-outward b) * (L * (D.away (j, b)).2.2)) σ := by
          have h2 : HasDerivAt (edgeTime D j) L σ := by
            show HasDerivAt (fun σ => startTime D (j, false) + σ * L) L σ
            simpa using ((hasDerivAt_id σ).mul_const L).const_add (startTime D (j, false))
          have h3 := (((hasDerivAt_intoTime b (edgeTime D j σ)).comp σ h2).mul_const
            (D.away (j, b)).2.2).const_add (1 / 2)
          simpa [endLevel, mul_assoc] using h3
        exact ((hP.height_contDiff.differentiable (by simp) _).hasDerivAt).comp σ h1
      have hcoord := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt σ hd
      have hcont : Continuous fun τ => intoTime b (edgeTime D j τ) := by
        unfold intoTime edgeTime; fun_prop
      have hne : deriv P.height (endLevel D (j, b) (edgeTime D j σ)) *
          ((-outward b) * (L * (D.away (j, b)).2.2)) ≠ 0 :=
        mul_ne_zero (hP.height_deriv _).ne'
          (mul_ne_zero (by cases b <;> simp [outward]) (mul_ne_zero hL (h.away_neg hx).ne))
      -- the level is that of the track also a little inside the edge
      have hg' : (fun τ => (P.movedEdge D η C j τ).2.2) =ᶠ[𝓝 σ] g := by
        filter_upwards [hcont.continuousAt.eventually
          (eventually_lt_nhds (show intoTime b (edgeTime D j σ) < 2 * η by
            linarith [hu.2, h.pos]))] with τ hτ
        have hzero : ∀ x : Fin N.edges × Bool, ∀ s, (P.shift D η x s).2.2 = 0 := fun x s => by
          unfold shift
          cases N.attach x <;> rfl
        have e := (h.resolvedEdge_intoTime (j, b) hτ).1
        rw [intoTime_intoTime] at e
        simp [movedEdge, space, hzero, e, endPiece_of_inl D C η hx, collarPoint, g, endLevel]
      have e := (hcoord.congr_of_eventuallyEq hg'.symm).unique hg
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd'] at e
      rw [e]
      exact hne
    rw [(movedEdge_collar h hP hx hu.2).2]
    obtain ⟨r₀, hr₀, er⟩ := h.good.placed.end_framing i
    rw [(N.attach_eq_inl _ i).1 hx] at er
    set S := smoothStep (6 / 10) (7 / 10) (endLevel D (j, b) (edgeTime D j σ))
    have hpos : 0 < (P.block.2.1.1 + (1 - P.block.2.1.1) * S) *
        (collarFraming (D.reading.frame (j, b)).1 (D.away (j, b))
          (intoTime b (edgeTime D j σ))).1 := by
      refine mul_pos ?_ (collarFraming_pos (by rw [er]; exact hr₀) _)
      have h0 : 0 ≤ S := smoothStep_nonneg _ _ _
      have h1 : S ≤ 1 := smoothStep_le_one _ _ _
      have ha := hP.isRect.2.2.1
      rcases h0.eq_or_lt with h0 | h0
      · rw [← h0]; linarith
      · nlinarith [mul_nonneg (sub_nonneg.2 h1) ha.le]
    refine LinearIndependent.pair_iff.2 fun a c hac => ?_
    have h3 : _ = _ := congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) hac
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, add_zero, Prod.snd_zero] at h3
    obtain rfl : a = 0 := (mul_eq_zero.1 h3).resolve_right hz
    have h1 : _ = _ := congrArg Prod.fst hac
    simp only [zero_smul, zero_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero] at h1
    exact ⟨rfl, (mul_eq_zero.1 h1).resolve_right hpos.ne'⟩
  · have hev := movedEdge_eventually h hP hlow
    rw [(show P.movedEdge D η C j =ᶠ[𝓝 σ]
        (P.space ∘ fun τ => resolvedEdge D C η j (edgeTime D j τ)) from
        hev.mono fun _ e => e.1).deriv_eq, hev.self_of_nhds.2]
    have hd : DifferentiableAt ℝ (fun τ => resolvedEdge D C η j (edgeTime D j τ)) σ :=
      (((h.contDiff_resolvedEdge j).1.comp (by unfold edgeTime; fun_prop)).differentiable
        (by simp)) σ
    rw [((hasFDerivAt_space hP _).comp_hasDerivAt σ hd.hasDerivAt).deriv]
    have hind := LinearIndependent.pair_iff.1 (h.ribbon_independent j hσ)
    refine LinearIndependent.pair_iff.2 fun a c hac => hind a c
      (spaceDeriv_injective hP (resolvedEdge D C η j (edgeTime D j σ)) ?_)
    simpa using hac

variable {R : Type u} [CommRing R] (v : Rˣ)

/-- **The moved data form a diagram** between the empty boundary and the end points of the
tracks. -/
theorem exists_diagram {B : Boundary (VectorCat R n v)} (hB : B.pts = P.targetPts v) :
    ∃ T : Diagram (∅ : Boundary (VectorCat R n v)) B, T.shape = movedShape v P D C η := by
  have hD := h.good.toIsShaped
  obtain ⟨T, hT⟩ := h.exists_diagram v
  set T₀ := T.ofShape _ hT
  have hstr : ∀ x s, T₀.strand x s = Fin.addCases (motive := fun _ => ℝ → ℝ × ℝ × ℝ)
      (fun i => D.loop i) (fun j σ => resolvedEdge D C η j (edgeTime D j σ)) x s := fun _ _ => rfl
  have hstrL : ∀ i s, T₀.strand (Fin.castAdd N.edges i) s = D.loop i s := fun i s =>
    (hstr _ s).trans (by rw [Fin.addCases_left])
  have hstrR : ∀ j s, T₀.strand (Fin.natAdd N.loops j) s =
      resolvedEdge D C η j (edgeTime D j s) := fun j s =>
    (hstr _ s).trans (by rw [Fin.addCases_right])
  have hedge : ∀ j, ContDiff ℝ ∞ (P.movedEdge D η C j) ∧
      ContDiff ℝ ∞ (P.movedFraming D η C j) := fun j => by
    have ht : ContDiff ℝ ∞ (edgeTime D j) := by unfold edgeTime; fun_prop
    refine ⟨(((contDiff_space hP).comp ((h.contDiff_resolvedEdge j).1.comp ht)).add
      ((contDiff_shift hP h.pos.ne' (j, false)).1.comp ht)).add
      ((contDiff_shift hP h.pos.ne' (j, true)).1.comp ht), ?_⟩
    exact ((contDiff_spaceDeriv hP ((h.contDiff_resolvedEdge j).1.comp ht)
      ((h.contDiff_resolvedEdge j).2.comp ht)).add
      ((contDiff_shift hP h.pos.ne' (j, false)).2.comp ht)).add
      ((contDiff_shift hP h.pos.ne' (j, true)).2.comp ht)
  have hlowpt : ∀ c, ∀ q ∈ unitSquare, (resolvedPlaque D C η c q).2.2 < 1 / 2 := fun c q hq =>
    (h.ball_subset c _ (h.plaque_mem c q hq)).2
  have htop : ∀ {j b i}, N.attach (j, b) = .inl i → ∀ {σ : ℝ},
      endLevel D (j, b) (edgeTime D j σ) = 1 ↔ σ = level b := by
    intro j b i hx σ
    have hw := h.away_neg hx
    have hst : startTime D (j, b) = collarTime (D.away (j, b)) := by unfold startTime; rw [hx]
    have hval : intoTime b (edgeTime D j (level b)) = collarTime (D.away (j, b)) := by
      rw [Fits.edgeTime_level, intoTime_intoTime, hst]
    constructor
    · intro he
      refine Fits.edgeTime_injective hD j ?_
      have := congrArg (intoTime b) (show intoTime b (edgeTime D j σ) =
        intoTime b (edgeTime D j (level b)) by
          rw [hval]
          refine mul_right_cancel₀ hw.ne ?_
          have := collarPoint_level_time hw
          rw [endLevel] at he
          linarith)
      simpa using this
    · rintro rfl
      rw [endLevel, hval]
      exact collarPoint_level_time hw
  have hpt : ∀ {j : Fin N.edges} {σ : ℝ},
      (∀ b i, N.attach (j, b) = .inl i → 0 ≤ intoTime b (edgeTime D j σ)) →
      P.movedEdge D η C j σ = P.space (resolvedEdge D C η j (edgeTime D j σ)) := fun hl =>
    (movedEdge_eventually h hP hl).self_of_nhds.1
  refine ⟨{
    graph := resolvedGraph C
    colouring := resolvedColouring v C
    strand := Fin.addCases (fun i s => P.space (D.loop i s)) (fun j σ => P.movedEdge D η C j σ)
    framing := Fin.addCases (fun i s => P.spaceDeriv (D.loop i s) (D.loopFraming i s))
      (fun j σ => P.movedFraming D η C j σ)
    plaque := fun c q => P.space (resolvedPlaque D C η c q)
    boundary_covered := ?_
    plaque_upward := ?_
    strand_contDiff := ?_
    framing_contDiff := ?_
    plaque_contDiff := ?_
    framing_independent := ?_
    plaque_immersion := ?_
    annular_periodic := ?_
    strand_injective := ?_
    plaque_injective := ?_
    strand_plaque := ?_
    legs_attached := ?_
    strand_mem_openCube := ?_
    plaque_mem_openCube := ?_
    free_end := ?_ }, rfl⟩
  · intro top a ha
    cases top
    · exact ha.elim
    · simp only [if_true] at ha
      rw [hB] at ha
      obtain ⟨i, rfl⟩ := ha
      rcases hfe : N.freeEnd i with ⟨j, b⟩
      have hx : N.attach (j, b) = .inl i := (N.attach_eq_inl _ i).2 hfe
      refine ⟨(Fin.natAdd N.loops j, b), (isFree_resolvedGraph C j b).2 ⟨i, hx⟩, ?_⟩
      have ht : endLevel D (j, b) (edgeTime D j (level b)) = 1 := (htop hx).2 rfl
      have hu : intoTime b (edgeTime D j (level b)) ≤ 0 := by
        rw [Fits.edgeTime_level, intoTime_intoTime]
        exact Fits.startTime_nonpos hD _
      simp only [Fin.addCases_right]
      rw [(movedEdge_collar h hP hx hu).1, ht, hP.height_one]
      rfl
  · intro (c : Fin N.vertices) q hq
    have hd : DifferentiableAt ℝ (resolvedPlaque D C η c) q :=
      ((T₀.plaque_contDiff c).differentiable (by simp)) q
    rw [show (fun q => P.space (resolvedPlaque D C η c q)) = P.space ∘ resolvedPlaque D C η c
      from rfl, ((hasFDerivAt_space hP _).comp q hd.hasFDerivAt).fderiv]
    exact mul_pos (hP.height_deriv _) (T₀.plaque_upward c q hq)
  · intro (r' : Fin (N.loops + N.edges))
    induction r' using Fin.addCases with
    | left i => simpa [Function.comp_def] using (contDiff_space hP).comp (h.good.loop_contDiff i)
    | right j => simpa using (hedge j).1
  · intro (r' : Fin (N.loops + N.edges))
    induction r' using Fin.addCases with
    | left i =>
      simpa using contDiff_spaceDeriv hP (h.good.loop_contDiff i) (h.good.loopFraming_contDiff i)
    | right j => simpa using (hedge j).2
  · exact fun c => (contDiff_space hP).comp (T₀.plaque_contDiff c)
  · intro (r' : Fin (N.loops + N.edges)) s hs
    induction r' using Fin.addCases with
    | left i =>
      simp only [Fin.addCases_left]
      rw [show (fun s => P.space (D.loop i s)) = P.space ∘ D.loop i from rfl,
        ((hasFDerivAt_space hP _).comp_hasDerivAt s
          (((h.good.loop_contDiff i).differentiable (by simp)) s).hasDerivAt).deriv]
      have hind : LinearIndependent ℝ ![deriv (D.loop i) s, D.loopFraming i s] := by
        simpa [Drawing.reading] using h.good.embedded.loop_independent i s hs
      refine LinearIndependent.pair_iff.2 fun a c hac =>
        LinearIndependent.pair_iff.1 hind a c (spaceDeriv_injective hP (D.loop i s) ?_)
      simpa using hac
    | right j =>
      simp only [Fin.addCases_right]
      exact movedEdge_independent h hP (fun j => (hedge j).1) j hs
  · intro (c : Fin N.vertices) q hq
    have hd : DifferentiableAt ℝ (resolvedPlaque D C η c) q :=
      ((T₀.plaque_contDiff c).differentiable (by simp)) q
    rw [show (fun q => P.space (resolvedPlaque D C η c q)) = P.space ∘ resolvedPlaque D C η c
      from rfl, ((hasFDerivAt_space hP _).comp q hd.hasFDerivAt).fderiv]
    exact (spaceDeriv_injective hP _).comp (T₀.plaque_immersion c q hq)
  · intro (r' : Fin (N.loops + N.edges)) hr'
    induction r' using Fin.addCases with
    | left i =>
      simp only [Fin.addCases_left, Function.Periodic]
      have h1 := h.good.placed.loop_periodic i
      have h2 := h.good.placed.loopFraming_periodic i
      simp only [Drawing.reading] at h1 h2
      exact ⟨fun s => by rw [h1 s], fun s => by rw [h1 s, h2 s]⟩
    | right j => simp [resolvedGraph] at hr'
  · intro (r₁ : Fin (N.loops + N.edges)) (r₂ : Fin (N.loops + N.edges)) s s' hs hs' he
    have inj := T₀.strand_injective r₁ r₂ s s' hs hs'
    induction r₁ using Fin.addCases with
    | left i =>
      induction r₂ using Fin.addCases with
      | left i' =>
        simp only [Fin.addCases_left] at he
        exact inj (by simp only [hstrL]; exact P.space_injective hP he)
      | right j =>
        simp only [Fin.addCases_left, Fin.addCases_right] at he
        rcases movedEdge_cases h j hs' with ⟨b, k, hx, hu, ht⟩ | ⟨-, hl⟩
        · rw [(movedEdge_collar h hP hx hu.2).1] at he
          have e3 := (P.strictMono_height hP).injective (congrArg (fun z => z.2.2) he)
          linarith [h.good.placed.loop_below i s hs, ht.1,
            show (D.reading.loop i s).2.2 = endLevel D (j, b) (edgeTime D j s') from e3]
        · rw [hpt hl] at he
          exact inj (by simp only [hstrL, hstrR]; exact P.space_injective hP he)
    | right j =>
      induction r₂ using Fin.addCases with
      | left i =>
        simp only [Fin.addCases_left, Fin.addCases_right] at he
        rcases movedEdge_cases h j hs with ⟨b, k, hx, hu, ht⟩ | ⟨-, hl⟩
        · rw [(movedEdge_collar h hP hx hu.2).1] at he
          have e3 := (P.strictMono_height hP).injective (congrArg (fun z => z.2.2) he)
          linarith [h.good.placed.loop_below i s' hs', ht.1,
            show endLevel D (j, b) (edgeTime D j s) = (D.reading.loop i s').2.2 from e3]
        · rw [hpt hl] at he
          exact inj (by simp only [hstrL, hstrR]; exact P.space_injective hP he)
      | right j' =>
        simp only [Fin.addCases_right] at he
        rcases movedEdge_cases h j hs with ⟨b, i, hx, hu, ht⟩ | ⟨hz, hl⟩ <;>
          rcases movedEdge_cases h j' hs' with ⟨b', i', hx', hu', ht'⟩ | ⟨hz', hl'⟩
        · rw [(movedEdge_collar h hP hx hu.2).1, (movedEdge_collar h hP hx' hu'.2).1] at he
          simp only [Prod.mk.injEq] at he
          have et := (P.strictMono_height hP).injective he.2.2
          obtain rfl := hP.track_injective i i' _ ht (by
            conv_rhs => rw [et]
            exact Prod.ext he.1 he.2.1)
          have hxx : ((j, b) : Fin N.edges × Bool) = (j', b') :=
            ((N.attach_eq_inl _ i).1 hx).symm.trans ((N.attach_eq_inl _ i).1 hx')
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxx
          have eu : intoTime b (edgeTime D j s) = intoTime b (edgeTime D j s') :=
            mul_right_cancel₀ (h.away_neg hx).ne (by simpa [endLevel] using et)
          have es : edgeTime D j s = edgeTime D j s' := by
            simpa using congrArg (intoTime b) eu
          exact ⟨rfl, Or.inl (Fits.edgeTime_injective hD j es)⟩
        · rw [(movedEdge_collar h hP hx hu.2).1, hpt hl'] at he
          have e3 := (P.strictMono_height hP).injective (congrArg (fun z => z.2.2) he)
          linarith [ht.1]
        · rw [(movedEdge_collar h hP hx' hu'.2).1, hpt hl] at he
          have e3 := (P.strictMono_height hP).injective (congrArg (fun z => z.2.2) he)
          linarith [ht'.1]
        · rw [hpt hl, hpt hl'] at he
          exact inj (by simp only [hstrR]; exact P.space_injective hP he)
  · exact fun c c' q q' hq hq' he =>
      T₀.plaque_injective c c' q q' hq hq' (P.space_injective hP he)
  · intro (r' : Fin (N.loops + N.edges)) c s q hs hq he
    have key := T₀.strand_plaque r' c s q hs hq
    induction r' using Fin.addCases with
    | left i =>
      simp only [Fin.addCases_left] at he
      exact key (by simp only [hstrL]; exact P.space_injective hP he)
    | right j =>
      simp only [Fin.addCases_right] at he
      rcases movedEdge_cases h j hs with ⟨b, i, hx, hu, ht⟩ | ⟨-, hl⟩
      · rw [(movedEdge_collar h hP hx hu.2).1] at he
        have e3 := (P.strictMono_height hP).injective (congrArg (fun z => z.2.2) he)
        linarith [hlowpt c q hq, ht.1]
      · rw [hpt hl] at he
        exact key (by simp only [hstrR]; exact P.space_injective hP he)
  · intro (c : Fin N.vertices) top
    obtain ⟨xs, hxs, hmem, hlegs⟩ := T₀.legs_attached c top
    refine ⟨xs, hxs, hmem, ?_⟩
    rw [List.forall₂_iff_zip] at hlegs ⊢
    refine ⟨hlegs.1, fun {e x} hex => ?_⟩
    obtain ⟨(r' : Fin (N.loops + N.edges)), b⟩ := e
    have hz := List.of_mem_zip hex
    induction r' using Fin.addCases with
    | left i =>
      exact absurd hz.1 ((resolvedGraph C).annular_not_leg _ _ _ _ (by simp [resolvedGraph]))
    | right j =>
      obtain ⟨k, hk, rfl⟩ : ∃ k, (C.legOrder c k).1 = (j, b) ∧ top = false := by
        cases top
        · obtain ⟨k, hk⟩ := (List.mem_ofFn' _ _).1 hz.1
          refine ⟨k, ?_, rfl⟩
          exact Prod.ext (Fin.natAdd_injective _ _ (Prod.mk.inj hk).1) (Prod.mk.inj hk).2
        · exact absurd hz.1 List.not_mem_nil
      have hx : N.attach (j, b) = .inr c := by
        have e := (C.legOrder c k).2
        rw [hk] at e
        exact e
      have hl : ∀ b' i, N.attach (j, b') = .inl i →
          0 ≤ intoTime b' (edgeTime D j (level b)) := fun b' i hi => by
        have hst : startTime D (j, b) = 0 := by unfold startTime; rw [hx]
        rcases Bool.eq_or_eq_not b' b with rfl | rfl
        · rw [hx] at hi
          cases hi
        · rw [intoTime_not, Fits.edgeTime_level, intoTime_intoTime, hst]
          norm_num
      have hev := movedEdge_eventually h hP hl
      have hq : Differentiable ℝ P.space := (contDiff_space hP).differentiable (by simp)
      have hf : ∀ p, fderiv ℝ P.space p = P.spaceDeriv p := fun p =>
        (hasFDerivAt_space hP p).fderiv
      have hleg := (hlegs.2 hex).mapSpace (Θ := P.space) hq
        (by rw [hf]; exact det3_spaceDeriv_pos hP _)
        ((T₀.strand_contDiff _).differentiable (by simp))
        ((T₀.plaque_contDiff c).differentiable (by simp))
      simp only [T₀, Diagram.ofShape, resolvedShape, Shape.mk, Shape.strand, Shape.framing,
        Shape.plaque, Fin.addCases_right, hf] at hleg
      simp only [Fin.addCases_right]
      obtain ⟨e1, ⟨a, b', hb', e2⟩, e3⟩ := hleg
      refine ⟨hev.self_of_nhds.1.trans e1, ⟨a, b', hb', ?_⟩, ?_⟩
      · rw [← e2]
        congr 1
        exact Filter.EventuallyEq.deriv_eq (hev.mono fun _ e => e.1)
      · beta_reduce
        rw [hev.self_of_nhds.2]
        exact e3
  · intro (r' : Fin (N.loops + N.edges)) s hs hfree
    have key := T₀.strand_mem_openCube r' s hs hfree
    induction r' using Fin.addCases with
    | left i =>
      simp only [Fin.addCases_left]
      exact space_mem_openCube hP (by simpa only [hstrL, hstrR] using key)
    | right j =>
      simp only [Fin.addCases_right]
      rcases movedEdge_cases h j hs with ⟨b, i, hx, hu, ht⟩ | ⟨-, hl⟩
      · rw [(movedEdge_collar h hP hx hu.2).1]
        have h1 : endLevel D (j, b) (edgeTime D j s) < 1 := lt_of_le_of_ne ht.2 fun he =>
          hfree b ((isFree_resolvedGraph C j b).2 ⟨i, hx⟩) ((htop hx).1 he)
        refine ⟨hP.track_mem i _ ht, ?_, ?_⟩
        · rw [← hP.height_zero]
          exact P.strictMono_height hP (by linarith [ht.1])
        · rw [← hP.height_one]
          exact P.strictMono_height hP h1
      · rw [hpt hl]
        exact space_mem_openCube hP (by simpa only [hstrL, hstrR] using key)
  · exact fun c q hq => space_mem_openCube hP (T₀.plaque_mem_openCube c q hq)
  · rintro ⟨(r' : Fin (N.loops + N.edges)), b⟩ hb
    induction r' using Fin.addCases with
    | left i => exact absurd hb (not_isFree_loop C i b)
    | right j =>
      obtain ⟨i, hx⟩ := (isFree_resolvedGraph C j b).1 hb
      have hfe := (N.attach_eq_inl _ i).1 hx
      refine ⟨true, ((P.track i 1, (1, 0), colour v, (N.freeEnd i).2)),
        by simp only [if_true]; rw [hB]; exact mem_range_self i, rfl, ?_, ?_⟩
      · simp [upward, resolvedGraph, hfe]
      · simp only [Fin.addCases_right]
        obtain ⟨δ', hδ', hrest⟩ := hP.track_top
        have ht1 : endLevel D (j, b) (edgeTime D j (level b)) = 1 := (htop hx).2 rfl
        have hu1 : intoTime b (edgeTime D j (level b)) < 0 := by
          rw [Fits.edgeTime_level, intoTime_intoTime,
            show startTime D (j, b) = collarTime (D.away (j, b)) by unfold startTime; rw [hx]]
          exact collarTime_neg (h.away_neg hx)
        have hc : Continuous fun σ => endLevel D (j, b) (edgeTime D j σ) := by
          unfold endLevel intoTime edgeTime; fun_prop
        have hci : Continuous fun σ => intoTime b (edgeTime D j σ) := by
          unfold intoTime edgeTime; fun_prop
        have hev : ∀ᶠ σ in 𝓝 (level b), P.movedEdge D η C j σ =
            ((P.track i 1).1, (P.track i 1).2, P.height (endLevel D (j, b) (edgeTime D j σ))) ∧
            P.movedFraming D η C j σ = (1, 0, 0) := by
          filter_upwards [hci.continuousAt.eventually (eventually_lt_nhds hu1),
            hc.continuousAt.eventually (eventually_gt_nhds
              (show max (1 - δ') (7 / 10) < endLevel D (j, b) (edgeTime D j (level b)) by
                rw [ht1]; exact max_lt (by linarith) (by norm_num)))] with σ hσ hσ'
          obtain ⟨ht2, ht3⟩ := max_lt_iff.1 hσ'
          obtain ⟨e1, e2⟩ := movedEdge_collar h hP hx hσ.le
          refine ⟨by rw [e1, hrest i _ ht2.le], ?_⟩
          have hS : smoothStep (6 / 10) (7 / 10) (endLevel D (j, b) (edgeTime D j σ)) = 1 :=
            smoothStep_of_ge (by norm_num) ht3.le
          simp only [endLevel] at hS e2 ⊢
          rw [e2, hS, collarFraming, hS]
          simp
        obtain ⟨e1, e2⟩ := hev.self_of_nhds
        refine ⟨?_, e2, (hev.filter_mono nhdsWithin_le_nhds).mono fun σ hσ => ?_⟩
        · beta_reduce
          rw [e1, ht1, hP.height_one]
          rfl
        · beta_reduce
          rw [hσ.1, hσ.2, e2]
          exact ⟨rfl, rfl, rfl⟩

end Placement

end Skein.SLnCounit

end
