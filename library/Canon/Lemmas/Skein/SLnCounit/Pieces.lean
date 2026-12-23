/-
The pieces of a fitting drawing.
-/
import Canon.Lemmas.Skein.SLnCounit.Fits

/-!
# The pieces of a fitting drawing

The pieces at the ends of a fitting drawing are regular framed curves, the legs in one ball are
disjoint and meet their coupon only in their first points, and the resolved edges are smooth,
regular and embedded.

## Main results

* `Skein.SLnCounit.Fits.resolvedEdge_injective`: the resolved edges are embedded and disjoint.
* `Skein.SLnCounit.Fits.resolvedEdge_ne_plaque`: they meet coupons only at their legs.
-/

open Set RibbonGraphB Metric
open scoped ContDiff Topology

noncomputable section

namespace Skein.SLnCounit

variable {n : ℕ} [NeZero n] {N : Net n} {D : Drawing N} {C : Choice N} {η δ : ℝ}
  {r : Fin N.vertices → ℝ}

omit [NeZero n] in
/-- Frames are linear in the coordinates. -/
theorem chartPoint_linear (a ν : ℝ × ℝ × ℝ) (s t : ℝ) (y z : ℝ × ℝ × ℝ) :
    chartPoint 0 a ν (s • y + t • z) = s • chartPoint 0 a ν y + t • chartPoint 0 a ν z := by
  simp only [chartPoint, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  module

omit [NeZero n] in
/-- The velocity of a curve in a frame. -/
theorem hasDerivAt_chartPoint {f : ℝ → ℝ × ℝ × ℝ} {d : ℝ × ℝ × ℝ} {u : ℝ}
    (hf : HasDerivAt f d u) (p a ν : ℝ × ℝ × ℝ) :
    HasDerivAt (fun t => chartPoint p a ν (f t)) (chartPoint 0 a ν d) u := by
  have h1 : HasDerivAt (fun t => (f t).1) d.1 u :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt u hf
  have h2 : HasDerivAt (fun t => (f t).2.1) d.2.1 u :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
      |>.comp_hasDerivAt u hf
  have h3 : HasDerivAt (fun t => (f t).2.2) d.2.2 u :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
      |>.comp_hasDerivAt u hf
  exact ((((h1.smul_const (cross a ν)).const_add p).add (h2.smul_const a)).add
    (h3.smul_const ν)).congr_deriv (by simp [chartPoint])

namespace Fits

variable (h : Fits D C η δ r)
include h

/-- The pieces are smooth. -/
theorem contDiff_endPiece (x : Fin N.edges × Bool) :
    ContDiff ℝ ∞ (endPiece D C η x) ∧ ContDiff ℝ ∞ (endPieceFraming D x) := by
  have hS := isSmoothFamilyAt_const (E := ℝ) h.good.toIsSmooth C 0
  refine ⟨contDiff_iff_contDiffAt.2 fun u => ?_, contDiff_iff_contDiffAt.2 fun u => ?_⟩
  · exact (hS.endPiece h.adapted (η := fun _ => η) contDiffAt_const h.pos.ne' x u).comp u
      (contDiffAt_const.prodMk contDiffAt_id)
  · exact (hS.endPieceFraming x u).comp u (contDiffAt_const.prodMk contDiffAt_id)

/-- The resolved edges are smooth. -/
theorem contDiff_resolvedEdge (j : Fin N.edges) :
    ContDiff ℝ ∞ (resolvedEdge D C η j) ∧ ContDiff ℝ ∞ (resolvedFraming D η j) := by
  have hb : ∀ b, ContDiff ℝ ∞ (intoTime b) := fun b => by unfold intoTime; fun_prop
  refine ⟨contDiff_iff_contDiffAt.2 fun s => ?_, contDiff_iff_contDiffAt.2 fun s => ?_⟩ <;>
    rcases h.resolvedEdge_eventually j s with ⟨b, -, hev⟩ | ⟨-, hev⟩
  · exact ((h.contDiff_endPiece (j, b)).1.comp (hb b)).contDiffAt.congr_of_eventuallyEq
      (hev.mono fun _ e => e.1)
  · exact (h.good.edge_contDiff j).contDiffAt.congr_of_eventuallyEq (hev.mono fun _ e => e.1)
  · exact ((h.contDiff_endPiece (j, b)).2.comp (hb b)).contDiffAt.congr_of_eventuallyEq
      (hev.mono fun _ e => e.2)
  · exact (h.good.edgeFraming_contDiff j).contDiffAt.congr_of_eventuallyEq
      (hev.mono fun _ e => e.2)

/-- A point of a piece at a vertex, in the frame of the vertex. -/
theorem endPiece_vertex {x : Fin N.edges × Bool} {v : Fin N.vertices}
    (hx : N.attach x = .inr v) (u : ℝ) :
    endPiece D C η x u = chartPoint (vertexPos D v) (C.up v) (vertexFrame D v)
      (spiderPoint η (C.slope v x hx) (C.angle x) (legSpeed D C v x) (legLift D C v x) u) := by
  obtain ⟨e1, e2⟩ := pos_eq_vertexPos h.good.placed hx
  rw [endPiece_of_inr D C η hx, e1, e2]

/-- The frame at a vertex is a frame. -/
theorem cross_vertex_ne_zero (v : Fin N.vertices) : cross (C.up v) (vertexFrame D v) ≠ 0 :=
  h.adapted.cross_ne_zero _ v (N.legEquiv v 0).2

/-- **The pieces are regular.** -/
theorem piece_independent (x : Fin N.edges × Bool) {u : ℝ}
    (hu : ∀ v, N.attach x = .inr v → 0 ≤ u) :
    LinearIndependent ℝ ![deriv (endPiece D C η x) u, endPieceFraming D x u] := by
  have hd : HasDerivAt (endPiece D C η x) (deriv (endPiece D C η x) u) u :=
    ((h.contDiff_endPiece x).1.differentiable (by simp) u).hasDerivAt
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  cases hx : N.attach x with
  | inl i =>
    have hf : endPieceFraming D x u = _ := endPieceFraming_of_inl D hx u
    have hlev : (deriv (endPiece D C η x) u).2.2 = (D.away x).2.2 :=
      collarPoint_deriv_level (d := deriv (endPiece D C η x) u)
        (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t =>
          (endPiece_of_inl D C η hx t).symm))
    have h3 : _ = _ := congrArg (fun z => z.2.2) hab
    rw [hf] at h3 hab
    simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_zero, smul_eq_mul, hlev, collarFraming,
      mul_zero, add_zero] at h3
    obtain rfl : a = 0 := (mul_eq_zero.1 h3).resolve_right (h.away_neg hx).ne
    obtain ⟨r', hr', er⟩ := h.good.placed.end_framing i
    rw [(N.attach_eq_inl x i).1 hx] at er
    have h1 : _ = _ := congrArg Prod.fst hab
    simp only [zero_smul, zero_add, Prod.smul_fst, Prod.fst_zero, smul_eq_mul] at h1
    exact ⟨rfl, (mul_eq_zero.1 h1).resolve_right
      (collarFraming_pos (w := D.away x) (by rw [er]; exact hr') u).ne'⟩
  | inr v =>
    have hsp : HasDerivAt (spiderPoint η (C.slope v x hx) (C.angle x) (legSpeed D C v x)
        (legLift D C v x)) (deriv (spiderPoint η (C.slope v x hx) (C.angle x)
          (legSpeed D C v x) (legLift D C v x)) u) u := by
      refine (ContDiffAt.differentiableAt (n := ∞) ?_ (by simp)).hasDerivAt
      exact contDiffAt_spiderPoint contDiffAt_const contDiffAt_const contDiffAt_const
        contDiffAt_const contDiffAt_id h.pos.ne'
    set d := deriv (spiderPoint η (C.slope v x hx) (C.angle x) (legSpeed D C v x)
      (legLift D C v x)) u
    have e := hd.unique ((hasDerivAt_chartPoint hsp (vertexPos D v) (C.up v)
      (vertexFrame D v)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t =>
        h.endPiece_vertex hx t))
    have ef : endPieceFraming D x u = chartPoint 0 (C.up v) (vertexFrame D v) (0, 0, 1) := by
      rw [endPieceFraming_of_inr D hx, (pos_eq_vertexPos h.good.placed hx).2]
      simp [chartPoint]
    rw [e, ef, ← chartPoint_linear] at hab
    have e0 : chartPoint 0 (C.up v) (vertexFrame D v) 0 = 0 := by simp [chartPoint]
    have h0 := chartPoint_injective (h.cross_vertex_ne_zero v) 0 (hab.trans e0.symm)
    have h1 : a * d.1 = 0 := by simpa using congrArg Prod.fst h0
    have h2 : a * d.2.1 = 0 := by simpa using congrArg (fun z => z.2.1) h0
    have h3 : a * d.2.2 + b = 0 := by simpa using congrArg (fun z => z.2.2) h0
    have hne := radial_deriv_spiderPoint_pos (h.scale.2 x v hx) (spiderSlope_mem _ _) (hu v hx) hsp
    obtain rfl : a = 0 := hne.elim (fun hn => (mul_eq_zero.1 h1).resolve_right hn)
      fun hn => (mul_eq_zero.1 h2).resolve_right hn
    exact ⟨rfl, by simpa using h3⟩

/-- Legs at one vertex are disjoint. -/
theorem leg_injective {x y : Fin N.edges × Bool} {v : Fin N.vertices} (hx : N.attach x = .inr v)
    (hy : N.attach y = .inr v) {u u' : ℝ} (hu : 0 ≤ u) (hu' : 0 ≤ u')
    (he : endPiece D C η x u = endPiece D C η y u') : x = y ∧ u = u' := by
  rw [h.endPiece_vertex hx, h.endPiece_vertex hy] at he
  have he := chartPoint_injective (h.cross_vertex_ne_zero v) _ he
  by_cases hxy : x = y
  · subst hxy
    exact ⟨rfl, (strictMono_spiderRadius (h.scale.2 x v hx) (spiderSlope_mem _ _)).injective
      (eq_of_spiderPoint_eq (h.scale.2 x v hx) (h.scale.2 x v hy) (spiderSlope_mem _ _)
        (spiderSlope_mem _ _) hu hu' he).1⟩
  · exfalso
    obtain ⟨hne, hwin⟩ := h.adapted.window x y v hx hy hxy
    have key : ∀ (x y : Fin N.edges × Bool) (hx : N.attach x = .inr v) (hy : N.attach y = .inr v),
        C.angle x ≠ C.angle y → ¬ C.slope v y hy ≤ C.slope v x hx → C.angle x < C.angle y := by
      intro x y hx hy hne hs
      have hk : (C.legOrder v).symm ⟨x, hx⟩ ≤ (C.legOrder v).symm ⟨y, hy⟩ :=
        le_of_not_ge fun hk => hs ((strictMono_spiderSlope n).monotone hk)
      have := C.monotone_angle_legOrder v hk
      simp only [Equiv.apply_symm_apply] at this
      exact lt_of_le_of_ne this hne
    have hslope : C.slope v x hx ≠ C.slope v y hy := fun e => hxy (congrArg Subtype.val
      ((C.legOrder v).symm.injective ((strictMono_spiderSlope n).injective e)))
    obtain ⟨hl, hr⟩ := abs_lt.1 hwin
    rcases hslope.lt_or_gt with hs | hs
    · exact (eq_of_spiderPoint_eq (h.scale.2 x v hx) (h.scale.2 y v hy) (spiderSlope_mem _ _)
        (spiderSlope_mem _ _) hu hu' he).2
        ⟨hs, key x y hx hy hne (not_le.2 hs), by linarith⟩
    · exact (eq_of_spiderPoint_eq (h.scale.2 y v hy) (h.scale.2 x v hx) (spiderSlope_mem _ _)
        (spiderSlope_mem _ _) hu' hu he.symm).2
        ⟨hs, key y x hy hx hne.symm (not_le.2 hs), by linarith⟩

/-- A leg meets the coupon of its vertex only in its first point. -/
theorem leg_plaque {x : Fin N.edges × Bool} {v : Fin N.vertices} (hx : N.attach x = .inr v)
    {u : ℝ} (hu : 0 ≤ u) {q : ℝ × ℝ} (hq : q ∈ unitSquare)
    (he : endPiece D C η x u = resolvedPlaque D C η v q) : u = 0 ∧ q.2 = 0 := by
  rw [h.endPiece_vertex hx] at he
  exact eq_zero_of_spiderPoint_mem (h.scale.2 x v hx) (spiderSlope_mem _ _) hu hq.1 hq.2
    (chartPoint_injective (h.cross_vertex_ne_zero v) _ he)

/-- A point of an edge in a ball is on a leg there, past the size. -/
theorem edge_in_ball {j : Fin N.edges} {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hfar : ∀ b v, N.attach (j, b) = .inr v → η ≤ intoTime b s) {v : Fin N.vertices}
    (hb : D.edge j s ∈ closedBall (vertexPos D v) (r v)) :
    ∃ e, N.attach (j, e) = .inr v ∧ η ≤ intoTime e s ∧
      D.edge j s = endPiece D C η (j, e) (intoTime e s) := by
  obtain ⟨e, he, hd⟩ := h.ball_edge v j s (Ioo_subset_Icc_self hs) hb
  have hd' : intoTime e s ≤ δ := by
    have := abs_le.1 hd
    cases e <;> simp [intoTime, endTime, outward] at this ⊢ <;> linarith
  refine ⟨e, he, hfar e v he, ?_⟩
  rw [h.endPiece_eq_edge (hfar e v he) hd']
  simp

/-- **The resolved edges are embedded and disjoint.** -/
theorem resolvedEdge_injective {j j' : Fin N.edges} {s s' : ℝ}
    (hs : s ∈ Icc (startTime D (j, false)) (1 - startTime D (j, true)))
    (hs' : s' ∈ Icc (startTime D (j', false)) (1 - startTime D (j', true)))
    (he : resolvedEdge D C η j s = resolvedEdge D C η j' s') : j = j' ∧ s = s' := by
  have fin : ∀ {b b' : Bool}, ((j, b) : Fin N.edges × Bool) = (j', b') →
      intoTime b s = intoTime b' s' → j = j' ∧ s = s' := by
    intro b b' hb hu
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hb
    exact ⟨rfl, by simpa using congrArg (intoTime b) hu⟩
  rcases h.edge_cases j hs with ⟨b, i, hx, hu, e, l⟩ | ⟨b, v, hx, hu, e, hm⟩ | ⟨h01, hf, e, l⟩ <;>
    rcases h.edge_cases j' hs' with
      ⟨b', i', hx', hu', e', l'⟩ | ⟨b', v', hx', hu', e', hm'⟩ | ⟨h01', hf', e', l'⟩
  · rw [e, e', endPiece_of_inl D C η hx, endPiece_of_inl D C η hx'] at he
    by_cases hii : i = i'
    · subst hii
      have hxx : ((j, b) : Fin N.edges × Bool) = (j', b') :=
        ((N.attach_eq_inl _ i).1 hx).symm.trans ((N.attach_eq_inl _ i).1 hx')
      have h3 : _ = _ := congrArg (fun z => z.2.2) he
      simp only [collarPoint, ← hxx, add_right_inj] at h3
      exact fin hxx (mul_right_cancel₀ (h.away_neg hx).ne h3)
    · refine absurd he (collarPoint_ne h.pos hu.2 hu'.2
        ((strictMono_slot _).injective.ne hii) ?_)
      have := h.collar_gap i i' hii
      rwa [(N.attach_eq_inl _ i).1 hx, (N.attach_eq_inl _ i').1 hx'] at this
  · rw [he] at l
    linarith [(h.ball_subset v' _ hm').2]
  · rw [he] at l
    linarith
  · rw [← he] at l'
    linarith [(h.ball_subset v _ hm).2]
  · by_cases hvv : v = v'
    · subst hvv
      obtain ⟨hxx, huu⟩ := h.leg_injective hx hx' hu.1 hu'.1 (e ▸ e' ▸ he)
      exact fin hxx huu
    · rw [he] at hm
      exact absurd hm' (disjoint_left.1 (h.ball_disjoint v v' hvv) hm)
  · rw [he, e'] at hm
    obtain ⟨e'', hx'', hu'', ee⟩ := h.edge_in_ball h01' hf' hm
    obtain ⟨hxx, huu⟩ := h.leg_injective hx hx'' hu.1 (h.pos.le.trans hu'')
      (e.symm.trans (he.trans (e'.trans ee)))
    exact fin hxx huu
  · rw [he] at l
    linarith
  · rw [← he, e] at hm'
    obtain ⟨e'', hx'', hu'', ee⟩ := h.edge_in_ball h01 hf hm'
    obtain ⟨hxx, huu⟩ := h.leg_injective hx'' hx' (h.pos.le.trans hu'') hu'.1
      (ee.symm.trans (e.symm.trans (he.trans e')))
    exact fin hxx huu
  · rcases h.good.embedded.edge_injective j j' s (Ioo_subset_Icc_self h01) s'
      (Ioo_subset_Icc_self h01') (e.symm.trans (he.trans e')) with hjs | ⟨a, a', v, ha, -⟩
    · exact hjs
    · cases a <;> simp [endTime] at ha <;> linarith [h01.1, h01.2]

/-- **The resolved edges meet the coupons only at their legs.** -/
theorem resolvedEdge_ne_plaque {j : Fin N.edges} {s : ℝ}
    (hs : s ∈ Icc (startTime D (j, false)) (1 - startTime D (j, true))) {v : Fin N.vertices}
    {q : ℝ × ℝ} (hq : q ∈ unitSquare)
    (he : resolvedEdge D C η j s = resolvedPlaque D C η v q) :
    ∃ b, N.attach (j, b) = .inr v ∧ s = endTime b ∧ q.2 = 0 := by
  have hball := h.plaque_mem v q hq
  rw [← he] at hball
  rcases h.edge_cases j hs with ⟨b, i, hx, hu, e, l⟩ | ⟨b, w, hx, hu, e, hm⟩ | ⟨h01, hf, e, l⟩
  · linarith [(h.ball_subset v _ hball).2]
  · obtain rfl : w = v := by
      by_contra hwv
      exact disjoint_left.1 (h.ball_disjoint w v hwv) hm hball
    obtain ⟨h0, hq2⟩ := h.leg_plaque hx hu.1 hq (e.symm.trans he)
    refine ⟨b, hx, ?_, hq2⟩
    have := congrArg (intoTime b) h0
    rw [intoTime_intoTime] at this
    cases b <;> simpa [intoTime, endTime, outward] using this
  · rw [e] at hball
    obtain ⟨b, hx, hu, ee⟩ := h.edge_in_ball h01 hf hball
    linarith [(h.leg_plaque hx (h.pos.le.trans hu) hq (ee.symm.trans (e.symm.trans he))).1, h.pos]

end Fits

end Skein.SLnCounit

end
