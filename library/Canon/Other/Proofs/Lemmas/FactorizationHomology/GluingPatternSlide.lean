import Canon.Other.Proofs.FactorizationHomology.BoundaryAction
import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternJoinShadow
import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternPath
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.Subfamily

/-!
# The slide of two discs at the marked interval in shadows

Beside upright discs above the real axis and left of the marked disc, the motion of the two halves
of the marked disc, followed by the deformations to appended marked points, stays in the upper half
plane with framings pointing right and never takes the left half straight below the right one or to
its right. So it is homotopic to the straight path between its ends, and these have one order.

## Main definitions

* `Canon.GluingPattern.IsUpright`: discs whose real radii run to the right.
* `Canon.GluingPattern.slidePath`: the motion followed by the deformations.

## Main results

* `Canon.GluingPattern.order_slidePath_ends`: its ends have one order.
* `Canon.GluingPattern.slidePath_homotopic_straightPath`: it is homotopic to the straight path.
-/

open Set Topology Filter Complex
open scoped unitInterval Real

noncomputable section

namespace Canon

/-- A property holds along a composite path when it holds along both parts. -/
theorem forall_path_trans {X : Type*} [TopologicalSpace X] {a b c : X} {Q : X → Prop}
    (p : Path a b) (q : Path b c) (hp : ∀ t, Q (p t)) (hq : ∀ t, Q (q t)) (t : I) :
    Q (p.trans q t) := by
  rw [Path.trans_apply]
  split_ifs
  exacts [hp _, hq _]

namespace GluingPattern

variable {n : ℕ} (P : GluingPattern n) {r : ℕ}

/-- In the developed coordinate the push lifts and keeps real parts. -/
theorem re_develop_pushBy (t : I) (x : P.Surface) :
    (P.develop (P.markedPush.pushBy (t, x))).re = (P.develop x).re := by
  rcases P.exists_discMap_or_bandMap x with ⟨z, rfl⟩ | ⟨i, w, rfl⟩
  · show (pushPlane n t z).re = _
    simp [pushPlane_apply]
  · rfl

/-- Discs are upright when along each positive real radius the developed real part is greater
than at the centre. -/
def IsUpright (e : DiscEmbeddings P.orientation r) : Prop :=
  ∀ i (z : PlaneDisc), (z : ℂ).im = 0 → 0 < (z : ℂ).re →
    (P.develop (e.centres i)).re < (P.develop (e.1 (i, z))).re

/-- Upright discs are framed to the right. -/
theorem re_framing_pos {e : DiscEmbeddings P.orientation r} (he : P.IsUpright e) (i : Fin r) :
    0 < ((P.shadow r e).framing i).re := by
  have hl := P.chordLength_pos (f := fun w => e.1 (i, w))
    (e.1.continuous.comp (Continuous.prodMk_right i))
  rw [shadow_framing, sub_re]
  exact sub_pos.2 (he i (P.familyChordEnd e i) (by simp [familyChordEnd, chordEnd])
    (by simpa [familyChordEnd, chordEnd] using hl))

variable {P} in
theorem IsUpright.pushStage {e : DiscEmbeddings P.orientation r} (he : P.IsUpright e) (t : I) :
    P.IsUpright (P.markedPush.pushStage t e) := fun i z h₁ h₂ => by
  show (P.develop (P.markedPush.pushBy (t, _))).re < (P.develop (P.markedPush.pushBy (t, _))).re
  rw [re_develop_pushBy, re_develop_pushBy]
  exact he i z h₁ h₂

theorem develop_markedDisc (z : PlaneDisc) :
    P.develop (P.markedPush.disc.1 (0, z)) = 4 * n + 3 + Complex.I + 1 / 2 * (z : ℂ) :=
  rfl

theorem position_markedDisc (z : PlaneDisc) :
    P.position (P.markedPush.disc.1 (0, z)) = 4 * n + 3 + Complex.I + 1 / 2 * (z : ℂ) :=
  rfl

theorem isUpright_markedEmbedding : P.IsUpright P.markedEmbedding := fun i z h₁ h₂ => by
  obtain rfl := Fin.eq_zero i
  show (P.develop (P.markedPush.disc.1 _)).re < (P.develop (P.markedPush.disc.1 _)).re
  rw [develop_markedDisc, develop_markedDisc]
  simp [planeDiscCentre]
  linarith

variable {P} in
theorem IsUpright.join {e : DiscEmbeddings P.orientation r} (he : P.IsUpright e) :
    P.IsUpright (P.markedPush.join r e) :=
  Fin.cases (fun z => P.isUpright_markedEmbedding 0 z) fun i z => he.pushStage 1 i z

/-- Positions of a slide beside fixed positions left of the marked disc: the first point is right
of these, and neither right of the second nor straight below it. -/
structure IsSlide (n : ℕ) (d : Fin r → ℂ) (z : Fin (r + 2) → ℂ) : Prop where
  /-- All but two points are fixed. -/
  rest : ∀ i, z i.succ.succ = d i
  /-- The first point is right of all places. -/
  right : 4 * n < (z 0).re
  /-- It is not right of the second. -/
  le : (z 0).re ≤ (z (Fin.succ 0)).re
  /-- It is not straight below it. -/
  above : (z 0).re = (z (Fin.succ 0)).re → (z (Fin.succ 0)).im < (z 0).im

theorem IsSlide.lineMapPoint {d : Fin r → ℂ} {z z' : Fin (r + 2) → ℂ} (h : IsSlide n d z)
    (h' : IsSlide n d z') (s : I) :
    IsSlide n d fun i => GluingPattern.lineMapPoint (z i) (z' i) s := by
  obtain ⟨h₀, h₁⟩ := s.2
  rcases h₀.eq_or_lt with e | e
  · simpa [GluingPattern.lineMapPoint, ← e] using h
  rcases h₁.eq_or_lt with e₁ | e₁
  · simpa [GluingPattern.lineMapPoint, e₁] using h'
  have t : 0 < 1 - (s : ℝ) := sub_pos.2 e₁
  refine ⟨fun i => ?_, ?_, ?_, fun he => ?_⟩
  · simp only [GluingPattern.lineMapPoint, h.rest, h'.rest]
    push_cast
    ring
  all_goals simp only [GluingPattern.lineMapPoint, add_re, add_im, re_ofReal_mul,
    im_ofReal_mul] at *
  · nlinarith [h.right, h'.right]
  · nlinarith [h.le, h'.le]
  · have a : (z 0).re = (z (Fin.succ 0)).re := by nlinarith [h.le, h'.le]
    have b : (z' 0).re = (z' (Fin.succ 0)).re := by nlinarith [h.le, h'.le]
    nlinarith [h.above a, h'.above b]

theorem IsSlide.injective {d : Fin r → ℂ} (hd : Function.Injective d)
    (hn : ∀ i, (d i).re ≤ 4 * n) {z : Fin (r + 2) → ℂ} (h : IsSlide n d z) :
    Function.Injective z := by
  have hr : ∀ i : Fin r, z i.succ.succ ≠ z 0 ∧ z i.succ.succ ≠ z (Fin.succ 0) := fun i =>
    ⟨fun e => by linarith [congrArg Complex.re e, h.right, congrArg Complex.re (h.rest i), hn i],
      fun e => by
        linarith [congrArg Complex.re e, h.right, h.le, congrArg Complex.re (h.rest i), hn i]⟩
  have h01 : z 0 ≠ z (Fin.succ 0) := fun e =>
    (h.above (congrArg Complex.re e)).ne (congrArg Complex.im e).symm
  intro i j e
  revert i
  refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_) <;> revert j <;>
    refine Fin.cases ?_ (Fin.cases ?_ fun j => ?_) <;> intro e
  all_goals first
    | rfl
    | exact absurd e h01
    | exact absurd e.symm h01
    | exact absurd e (hr _).1
    | exact absurd e.symm (hr _).1
    | exact absurd e (hr _).2
    | exact absurd e.symm (hr _).2
    | (refine congrArg (fun k : Fin r => k.succ.succ) (hd ?_)
       rw [← h.rest, ← h.rest]
       exact e)

/-- A stage of the slide: in the half plane, framed to the right, positions as in `IsSlide`. -/
def IsSlideStage (d : Fin r → ℂ) (c : P.PointFamily (r + 2)) : Prop :=
  P.InHalfPlane c ∧ (∀ i, 0 < (c.framing i).re) ∧ IsSlide n d fun i => P.position (c.point i)

variable {P} in
theorem IsSlideStage.mem_slitPlane {d : Fin r → ℂ} {c : P.PointFamily (r + 2)}
    (h : P.IsSlideStage d c) (i : Fin (r + 2)) : c.framing i ∈ slitPlane :=
  .inl (h.2.1 i)

variable {P} in
/-- Two stages of the slide in which the first point is strictly left have one order. -/
theorem IsSlideStage.order_eq {d : Fin r → ℂ} (hn : ∀ i, (d i).re ≤ 4 * n)
    {c c' : P.PointFamily (r + 2)} (h : P.IsSlideStage d c) (h' : P.IsSlideStage d c')
    (hc : (P.position (c.point 0)).re < (P.position (c.point (Fin.succ 0))).re)
    (hc' : (P.position (c'.point 0)).re < (P.position (c'.point (Fin.succ 0))).re) :
    P.order c' = P.order c := by
  obtain ⟨-, -, hz⟩ := h
  obtain ⟨-, -, hz'⟩ := h'
  have a := hz.right
  have a' := hz'.right
  refine P.order_eq_order fun i j => ?_
  have e : ∀ i : Fin r, P.position (c.point i.succ.succ) = d i := hz.rest
  have e' : ∀ i : Fin r, P.position (c'.point i.succ.succ) = d i := hz'.rest
  simp only [key, lexKey_lt_lexKey]
  revert i
  refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_) <;> revert j <;>
    refine Fin.cases ?_ (Fin.cases ?_ fun j => ?_) <;> intro hij
  · simp at hij
  · exact .inl hc'
  · rw [e] at hij
    rcases hij with hij | ⟨hij, -⟩ <;> linarith [hn j]
  · rcases hij with hij | ⟨hij, -⟩ <;> linarith
  · simp at hij
  · rw [e] at hij
    rcases hij with hij | ⟨hij, -⟩ <;> linarith [hn j]
  · rw [e']
    exact .inl (by linarith [hn i])
  · rw [e']
    exact .inl (by linarith [hn i])
  · rw [e', e']
    rwa [e, e] at hij

/-- The motion at the marked interval, followed by the deformations to appended marked points. -/
def slidePath (e : DiscEmbeddings P.orientation r) :
    Path (P.shadow (r + 2) ((DiscConfiguration.pair r).precomp (P.markedPush.join r e)))
      (P.subfamily (swapFirst r) (swapFirst r).injective
          (P.appendLast (r + 1) (P.appendLast r (P.shadow r e)))) :=
  (((P.markedInterval.motionAt e).map (P.shadow (r + 2)).continuous).cast rfl
    (P.shadow_relabel_precomp _ _).symm).trans
    ((((P.joinShadow (r + 1)).evalAt (P.markedPush.join r e)).trans
      (((P.joinShadow r).evalAt e).map (P.appendLast (r + 1)).continuous)).map
        (P.subfamily (swapFirst r) (swapFirst r).injective).continuous)

theorem position_push_of_le (t : I) {x : P.Surface} (h : (P.position x).re ≤ 4 * n) :
    P.position (P.markedPush.pushBy (t, x)) = P.position x := by
  rw [position_pushBy, pushPlane_apply, max_eq_left (sub_nonpos.2 h)]
  simp

theorem re_position_push (t : I) (x : P.Surface) :
    (P.position (P.markedPush.pushBy (t, x))).re = (P.position x).re := by
  simp [position_pushBy, pushPlane_apply]

theorem im_position_le_push (t : I) (x : P.Surface) :
    (P.position x).im ≤ (P.position (P.markedPush.pushBy (t, x))).im := by
  simp [position_pushBy, pushPlane_apply, mul_nonneg t.2.1 (le_max_left (0 : ℝ) _)]

variable {e : DiscEmbeddings P.orientation r} (he : P.IsUpright e)
  (hre : ∀ i, (P.position (e.centres i)).re ≤ 4 * n) (him : ∀ i, 0 < (P.position (e.centres i)).im)

include he hre him in
theorem isSlideStage_halfPushStage (t : I) :
    P.IsSlideStage (fun i => P.position (e.centres i))
      (P.shadow (r + 2) (P.markedInterval.halfPushStage t e)) := by
  let a : PlaneDisc := ⟨-1 / 2 + 1 / 2 * (planeDiscCentre : ℂ), by
    simp [planeDiscCentre]; norm_num⟩
  have p0 : P.position ((P.markedInterval.halfPushStage t e).centres 0) =
      P.position (P.markedPush.pushBy (t, P.markedPush.disc.1 (0, a))) := rfl
  have p1 : P.position ((P.markedInterval.halfPushStage t e).centres (Fin.succ 0)) =
      4 * n + 3 + Complex.I + 1 / 4 := by
    show P.position (P.markedPush.pushBy (0, P.markedPush.disc.1 (0, _))) = _
    rw [P.markedPush.pushBy_zero, position_markedDisc]
    simp [DiscConfiguration.pair, DiscConfiguration.toFun, planeDiscCentre]
    norm_num
  have p2 : ∀ i : Fin r,
      P.position ((P.markedInterval.halfPushStage t e).centres i.succ.succ) =
        P.position (e.centres i) := fun i => by
    have hq : ((DiscConfiguration.pair r).toFun (i.succ.succ, planeDiscCentre)).2 =
        planeDiscCentre :=
      Subtype.ext (by simp [DiscConfiguration.toFun, DiscConfiguration.pair, planeDiscCentre])
    show P.position (P.markedPush.pushBy (t, P.markedPush.pushBy (1,
      e.1 (i, ((DiscConfiguration.pair r).toFun (i.succ.succ, planeDiscCentre)).2)))) = _
    rw [hq, P.position_push_of_le t, P.position_push_of_le 1
      (show (P.position (e.1 (i, planeDiscCentre))).re ≤ 4 * n from hre i)]
    · rfl
    · rw [re_position_push]
      exact hre i
  have r0 : (P.position ((P.markedInterval.halfPushStage t e).centres 0)).re =
      4 * n + 3 - 1 / 4 := by
    rw [p0, re_position_push, position_markedDisc]
    simp [a, planeDiscCentre]
    ring
  have i0 : 1 ≤ (P.position ((P.markedInterval.halfPushStage t e).centres 0)).im := by
    rw [p0]
    refine le_trans ?_ (P.im_position_le_push t _)
    simp [position_markedDisc, a, planeDiscCentre]
  have hup : P.IsUpright (P.markedInterval.halfPushStage t e) := fun i z h₁ h₂ => by
    revert i
    refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_)
    · show (P.develop (P.markedPush.pushBy (t, P.markedPush.disc.1 (0, _)))).re <
        (P.develop (P.markedPush.pushBy (t, P.markedPush.disc.1 (0, _)))).re
      rw [re_develop_pushBy, re_develop_pushBy, develop_markedDisc, develop_markedDisc]
      simp [DiscConfiguration.pair, DiscConfiguration.toFun, planeDiscCentre]
      linarith
    · show (P.develop (P.markedPush.pushBy (0, P.markedPush.disc.1 (0, _)))).re <
        (P.develop (P.markedPush.pushBy (0, P.markedPush.disc.1 (0, _)))).re
      rw [re_develop_pushBy, re_develop_pushBy, develop_markedDisc, develop_markedDisc]
      simp [DiscConfiguration.pair, DiscConfiguration.toFun, planeDiscCentre]
      linarith
    · show (P.develop (P.markedPush.pushBy (t, P.markedPush.pushBy (1, e.1 (i, _))))).re <
        (P.develop (P.markedPush.pushBy (t, P.markedPush.pushBy (1, e.1 (i, _))))).re
      rw [re_develop_pushBy, re_develop_pushBy, re_develop_pushBy, re_develop_pushBy]
      simpa [DiscConfiguration.pair, DiscConfiguration.toFun, planeDiscCentre,
        DiscEmbeddings.centres] using he i z h₁ h₂
  refine ⟨?_, P.re_framing_pos hup, p2, ?_, ?_, ?_⟩
  · refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_)
    · show 0 < (P.position ((P.markedInterval.halfPushStage t e).centres 0)).im
      linarith
    · show 0 < (P.position ((P.markedInterval.halfPushStage t e).centres (Fin.succ 0))).im
      rw [p1]
      simp
    · show 0 < (P.position ((P.markedInterval.halfPushStage t e).centres i.succ.succ)).im
      rw [p2]
      exact him i
  all_goals simp only [PointFamily.point]
  · show 4 * (n : ℝ) < (P.position ((P.markedInterval.halfPushStage t e).centres 0)).re
    rw [r0]; linarith
  · show (P.position ((P.markedInterval.halfPushStage t e).centres 0)).re ≤ _
    rw [r0]
    show _ ≤ (P.position ((P.markedInterval.halfPushStage t e).centres (Fin.succ 0))).re
    rw [p1]; simp; linarith
  · intro h
    exfalso
    have h' : (P.position ((P.markedInterval.halfPushStage t e).centres 0)).re =
        (P.position ((P.markedInterval.halfPushStage t e).centres (Fin.succ 0))).re := h
    rw [r0, p1] at h'
    simp at h'
    linarith

include he hre him in
theorem isSlideStage_growHalves (t : I) :
    P.IsSlideStage (fun i => P.position (e.centres i))
      (P.shadow (r + 2) (((MarkedInterval.growHalves r).config t).precomp
        ((DiscConfiguration.relabel (swapFirst r)).precomp
          (P.markedPush.join (r + 1) (P.markedPush.join r e))))) := by
  let y := ((MarkedInterval.growHalves r).config t).precomp
    ((DiscConfiguration.relabel (swapFirst r)).precomp
      (P.markedPush.join (r + 1) (P.markedPush.join r e)))
  have ht := t.2.1
  have ht' := t.2.2
  have p0 : ∀ z : PlaneDisc, ∃ u : PlaneDisc,
      (u : ℂ) = ((-(1 - (t : ℝ)) / 2 : ℝ) : ℂ) + ((1 + (t : ℝ)) / 2 : ℝ) * z ∧
      y.1 (0, z) = P.markedPush.pushBy (1, P.markedPush.disc.1 (0, u)) := fun z => by
    refine ⟨⟨_, (DiscConfiguration.mem_ball ((MarkedInterval.growHalves r).config t) 0 z)⟩,
      rfl, ?_⟩
    refine congrArg (fun u => P.markedPush.pushBy (1, P.markedPush.disc.1 (0, u))) (Subtype.ext ?_)
    simp [DiscConfiguration.relabel, DiscConfiguration.toFun]
  have p1 : ∀ z : PlaneDisc, ∃ u : PlaneDisc,
      (u : ℂ) = (((1 - (t : ℝ)) / 2 : ℝ) : ℂ) + ((1 + (t : ℝ)) / 2 : ℝ) * z ∧
      y.1 (Fin.succ 0, z) = P.markedPush.disc.1 (0, u) := fun z => by
    refine ⟨⟨_, (DiscConfiguration.mem_ball ((MarkedInterval.growHalves r).config t)
      (Fin.succ 0) z)⟩, rfl, ?_⟩
    refine congrArg (fun u => P.markedPush.disc.1 (0, u)) (Subtype.ext ?_)
    simp [DiscConfiguration.relabel, DiscConfiguration.toFun]
  have p2 : ∀ (i : Fin r) (z : PlaneDisc), y.1 (i.succ.succ, z) =
      P.markedPush.pushBy (1, P.markedPush.pushBy (1, e.1 (i, z))) := fun i z => by
    refine congrArg (fun u => P.markedPush.pushBy (1, P.markedPush.pushBy (1, e.1 (i, u))))
      (Subtype.ext ?_)
    simp [DiscConfiguration.relabel, DiscConfiguration.toFun, MarkedInterval.growHalves]
  obtain ⟨u, hu, q0⟩ := p0 planeDiscCentre
  obtain ⟨v, hv, q1⟩ := p1 planeDiscCentre
  have q2 : ∀ i : Fin r, P.position (y.centres i.succ.succ) = P.position (e.centres i) :=
      fun i => by
    show P.position (y.1 _) = _
    rw [p2, P.position_push_of_le 1] <;>
      rw [P.position_push_of_le 1 (show (P.position (e.1 (i, _))).re ≤ 4 * n from hre i)]
    · rfl
    · exact hre i
  have r0 : (P.position (y.centres 0)).re = 4 * n + 3 - (1 - t) / 4 := by
    show (P.position (y.1 _)).re = _
    rw [q0, re_position_push, position_markedDisc, hu]
    simp [planeDiscCentre]
    ring
  have i0 : (P.position (y.centres 0)).im = 1 + (3 - (1 - (t : ℝ)) / 4) := by
    show (P.position (y.1 _)).im = _
    rw [q0, position_pushBy, position_markedDisc, hu]
    simp [planeDiscCentre, pushPlane_apply]
    rw [max_eq_right (by linarith)]
    ring
  have z1 : P.position (y.centres (Fin.succ 0)) =
      4 * n + 3 + Complex.I + (((1 - (t : ℝ)) / 4 : ℝ) : ℂ) := by
    show P.position (y.1 _) = _
    rw [q1, position_markedDisc, hv]
    simp [planeDiscCentre]
    ring
  have hup : P.IsUpright y := fun i z h₁ h₂ => by
    revert i
    refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_)
    · obtain ⟨u', hu', q0'⟩ := p0 z
      show (P.develop (y.1 _)).re < _
      rw [q0, q0', re_develop_pushBy, re_develop_pushBy, develop_markedDisc, develop_markedDisc,
        hu, hu']
      simp [planeDiscCentre]
      nlinarith
    · obtain ⟨v', hv', q1'⟩ := p1 z
      show (P.develop (y.1 _)).re < _
      rw [q1, q1', develop_markedDisc, develop_markedDisc, hv, hv']
      simp [planeDiscCentre]
      nlinarith
    · show (P.develop (y.1 _)).re < _
      rw [p2, p2, re_develop_pushBy, re_develop_pushBy, re_develop_pushBy, re_develop_pushBy]
      exact he i z h₁ h₂
  refine ⟨?_, P.re_framing_pos hup, q2, ?_, ?_, ?_⟩
  · refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_)
    · show 0 < (P.position (y.centres 0)).im
      linarith
    · show 0 < (P.position (y.centres (Fin.succ 0))).im
      rw [z1]
      simp
    · show 0 < (P.position (y.centres i.succ.succ)).im
      rw [q2]
      exact him i
  · show 4 * (n : ℝ) < (P.position (y.centres 0)).re
    linarith
  · show (P.position (y.centres 0)).re ≤ (P.position (y.centres (Fin.succ 0))).re
    rw [r0, z1]
    simp
    linarith
  · intro _
    show (P.position (y.centres (Fin.succ 0))).im < (P.position (y.centres 0)).im
    rw [i0, z1]
    simp
    linarith

theorem squeezeBy_markedPoint_bounds (s : I) :
    4 * (n : ℝ) < (P.position (P.squeezeBy (s, P.markedPoint.1))).re ∧
      (P.position (P.squeezeBy (s, P.markedPoint.1))).re ≤ 4 * n + 3 ∧
      (P.position (P.squeezeBy (s, P.markedPoint.1))).im = 1 := by
  rw [position_squeezeBy, position_markedPoint]
  have h := strictMono_squeezeRight (4 * n + 1) s.2.1 s.2.2
    (show (4 * n + 1 : ℝ) < 4 * n + 3 by linarith)
  rw [squeezeRight_of_le _ le_rfl] at h
  have h' := squeezeRight_le (4 * n + 1) (4 * n + 3 : ℝ) s.2.1
  simp [squeezePlane]
  constructor <;> linarith

theorem position_squeezeBy_push_marked (s t : I) :
    4 * (n : ℝ) < (P.position (P.squeezeBy (s, P.markedPush.pushBy (t, P.markedPoint.1)))).re ∧
      (P.position (P.squeezeBy (s, P.markedPush.pushBy (t, P.markedPoint.1)))).re ≤ 4 * n + 3 ∧
      (P.position (P.squeezeBy (s, P.markedPush.pushBy (t, P.markedPoint.1)))).im =
        1 + 3 * t := by
  obtain ⟨a, b, -⟩ := P.squeezeBy_markedPoint_bounds s
  simp only [position_squeezeBy, squeezePlane, re_position_push] at a b ⊢
  refine ⟨a, b, ?_⟩
  rw [position_pushBy, position_markedPoint, pushPlane_apply]
  simp
  ring

include he hre him in
theorem isSlideStage_joinShadow (t : I) :
    P.IsSlideStage (fun i => P.position (e.centres i))
      (P.subfamily (swapFirst r) (swapFirst r).injective
          ((((P.joinShadow (r + 1)).evalAt (P.markedPush.join r e)).trans
        (((P.joinShadow r).evalAt e).map (P.appendLast (r + 1)).continuous)) t)) := by
  have fixed : ∀ (s : I) {x : P.Surface}, (P.position x).re ≤ 4 * n →
      P.position (P.squeezeBy (s, x)) = P.position x := fun s x h => by
    rw [position_squeezeBy, squeezePlane_of_le _ (by linarith)]
  have rest : ∀ (s t : I) (i : Fin r),
      P.position (P.squeezeBy (s, (P.shadowPushed r (t, e)).point i)) =
        P.position (e.centres i) := fun s t i => by
    rw [shadowPushed_point, fixed, P.position_push_of_le t (hre i)]
    rw [P.position_push_of_le t (hre i)]
    exact hre i
  -- a stage from its three kinds of points
  have build : ∀ (w : P.PointFamily (r + 2)) (f : Fin r → ℂ), w.1 0 = P.markedPoint →
      4 * (n : ℝ) < (P.position (w.point (Fin.succ 0))).re →
      (P.position (w.point (Fin.succ 0))).re ≤ 4 * n + 3 →
      0 < (P.position (w.point (Fin.succ 0))).im →
      ((P.position (w.point (Fin.succ 0))).re = 4 * n + 3 →
        1 < (P.position (w.point (Fin.succ 0))).im) →
      0 < (w.framing (Fin.succ 0)).re → (∀ i, w.framing i.succ.succ = f i) →
      (∀ i, 0 < (f i).re) →
      (∀ i, P.position (w.point i.succ.succ) = P.position (e.centres i)) →
      P.IsSlideStage (fun i => P.position (e.centres i))
        (P.subfamily (swapFirst r) (swapFirst r).injective w) := by
    intro w f hw h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
    obtain ⟨cm, hcm, hm⟩ := P.exists_markedPoint_framing
    have hb : P.position (w.point 0) = 4 * n + 3 + Complex.I := by
      rw [PointFamily.point, hw, position_markedPoint]
    refine ⟨?_, ?_, h₈, h₁, ?_, fun h => ?_⟩
    · refine Fin.cases h₃ (Fin.cases ?_ fun i => ?_)
      · show 0 < (P.position (w.point 0)).im
        rw [hb]
        simp
      · show 0 < (P.position (w.point i.succ.succ)).im
        rw [h₈]
        exact him i
    · refine Fin.cases h₅ (Fin.cases ?_ fun i => ?_)
      · show 0 < (w.1 0).2.re
        simp [hw, hm, hcm]
      · show 0 < (w.framing i.succ.succ).re
        rw [h₆]
        exact h₇ i
    · show (P.position (w.point (Fin.succ 0))).re ≤ (P.position (w.point 0)).re
      simpa [hb] using h₂
    · show (P.position (w.point 0)).im < (P.position (w.point (Fin.succ 0))).im
      have := h₄ (h.trans (by show (P.position (w.point 0)).re = _; simp [hb]))
      simpa [hb] using this
  have hj := he.join
  refine forall_path_trans (Q := fun w =>
      P.IsSlideStage _ (P.subfamily (swapFirst r) (swapFirst r).injective w)) _ _
    (fun s => ?_) (fun s => ?_) t
  · change P.IsSlideStage _ (P.subfamily (swapFirst r) (swapFirst r).injective
      ((P.joinShadow (r + 1)) (s, P.markedPush.join r e)))
    rw [joinShadow, ContinuousMap.Homotopy.trans_apply]
    split_ifs with hs
    · set u : I := ⟨2 * (s : ℝ), by constructor <;> [linarith [s.2.1]; linarith]⟩
      change P.IsSlideStage _ (P.subfamily (swapFirst r) (swapFirst r).injective
          (P.squeezeJoin (r + 1) (u, P.markedPush.join r e)))
      obtain ⟨a, b, c⟩ := P.position_squeezeBy_push_marked u 1
      refine build _ (fun i => (P.shadowPushed (r + 1) (1, P.markedPush.join r e)).framing i.succ)
        rfl a b ?_ ?_ ?_ (fun _ => rfl) (fun i => P.re_framing_pos (hj.pushStage 1) _) fun i => ?_
      · exact c.symm ▸ by norm_num
      · exact fun _ => c.symm ▸ by norm_num
      · exact P.re_framing_pos (hj.pushStage 1) 0
      · show P.position (P.squeezeBy (u, P.markedPush.pushBy (1,
          P.markedPush.pushBy (1, e.centres i)))) = _
        have h₁ := P.position_push_of_le 1 (hre i)
        rw [fixed, P.position_push_of_le 1, h₁] <;> simp [re_position_push, hre i]
    · set u : I := σ ⟨2 * (s : ℝ) - 1, by
        constructor <;> [linarith; linarith [s.2.2]]⟩
      change P.IsSlideStage _ (P.subfamily (swapFirst r) (swapFirst r).injective
        (P.appendLast (r + 1) (P.shadowPushed (r + 1) (u, P.markedPush.join r e))))
      obtain ⟨a, b, c⟩ := P.position_squeezeBy_push_marked 1 u
      have hlt := P.re_position_squeezeBy_one_lt (P.markedPush.pushBy (u, P.markedPoint.1))
      refine build _ (fun i => (P.shadowPushed (r + 1) (u, P.markedPush.join r e)).framing i.succ)
        rfl a b ?_ ?_ ?_ (fun _ => rfl) (fun i => P.re_framing_pos (hj.pushStage u) _) fun i => ?_
      · exact c.symm ▸ by linarith [u.2.1]
      · intro h
        change (P.position (P.squeezeBy (1, P.markedPush.pushBy (u, P.markedPoint.1)))).re = _ at h
        linarith
      · exact P.re_framing_pos (hj.pushStage u) 0
      · show P.position (P.squeezeBy (1, P.markedPush.pushBy (u,
          P.markedPush.pushBy (1, e.centres i)))) = _
        have h₁ := P.position_push_of_le 1 (hre i)
        rw [fixed, P.position_push_of_le u, h₁] <;> simp [re_position_push, hre i]
  · change P.IsSlideStage _ (P.subfamily (swapFirst r) (swapFirst r).injective
      (P.appendLast (r + 1) ((P.joinShadow r) (s, e))))
    rw [joinShadow, ContinuousMap.Homotopy.trans_apply]
    obtain ⟨a, b, c⟩ := P.squeezeBy_markedPoint_bounds 1
    have hlt := P.re_position_squeezeBy_one_lt P.markedPoint.1
    obtain ⟨cm, hcm, hm⟩ := P.exists_markedPoint_framing
    split_ifs with hs
    · set u : I := ⟨2 * (s : ℝ), by constructor <;> [linarith [s.2.1]; linarith]⟩
      change P.IsSlideStage _ (P.subfamily (swapFirst r) (swapFirst r).injective
          (P.appendLast (r + 1) (P.squeezeJoin r (u, e))))
      refine build _ (fun i => (P.shadowPushed r (1, e)).framing i) rfl a b ?_ ?_ ?_ (fun _ => rfl)
        (fun i => P.re_framing_pos (he.pushStage 1) i) fun i => ?_
      · exact c.symm ▸ one_pos
      · intro h
        change (P.position (P.squeezeBy (1, P.markedPoint.1))).re = _ at h
        linarith
      · show 0 < (P.markedPoint.2).re
        simp [hm, hcm]
      · show P.position (P.squeezeBy (1, P.squeezeBy (u, (P.shadowPushed r (1, e)).point i))) = _
        rw [fixed] <;> rw [rest]
        exact hre i
    · set u : I := σ ⟨2 * (s : ℝ) - 1, by constructor <;> [linarith; linarith [s.2.2]]⟩
      change P.IsSlideStage _ (P.subfamily (swapFirst r) (swapFirst r).injective
        (P.appendLast (r + 1) (P.appendLast r (P.shadowPushed r (u, e)))))
      refine build _ (fun i => (P.shadowPushed r (u, e)).framing i) rfl a b ?_ ?_ ?_ (fun _ => rfl)
        (fun i => P.re_framing_pos (he.pushStage u) i) fun i => ?_
      · exact c.symm ▸ one_pos
      · intro h
        change (P.position (P.squeezeBy (1, P.markedPoint.1))).re = _ at h
        linarith
      · show 0 < (P.markedPoint.2).re
        simp [hm, hcm]
      · show P.position (P.squeezeBy (1, P.squeezeBy (1, (P.shadowPushed r (u, e)).point i))) = _
        rw [fixed] <;> rw [rest]
        exact hre i

include he hre him in
theorem isSlideStage_slidePath (t : I) :
    P.IsSlideStage (fun i => P.position (e.centres i)) (P.slidePath e t) := by
  refine forall_path_trans (Q := P.IsSlideStage fun i => P.position (e.centres i)) _ _ ?_
    (P.isSlideStage_joinShadow he hre him) t
  exact forall_path_trans
    (Q := fun y => P.IsSlideStage (fun i => P.position (e.centres i)) (P.shadow (r + 2) y)) _ _
    (P.isSlideStage_halfPushStage he hre him) (P.isSlideStage_growHalves he hre him)

include he hre him in
/-- The slide starts and ends with one order. -/
theorem order_slidePath_ends :
    P.order (P.subfamily (swapFirst r) (swapFirst r).injective
        (P.appendLast (r + 1) (P.appendLast r (P.shadow r e)))) =
      P.order (P.shadow (r + 2) ((DiscConfiguration.pair r).precomp (P.markedPush.join r e))) := by
  have h₀ := P.isSlideStage_slidePath he hre him 0
  have h₁ := P.isSlideStage_slidePath he hre him 1
  rw [Path.source] at h₀
  rw [Path.target] at h₁
  refine h₀.order_eq hre h₁ ?_ ?_
  · show (P.position (P.markedPush.disc.1 _)).re < (P.position (P.markedPush.disc.1 _)).re
    rw [position_markedDisc, position_markedDisc]
    simp [DiscConfiguration.pair, DiscConfiguration.toFun, planeDiscCentre]
    norm_num
  · show (P.position (P.squeezeBy (1, P.markedPoint.1))).re < (P.position P.markedPoint.1).re
    have := P.re_position_squeezeBy_one_lt P.markedPoint.1
    rw [position_markedPoint]
    simp
    linarith

include he hre him in
/-- The slide is homotopic to the straight path between its ends, which stays in the half plane
with one order. -/
theorem slidePath_homotopic_straightPath :
    (P.slidePath e).Homotopic (P.straightPath _ _
      (by simpa only [Path.source] using (P.isSlideStage_slidePath he hre him 0).1)
      (by simpa only [Path.target] using (P.isSlideStage_slidePath he hre him 1).1)
      (P.order_slidePath_ends he hre him).symm) := by
  have h₀ := P.isSlideStage_slidePath he hre him 0
  have h₁ := P.isSlideStage_slidePath he hre him 1
  rw [Path.source] at h₀
  rw [Path.target] at h₁
  have hd : Function.Injective fun i => P.position (e.centres i) :=
    P.injective_position.comp e.injective_centres
  have hlog : ∀ {z : ℂ}, 0 < z.re → |(log z).im| < π / 2 := fun hz => by
    rw [log_im]
    exact abs_arg_lt_pi_div_two_iff.2 (.inl hz)
  refine P.homotopic_of_injective_lineMapPoint _ _
    (fun t => ⟨(P.isSlideStage_slidePath he hre him t).1,
      (P.isSlideStage_slidePath he hre him t).mem_slitPlane⟩)
    (fun t => ⟨fun i => ?_, fun i => .inl ?_⟩) fun t s => ?_
  · show 0 < (P.position (P.unfold _)).im
    rw [P.position_unfold_of_im_pos (im_lineMapPoint_pos (h₀.1 i) (h₁.1 i) t)]
    exact im_lineMapPoint_pos (h₀.1 i) (h₁.1 i) t
  · show 0 < (Complex.exp _).re
    rw [exp_re]
    refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.1 ?_))
    obtain ⟨a, b⟩ := abs_lt.1 (hlog (h₀.2.1 i))
    obtain ⟨a', b'⟩ := abs_lt.1 (hlog (h₁.2.1 i))
    obtain ⟨t₀, t₁⟩ := t.2
    simp only [lineMapPoint, add_im, im_ofReal_mul]
    rcases t₀.eq_or_lt with e₀ | e₀
    · rw [← e₀]
      simpa using hlog (h₀.2.1 i)
    refine abs_lt.2 ⟨?_, ?_⟩ <;> nlinarith
  · have q : IsSlide n (fun i => P.position (e.centres i)) fun i =>
        P.position ((P.straightPath _ _ h₀.1 h₁.1 (P.order_slidePath_ends he hre him).symm t).point
          i) := by
      have := h₀.2.2.lineMapPoint h₁.2.2 t
      convert this using 1
      funext i
      exact P.position_unfold_of_im_pos (im_lineMapPoint_pos (h₀.1 i) (h₁.1 i) t)
    exact ((P.isSlideStage_slidePath he hre him t).2.2.lineMapPoint q s).injective hd hre

end GluingPattern

end Canon

end
