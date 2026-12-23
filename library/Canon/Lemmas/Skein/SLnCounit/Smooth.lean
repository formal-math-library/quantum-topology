/-
Smooth families of drawings with choices.
-/
import Canon.Lemmas.Skein.SLnCounit.Resolved
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Smooth families of drawings

The pieces of the resolved drawings of a smooth family of drawings with choices depend smoothly on
the parameter of the family and on the time.

## Main definitions

* `Skein.SLnCounit.IsSmoothFamilyAt`: a family of drawings with choices is smooth at a parameter.
-/

open Set RibbonGraphB
open scoped ContDiff Topology

noncomputable section

namespace Skein.SLnCounit

variable {n : ℕ} {N : Net n} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The family of drawings `D` with the choices `C` is smooth at the parameter `a`.** -/
structure IsSmoothFamilyAt (D : E → Drawing N) (C : E → Choice N) (a : E) : Prop where
  loop_contDiffAt : ∀ i s, ContDiffAt ℝ ∞ (fun p : E × ℝ => (D p.1).loop i p.2) (a, s)
  loopFraming_contDiffAt :
    ∀ i s, ContDiffAt ℝ ∞ (fun p : E × ℝ => (D p.1).loopFraming i p.2) (a, s)
  edge_contDiffAt : ∀ j s, ContDiffAt ℝ ∞ (fun p : E × ℝ => (D p.1).edge j p.2) (a, s)
  edgeFraming_contDiffAt :
    ∀ j s, ContDiffAt ℝ ∞ (fun p : E × ℝ => (D p.1).edgeFraming j p.2) (a, s)
  up_contDiffAt : ∀ v, ContDiffAt ℝ ∞ (fun e => (C e).up v) a
  angle_contDiffAt : ∀ x, ContDiffAt ℝ ∞ (fun e => (C e).angle x) a

/-- A single smooth drawing with a choice is a smooth family. -/
theorem isSmoothFamilyAt_const {D : Drawing N} (hD : D.IsSmooth) (C : Choice N) (a : E) :
    IsSmoothFamilyAt (fun _ : E => D) (fun _ => C) a where
  loop_contDiffAt i _ := ((hD.loop_contDiff i).comp contDiff_snd).contDiffAt
  loopFraming_contDiffAt i _ := ((hD.loopFraming_contDiff i).comp contDiff_snd).contDiffAt
  edge_contDiffAt j _ := ((hD.edge_contDiff j).comp contDiff_snd).contDiffAt
  edgeFraming_contDiffAt j _ := ((hD.edgeFraming_contDiff j).comp contDiff_snd).contDiffAt
  up_contDiffAt _ := contDiffAt_const
  angle_contDiffAt _ := contDiffAt_const

variable {D : E → Drawing N} {C : E → Choice N} {a : E}

/-- Vector products depend smoothly on the factors. -/
theorem contDiffAt_cross {f g : E → ℝ × ℝ × ℝ} (hf : ContDiffAt ℝ ∞ f a)
    (hg : ContDiffAt ℝ ∞ g a) : ContDiffAt ℝ ∞ (fun e => cross (f e) (g e)) a :=
  ((hf.snd.fst.mul hg.snd.snd).sub (hf.snd.snd.mul hg.snd.fst)).prodMk
    (((hf.snd.snd.mul hg.fst).sub (hf.fst.mul hg.snd.snd)).prodMk
      ((hf.fst.mul hg.snd.fst).sub (hf.snd.fst.mul hg.fst)))

/-- Determinants depend smoothly on the vectors. -/
theorem contDiffAt_det3 {f g h : E → ℝ × ℝ × ℝ} (hf : ContDiffAt ℝ ∞ f a)
    (hg : ContDiffAt ℝ ∞ g a) (hh : ContDiffAt ℝ ∞ h a) :
    ContDiffAt ℝ ∞ (fun e => det3 (f e) (g e) (h e)) a :=
  ((hf.fst.mul ((hg.snd.fst.mul hh.snd.snd).sub (hg.snd.snd.mul hh.snd.fst))).sub
    (hf.snd.fst.mul ((hg.fst.mul hh.snd.snd).sub (hg.snd.snd.mul hh.fst)))).add
      (hf.snd.snd.mul ((hg.fst.mul hh.snd.fst).sub (hg.snd.fst.mul hh.fst)))

/-- Points in a frame depend smoothly on all data. -/
theorem contDiffAt_chartPoint {p f g y : E → ℝ × ℝ × ℝ} (hp : ContDiffAt ℝ ∞ p a)
    (hf : ContDiffAt ℝ ∞ f a) (hg : ContDiffAt ℝ ∞ g a) (hy : ContDiffAt ℝ ∞ y a) :
    ContDiffAt ℝ ∞ (fun e => chartPoint (p e) (f e) (g e) (y e)) a :=
  ((hp.add (hy.fst.smul (contDiffAt_cross hf hg))).add (hy.snd.fst.smul hf)).add
    (hy.snd.snd.smul hg)

namespace IsSmoothFamilyAt

variable (h : IsSmoothFamilyAt D C a)
include h

/-- The points of the ends depend smoothly on the parameter. -/
theorem pos (x : Fin N.edges × Bool) : ContDiffAt ℝ ∞ (fun e => (D e).reading.pos x) a :=
  (h.edge_contDiffAt x.1 (endTime x.2)).comp a (contDiffAt_id.prodMk contDiffAt_const)

/-- The framings at the ends depend smoothly on the parameter. -/
theorem frame (x : Fin N.edges × Bool) : ContDiffAt ℝ ∞ (fun e => (D e).reading.frame x) a :=
  (h.edgeFraming_contDiffAt x.1 (endTime x.2)).comp a (contDiffAt_id.prodMk contDiffAt_const)

/-- The velocities at the ends depend smoothly on the parameter. -/
theorem away (x : Fin N.edges × Bool) : ContDiffAt ℝ ∞ (fun e => (D e).away x) a := by
  have hf : ContDiffAt ℝ ∞ (Function.uncurry fun e => (D e).edge x.1) (a, endTime x.2) :=
    h.edge_contDiffAt x.1 (endTime x.2)
  have hd := (ContDiffAt.fderiv (m := ∞) hf contDiffAt_const le_rfl).clm_apply (contDiffAt_const (c := (1 : ℝ)))
  simp only [fderiv_apply_one_eq_deriv] at hd
  exact hd.const_smul (-outward x.2)

/-- The coordinates of an outgoing velocity depend smoothly on the parameter. -/
theorem coord {x : Fin N.edges × Bool} {v : Fin N.vertices}
    (hc : cross ((C a).up v) ((D a).reading.frame x) ≠ 0) :
    ContDiffAt ℝ ∞
      (fun e => chartCoord ((C e).up v) ((D e).reading.frame x) ((D e).away x)) a := by
  have hu := h.up_contDiffAt v
  have hν := h.frame x
  have hw := h.away x
  have hcr := contDiffAt_cross hu hν
  have hd := contDiffAt_det3 hcr hu hν
  have h0 := (det3_cross_pos hc).ne'
  exact ((contDiffAt_det3 hw hu hν).div hd h0).prodMk
    (((contDiffAt_det3 hcr hw hν).div hd h0).prodMk ((contDiffAt_det3 hcr hu hw).div hd h0))

/-- The horizontal speed of a leg depends smoothly on the parameter. -/
theorem legSpeed {x : Fin N.edges × Bool} {v : Fin N.vertices} (hC : (C a).IsAdapted (D a))
    (hx : N.attach x = .inr v) :
    ContDiffAt ℝ ∞ (fun e => SLnCounit.legSpeed (D e) (C e) v x) a := by
  have hy := h.coord (hC.cross_ne_zero x v hx)
  exact ((hy.fst.pow 2).add (hy.snd.fst.pow 2)).sqrt fun h0 =>
    (hC.speed_pos x v hx).ne' (by rw [SLnCounit.legSpeed, h0, Real.sqrt_zero])

/-- The speed of a leg along the framing depends smoothly on the parameter. -/
theorem legLift {x : Fin N.edges × Bool} {v : Fin N.vertices} (hC : (C a).IsAdapted (D a))
    (hx : N.attach x = .inr v) :
    ContDiffAt ℝ ∞ (fun e => SLnCounit.legLift (D e) (C e) v x) a :=
  (h.coord (hC.cross_ne_zero x v hx)).snd.snd

/-- The order of the legs is locally constant. -/
theorem legOrder_eventually (hC : (C a).IsAdapted (D a)) (v : Fin N.vertices) :
    ∀ᶠ e in 𝓝 a, (C e).legOrder v = (C a).legOrder v := by
  set σ := Tuple.sort fun k => (C a).angle (N.legEquiv v k).1 with hσ
  have hstrict : StrictMono fun k => (C a).angle (N.legEquiv v (σ k)).1 := by
    refine ((C a).monotone_angle_legOrder v).strictMono_of_injective fun k l hkl => ?_
    by_contra hne
    exact (hC.window _ _ v (N.legEquiv v (σ k)).2 (N.legEquiv v (σ l)).2
      fun e => hne (σ.injective ((N.legEquiv v).injective (Subtype.ext e)))).1 hkl
  have hev : ∀ᶠ e in 𝓝 a, ∀ k l, k < l →
      (C e).angle (N.legEquiv v (σ k)).1 < (C e).angle (N.legEquiv v (σ l)).1 := by
    simp only [Filter.eventually_all]
    exact fun k l hkl => (h.angle_contDiffAt _).continuousAt.eventually_lt
      (h.angle_contDiffAt _).continuousAt (hstrict hkl)
  filter_upwards [hev] with e he
  have : σ = Tuple.sort fun k => (C e).angle (N.legEquiv v k).1 :=
    Tuple.eq_sort_iff.2 ⟨fun k l hkl => (eq_or_lt_of_le hkl).elim
      (fun e' => e' ▸ le_rfl) fun hlt => (he k l hlt).le,
      fun k l hkl e' => absurd e' (he k l hkl).ne⟩
  show (Tuple.sort _).trans (N.legEquiv v) = (Tuple.sort _).trans (N.legEquiv v)
  rw [← this]

/-- **The pieces at the ends depend smoothly on the parameter, the size and the time.** -/
theorem endPiece (hC : (C a).IsAdapted (D a)) {η : E → ℝ} (hη : ContDiffAt ℝ ∞ η a)
    (hη0 : η a ≠ 0) (x : Fin N.edges × Bool) (u : ℝ) :
    ContDiffAt ℝ ∞ (fun p : E × ℝ => SLnCounit.endPiece (D p.1) (C p.1) (η p.1) x p.2)
      (a, u) := by
  have h1 : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F},
      ContDiffAt ℝ ∞ f a → ContDiffAt ℝ ∞ (fun p : E × ℝ => f p.1) (a, u) :=
    fun hf => hf.comp (a, u) contDiffAt_fst
  cases hx : N.attach x with
  | inl i =>
    simp only [fun p : E × ℝ => endPiece_of_inl (D p.1) (C p.1) (η p.1) hx p.2]
    exact contDiffAt_collarPoint (h1 hη) (h1 (h.pos x)) (h1 (h.away x)) contDiffAt_const
      contDiffAt_snd hη0
  | inr v =>
    simp only [fun p : E × ℝ => endPiece_of_inr (D p.1) (C p.1) (η p.1) hx p.2]
    have hsl : ∀ᶠ p : E × ℝ in 𝓝 (a, u), (C p.1).slope v x hx = (C a).slope v x hx :=
      (continuousAt_fst.eventually (h.legOrder_eventually hC v)).mono fun p hp => by
        simp only [Choice.slope, hp]
    refine ContDiffAt.congr_of_eventuallyEq
      (contDiffAt_chartPoint (h1 (h.pos x)) (h1 (h.up_contDiffAt v)) (h1 (h.frame x))
        (contDiffAt_spiderPoint (c := (C a).slope v x hx) (h1 hη) (h1 (h.angle_contDiffAt x))
          (h1 (h.legSpeed hC hx)) (h1 (h.legLift hC hx)) contDiffAt_snd hη0)) ?_
    filter_upwards [hsl] with p hp
    rw [hp]

/-- The framings of the pieces depend smoothly on the parameter and the time. -/
theorem endPieceFraming (x : Fin N.edges × Bool) (u : ℝ) :
    ContDiffAt ℝ ∞ (fun p : E × ℝ => SLnCounit.endPieceFraming (D p.1) x p.2) (a, u) := by
  have h1 : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F},
      ContDiffAt ℝ ∞ f a → ContDiffAt ℝ ∞ (fun p : E × ℝ => f p.1) (a, u) :=
    fun hf => hf.comp (a, u) contDiffAt_fst
  cases hx : N.attach x with
  | inl i =>
    simp only [fun p : E × ℝ => endPieceFraming_of_inl (D p.1) hx p.2]
    exact contDiffAt_collarFraming (h1 (h.frame x).fst) (h1 (h.away x)) contDiffAt_snd
  | inr v =>
    simp only [fun p : E × ℝ => endPieceFraming_of_inr (D p.1) hx p.2]
    exact h1 (h.frame x)

/-- The time at which the part of an edge at an end starts depends smoothly on the parameter. -/
theorem startTime (x : Fin N.edges × Bool)
    (hw : ∀ i, N.attach x = .inl i → ((D a).away x).2.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun e => SLnCounit.startTime (D e) x) a := by
  unfold SLnCounit.startTime
  cases hx : N.attach x with
  | inl i =>
    exact contDiffAt_const.div (contDiffAt_const.mul (h.away x).snd.snd)
      (mul_ne_zero two_ne_zero (hw i hx))
  | inr v => exact contDiffAt_const

/-- The squares of the coupons depend smoothly on the parameter, the size and the point. -/
theorem resolvedPlaque [NeZero n] {η : E → ℝ} (hη : ContDiffAt ℝ ∞ η a) (c : Fin N.vertices)
    (q : ℝ × ℝ) :
    ContDiffAt ℝ ∞
      (fun p : E × ℝ × ℝ => SLnCounit.resolvedPlaque (D p.1) (C p.1) (η p.1) c p.2) (a, q) := by
  have h1 : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F},
      ContDiffAt ℝ ∞ f a → ContDiffAt ℝ ∞ (fun p : E × ℝ × ℝ => f p.1) (a, q) :=
    fun hf => hf.comp (a, q) contDiffAt_fst
  exact contDiffAt_chartPoint (h1 (h.pos _)) (h1 (h.up_contDiffAt c)) (h1 (h.frame _))
    ((((h1 hη).pow 2).mul (contDiffAt_snd.fst.sub contDiffAt_const)).prodMk
      ((((h1 hη).pow 2).mul (contDiffAt_snd.snd.sub contDiffAt_const)).prodMk contDiffAt_const))

end IsSmoothFamilyAt

end Skein.SLnCounit

end
