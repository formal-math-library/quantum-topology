/-
The model of a box as the sum at two balls.
-/
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BallCut.ModelCoords
import Canon.Lemmas.Analysis.MonotoneInterpolation
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The map of the sum model

The latitude and direction of a point of the box, after the gains, give an angle and, times the
ratio, a direction: the point there is off the crossing circle.  Off the two middle points of the
turns and the southern arc between them this is a local diffeomorphism, one to one and onto the
complement of the circle where the angle lies in one period.

## Main definitions

* `SeibergWitten.TorsionSide.BallCut.modelLatitude`, `BallCut.modelNorth`,
  `BallCut.modelMap`: the latitude, the domain and the map.

## Main results

* `SeibergWitten.TorsionSide.BallCut.bijective_fderiv_modelMap`: a local diffeomorphism.
* `SeibergWitten.TorsionSide.BallCut.injOn_modelMap`,
  `SeibergWitten.TorsionSide.BallCut.surjOn_modelMap`: one to one and onto in one period.
-/

open Set Filter Complex Kirby.CrossingCircle
open scoped ContDiff Topology InnerProductSpace

noncomputable section

namespace SeibergWitten.TorsionSide.BallCut

/-- The spread latitude of a point of the box. -/
def modelLatitude (p : ℝ × ℂ) : ℝ :=
  spread (axisGain ((toBall p).1.re / poleDist (toBall p)))
    ((toBall p).1.im / poleDist (toBall p))

/-- The points off the poles and off the southern meridian. -/
def modelNorth : Set (ℝ × ℂ) :=
  {p | 0 < poleDist (toBall p) + (toBall p).1.re}

/-- The map of the sum model. -/
def modelMap (e R : ℝ) (p : ℝ × ℂ) : ℝ × ℂ :=
  ofBall (aimPoint (turnAngle R (gainMap (latLong (toBall p))).1)
    (modelRatio e R (gainMap (latLong (toBall p))).1 • (gainMap (latLong (toBall p))).2))

theorem bijective_of_injective {f : ℝ × ℂ →L[ℝ] ℝ × ℂ} (h : Function.Injective f) :
    Function.Bijective f :=
  ⟨h, (LinearMap.injective_iff_surjective (f := (f : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ))).1 h⟩

/-- A map with a differentiable local left inverse has injective derivative. -/
theorem injective_fderiv_of_eventually_leftInverse {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {K : F → E} {p : E}
    (hK : DifferentiableAt ℝ K (f p)) (hf : DifferentiableAt ℝ f p)
    (h : ∀ᶠ x in 𝓝 p, K (f x) = x) : Function.Injective (fderiv ℝ f p) := by
  have he := fderiv_comp p hK hf
  rw [(show K ∘ f =ᶠ[𝓝 p] id from h).fderiv_eq, fderiv_id] at he
  exact Function.LeftInverse.injective (g := fderiv ℝ K (f p)) fun v =>
    (DFunLike.congr_fun he v).symm

theorem isOpen_modelNorth : IsOpen modelNorth := by
  refine isOpen_lt continuous_const (Continuous.add ?_ (reCLM.continuous.comp
    (continuous_fst.comp contDiff_toBall.continuous)))
  unfold poleDist
  exact Real.continuous_sqrt.comp (((continuous_norm.comp (continuous_snd.comp
    contDiff_toBall.continuous)).pow 2).add ((reCLM.continuous.comp (continuous_fst.comp
      contDiff_toBall.continuous)).pow 2))

theorem unLatLong_latLong_toBall {p : ℝ × ℂ} (hp : p ∈ modelNorth) :
    unLatLong (latLong (toBall p)) = toBall p :=
  unLatLong_latLong (sq_norm_toBall p) hp

theorem northShare_latLong {p : ℝ × ℂ} (hp : p ∈ modelNorth) :
    northShare (latLong (toBall p)).2 = (toBall p).1.re / poleDist (toBall p) := by
  have h := unLatLong_latLong_toBall hp
  have hd := poleDist_unLatLong (latLong (toBall p))
  rw [h] at hd
  conv_rhs => rw [hd, show (toBall p).1.re = (√(1 + (latLong (toBall p)).1 ^ 2))⁻¹ *
    northShare (latLong (toBall p)).2 by conv_lhs => rw [← h]; simp [unLatLong]]
  rw [mul_div_cancel_left₀ _ (inv_ne_zero (Real.sqrt_ne_zero'.2 (by positivity)))]

theorem gainMap_latLong_fst {p : ℝ × ℂ} (hp : p ∈ modelNorth) :
    (gainMap (latLong (toBall p))).1 = modelLatitude p := by
  rw [gainMap, modelLatitude, northShare_latLong hp]
  rfl

/-! ### The gains -/

theorem axisGain_northShare_mem (u : ℂ) : axisGain (northShare u) ∈ Icc 1 (33 / 32 : ℝ) :=
  axisGain_mem (northShare_le_one u)

theorem contDiff_gainMap : ContDiff ℝ ∞ gainMap := by
  have hg : ContDiff ℝ ∞ fun p : ℝ × ℂ => axisGain (northShare p.2) :=
    contDiff_axisGain.comp (contDiff_northShare.comp contDiff_snd)
  exact (contDiff_spread.comp (hg.prodMk contDiff_fst)).prodMk
    ((hg.add contDiff_const).smul contDiff_snd)

/-- The gain of a direction grows with its size. -/
theorem axisGain_northShare_mono {u u' : ℂ} (h : ‖u‖ ≤ ‖u'‖) :
    axisGain (northShare u) ≤ axisGain (northShare u') := by
  refine antitone_axisGain ?_
  rw [northShare, northShare, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_le_pow_left₀ (norm_nonneg u) h 2]

theorem gainDirection_injective {u u' : ℂ}
    (h : (axisGain (northShare u) + 1) • u = (axisGain (northShare u') + 1) • u') : u = u' := by
  have h0 := (axisGain_northShare_mem u).1
  have h0' := (axisGain_northShare_mem u').1
  have hn : ‖u‖ = ‖u'‖ := by
    have he := congrArg norm h
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
      Real.norm_of_nonneg (by linarith)] at he
    rcases lt_trichotomy ‖u‖ ‖u'‖ with hlt | heq | hlt
    · nlinarith [axisGain_northShare_mono hlt.le, norm_nonneg u]
    · exact heq
    · nlinarith [axisGain_northShare_mono hlt.le, norm_nonneg u']
  rw [show northShare u' = northShare u by rw [northShare, northShare, hn]] at h
  exact smul_right_injective ℂ (show axisGain (northShare u) + 1 ≠ 0 by linarith) h

theorem bijective_gainMap : Function.Bijective gainMap := by
  refine ⟨fun p q h => ?_, fun y => ?_⟩
  · have h2 := gainDirection_injective (congrArg Prod.snd h)
    have h1 : spread (axisGain (northShare p.2)) p.1 = spread (axisGain (northShare q.2)) q.1 :=
      congrArg Prod.fst h
    rw [← h2] at h1
    exact Prod.ext ((bijective_spread (by linarith [(axisGain_northShare_mem p.2).1])
      (by linarith [(axisGain_northShare_mem p.2).2])).1 h1) h2
  · obtain ⟨u, hu⟩ : ∃ u : ℂ, (axisGain (northShare u) + 1) • u = y.2 := by
      rcases eq_or_ne y.2 0 with h0 | h0
      · exact ⟨0, by rw [h0, smul_zero]⟩
      have hc : Continuous fun t : ℝ => (axisGain (northShare (t • y.2)) + 1) * t :=
        ((contDiff_axisGain.continuous.comp (contDiff_northShare.continuous.comp
          (continuous_id.smul continuous_const))).add continuous_const).mul continuous_id
      obtain ⟨t, -, ht⟩ := intermediate_value_Icc zero_le_one hc.continuousOn
        (show (1 : ℝ) ∈ _ from ⟨by simp, by
          have := (axisGain_northShare_mem ((1 : ℝ) • y.2)).1
          linarith⟩)
      exact ⟨t • y.2, by rw [smul_smul]; simp only [ht, one_smul]⟩
    obtain ⟨x, hx⟩ := (bijective_spread (by linarith [(axisGain_northShare_mem u).1])
      (by linarith [(axisGain_northShare_mem u).2])).2 y.1
    exact ⟨(x, u), Prod.ext hx hu⟩

theorem bijective_fderiv_gainMap (p : ℝ × ℂ) : Function.Bijective (fderiv ℝ gainMap p) := by
  refine bijective_of_injective ((injective_iff_map_eq_zero _).2 fun d hd => ?_)
  obtain ⟨a, b⟩ := d
  obtain ⟨x, u⟩ := p
  set ν := northShare u
  set g := axisGain ν
  set g' := deriv axisGain ν
  set s' := -(4 * ⟪u, b⟫_ℝ) / (1 + ‖u‖ ^ 2) ^ 2
  have hg' : g' ≤ 0 := antitone_axisGain.deriv_nonpos
  have hline : HasDerivAt (fun t : ℝ => ((x, u) : ℝ × ℂ) + t • (a, b)) (a, b) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((a, b) : ℝ × ℂ)).const_add (x, u)
  have hcomp : HasDerivAt (fun t : ℝ => gainMap ((x, u) + t • (a, b))) 0 0 := by
    have hF : HasFDerivAt gainMap (fderiv ℝ gainMap (x, u)) ((x, u) + (0 : ℝ) • (a, b)) := by
      simpa using (contDiff_gainMap.differentiable (by simp) (x, u)).hasFDerivAt
    simpa [Function.comp_def, hd] using hF.comp_hasDerivAt (0 : ℝ) hline
  have hb : HasDerivAt (fun t : ℝ => u + t • b) b 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add u
  have hν : HasDerivAt (fun t : ℝ => northShare (u + t • b)) s' 0 := by
    have hn := hb.norm_sq
    simp only [zero_smul, add_zero] at hn
    refine ((hn.const_sub 1).fun_div (hn.const_add 1) (by simp; positivity)).congr_deriv ?_
    simp only [zero_smul, add_zero, s']
    ring
  have hG : HasDerivAt (fun t : ℝ => axisGain (northShare (u + t • b))) (g' * s') 0 := by
    refine HasDerivAt.comp (h₂ := axisGain) (0 : ℝ) ?_ hν
    simp only [zero_smul, add_zero]
    exact ((contDiff_axisGain.differentiable (by simp)) ν).hasDerivAt
  obtain rfl : b = 0 := by
    have h2 : HasDerivAt (fun t : ℝ => (gainMap ((x, u) + t • (a, b))).2)
        ((g + 1) • b + (g' * s') • u) 0 := by
      have := (hG.add_const 1).fun_smul hb
      simp only [zero_smul, add_zero] at this
      exact this
    have h0 : (g + 1) • b + (g' * s') • u = 0 := h2.unique hcomp.snd
    have hi := congrArg (⟪u, ·⟫_ℝ) h0
    simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, inner_zero_right,
      s'] at hi
    have hg := (axisGain_northShare_mem u).1
    have hk : 0 < g + 1 + g' * (-4 / (1 + ‖u‖ ^ 2) ^ 2) * ‖u‖ ^ 2 := by
      have : 0 ≤ g' * (-4 / (1 + ‖u‖ ^ 2) ^ 2) := mul_nonneg_of_nonpos_of_nonpos hg'
        (div_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))
      nlinarith [sq_nonneg ‖u‖]
    have hub : ⟪u, b⟫_ℝ = 0 := by
      have : ⟪u, b⟫_ℝ * (g + 1 + g' * (-4 / (1 + ‖u‖ ^ 2) ^ 2) * ‖u‖ ^ 2) = 0 := by
        rw [← hi]; ring
      exact (mul_eq_zero.1 this).resolve_right hk.ne'
    simp only [s', hub, mul_zero, neg_zero, zero_div, zero_smul, add_zero] at h0
    exact (smul_eq_zero.1 h0).resolve_left (by linarith)
  have h1 : HasDerivAt (fun t : ℝ => (gainMap ((x, u) + t • (a, (0 : ℂ)))).1)
      (deriv (spread g) x * a) 0 := by
    have hx : HasDerivAt (fun t : ℝ => x + t * a) a 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const a).const_add x
    have hs : HasDerivAt (spread g) (deriv (spread g) x) (x + 0 * a) := by
      rw [zero_mul, add_zero]
      exact ((contDiff_spread.comp (contDiff_const.prodMk contDiff_id)).differentiable
        (by simp) x).hasDerivAt
    simpa [gainMap, Function.comp_def, g, ν] using hs.comp (0 : ℝ) hx
  have h0 := h1.unique hcomp.fst
  have hpos := deriv_spread_pos (g := g) (by linarith [(axisGain_northShare_mem u).1])
    (by linarith [(axisGain_northShare_mem u).2]) x
  rw [Prod.fst_zero, mul_eq_zero, or_iff_right hpos.ne'] at h0
  rw [h0, Prod.mk_zero_zero]

/-! ### The aim -/

/-- The aim of a spread latitude and a rescaled direction, in the box. -/
def aimMap (e R : ℝ) (q : ℝ × ℂ) : ℝ × ℂ :=
  ofBall (aimPoint (turnAngle R q.1) (modelRatio e R q.1 • q.2))

theorem aimPoint_re_lt {σ : ℝ} {W : ℂ} (h : W ≠ 0 ∨ Real.cos σ < 1) :
    (aimPoint σ W).1.re < 1 := by
  have hs : 1 ≤ √(1 + ‖W‖ ^ 2) := Real.one_le_sqrt.2 (le_add_of_nonneg_right (sq_nonneg _))
  simp only [aimPoint, smul_re, exp_ofReal_mul_I_re, smul_eq_mul]
  rw [inv_mul_lt_iff₀ (by linarith), mul_one]
  rcases h with h | h
  · refine lt_of_le_of_lt (Real.cos_le_one σ) ?_
    rw [Real.lt_sqrt zero_le_one]
    nlinarith [norm_pos_iff.2 h]
  · linarith

theorem contDiffAt_aimPoint (q : ℝ × ℂ) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => aimPoint q.1 q.2) q := by
  have hn : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => (√(1 + ‖q.2‖ ^ 2))⁻¹) q :=
    ((contDiffAt_const.add (contDiffAt_snd.norm_sq ℝ)).sqrt (by positivity)).inv
      (Real.sqrt_ne_zero'.2 (by positivity))
  exact (hn.smul (((ofRealCLM.contDiff.comp contDiff_fst).mul
    contDiff_const).cexp.contDiffAt)).prodMk (hn.smul contDiffAt_snd)

/-- `σ` and `W` are recovered from the point. -/
theorem aimPoint_snd_div (σ : ℝ) (W : ℂ) :
    ‖(aimPoint σ W).1‖⁻¹ • (aimPoint σ W).2 = W ∧
      (aimPoint σ W).1 = ‖(aimPoint σ W).1‖ • exp (σ * I) := by
  have hn : 0 < (√(1 + ‖W‖ ^ 2))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (by positivity))
  have h : ‖(aimPoint σ W).1‖ = (√(1 + ‖W‖ ^ 2))⁻¹ := by
    simp [aimPoint, norm_exp_ofReal_mul_I]
  refine ⟨?_, by rw [h]; rfl⟩
  rw [h]
  simp only [aimPoint, smul_smul, inv_mul_cancel₀ hn.ne', one_smul]

variable {e R : ℝ}

theorem contDiffAt_aimMap (hR : 0 < R) {q : ℝ × ℂ}
    (hM : ContDiffAt ℝ ∞ (modelRatio e R) q.1)
    (hq : modelRatio e R q.1 • q.2 ≠ 0 ∨ Real.cos (turnAngle R q.1) < 1) :
    ContDiffAt ℝ ∞ (aimMap e R) q := by
  have hf : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => modelRatio e R q.1) q := hM.comp q contDiffAt_fst
  have ht : ContDiffAt ℝ ∞
      (fun q : ℝ × ℂ => (turnAngle R q.1, modelRatio e R q.1 • q.2)) q :=
    ((contDiff_turnAngle hR).comp contDiff_fst).contDiffAt.prodMk (hf.smul contDiffAt_snd)
  have hp : ContDiffAt ℝ ∞
      (fun q : ℝ × ℂ => aimPoint (turnAngle R q.1) (modelRatio e R q.1 • q.2)) q :=
    ContDiffAt.comp (g := fun q : ℝ × ℂ => aimPoint q.1 q.2)
      (f := fun q : ℝ × ℂ => (turnAngle R q.1, modelRatio e R q.1 • q.2)) q
      (contDiffAt_aimPoint (turnAngle R q.1, modelRatio e R q.1 • q.2)) ht
  exact ContDiffAt.comp (g := ofBall)
    (f := fun q : ℝ × ℂ => aimPoint (turnAngle R q.1) (modelRatio e R q.1 • q.2)) q
    (contDiffAt_ofBall (aimPoint_re_lt hq)) hp

theorem injective_fderiv_aimMap (hR : 0 < R) {q : ℝ × ℂ}
    (hM : ContDiffAt ℝ ∞ (modelRatio e R) q.1) (hM0 : modelRatio e R q.1 ≠ 0)
    (hq : q.2 ≠ 0 ∨ Real.cos (turnAngle R q.1) < 1) :
    Function.Injective (fderiv ℝ (aimMap e R) q) := by
  obtain ⟨ψ, hψ, hψl⟩ : ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ ∀ y, ψ (turnAngle R y) = y :=
    ⟨_, MonotoneInterpolation.contDiff_homeomorph_symm (contDiff_turnAngle hR)
      (deriv_turnAngle_pos hR) (bijective_turnAngle hR).2,
      fun y => (MonotoneInterpolation.homeomorph _ (deriv_turnAngle_pos hR)
        (bijective_turnAngle hR).2).symm_apply_apply y⟩
  have hq' : modelRatio e R q.1 • q.2 ≠ 0 ∨ Real.cos (turnAngle R q.1) < 1 :=
    hq.imp (smul_ne_zero hM0) id
  set s₀ := turnAngle R q.1
  set K : ℝ × ℂ → ℝ × ℂ := fun t =>
    (ψ (arg ((toBall t).1 * exp (-s₀ * I)) + s₀),
      (modelRatio e R (ψ (arg ((toBall t).1 * exp (-s₀ * I)) + s₀)))⁻¹ •
        ‖(toBall t).1‖⁻¹ • (toBall t).2) with hKdef
  have hat : toBall (aimMap e R q) = aimPoint s₀ (modelRatio e R q.1 • q.2) :=
    toBall_ofBall (norm_aimPoint _ _) (aimPoint_re_lt hq')
  set r := ‖(aimPoint s₀ (modelRatio e R q.1 • q.2)).1‖
  have hr : 0 < r := by simp [r, aimPoint, norm_exp_ofReal_mul_I]; positivity
  have hrot : (toBall (aimMap e R q)).1 * exp (-s₀ * I) = r := by
    rw [hat, (aimPoint_snd_div _ _).2, Complex.real_smul, mul_assoc, ← Complex.exp_add,
      show (s₀ : ℂ) * I + -s₀ * I = 0 by ring, Complex.exp_zero, mul_one]
  have hK : ContDiffAt ℝ ∞ K (aimMap e R q) := by
    have h1 : ContDiffAt ℝ ∞ (fun t => (toBall t).1) (aimMap e R q) :=
      contDiff_toBall.fst.contDiffAt
    have harg : ContDiffAt ℝ ∞ (fun t => ψ (arg ((toBall t).1 * exp (-s₀ * I)) + s₀))
        (aimMap e R q) := by
      refine hψ.contDiffAt.comp _ ((ContDiffAt.comp (g := arg) _ ?_
        (h1.mul contDiffAt_const)).add contDiffAt_const)
      rw [hrot]
      exact Manifold.contDiffAt_arg (ofReal_mem_slitPlane.2 hr)
    have hψq : ψ (arg ((toBall (aimMap e R q)).1 * exp (-s₀ * I)) + s₀) = q.1 := by
      rw [hrot, arg_ofReal_of_nonneg hr.le, zero_add, hψl]
    have hne : (toBall (aimMap e R q)).1 ≠ 0 := by
      rw [hat]; exact norm_pos_iff.1 hr
    have hMK : ContDiffAt ℝ ∞
        (fun t => modelRatio e R (ψ (arg ((toBall t).1 * exp (-s₀ * I)) + s₀))) (aimMap e R q) :=
      ContDiffAt.comp (g := modelRatio e R) _ (hψq.symm ▸ hM) harg
    refine harg.prodMk ((hMK.inv (by rw [hψq]; exact hM0)).smul (((h1.norm ℝ hne).inv (norm_ne_zero_iff.2 hne)).smul
        contDiff_toBall.snd.contDiffAt))
  refine injective_fderiv_of_eventually_leftInverse (hK.differentiableAt (by simp))
    ((contDiffAt_aimMap hR hM hq').differentiableAt (by simp)) ?_
  have hσ : ∀ᶠ q' in 𝓝 q, |turnAngle R q'.1 - s₀| < 1 :=
    ((((contDiff_turnAngle hR).continuous.comp continuous_fst).sub continuous_const).abs).continuousAt
      |>.eventually (Iio_mem_nhds (by simp))
  have hlt : ∀ᶠ q' in 𝓝 q, (aimPoint (turnAngle R q'.1) (modelRatio e R q'.1 • q'.2)).1.re < 1 :=
    (reCLM.continuous.continuousAt.comp (continuous_fst.continuousAt.comp
      (ContinuousAt.comp (g := fun q : ℝ × ℂ => aimPoint q.1 q.2)
        (contDiffAt_aimPoint _).continuousAt
        (((contDiff_turnAngle hR).continuous.continuousAt.comp continuous_fst.continuousAt).prodMk
          ((hM.continuousAt.comp continuous_fst.continuousAt).smul continuous_snd.continuousAt))))
      ).eventually (Iio_mem_nhds (aimPoint_re_lt hq'))
  have hM' : ∀ᶠ q' in 𝓝 q, modelRatio e R q'.1 ≠ 0 :=
    (hM.continuousAt.comp continuous_fst.continuousAt).eventually_ne hM0
  filter_upwards [hσ, hlt, hM'] with q' h1 h2 h3
  have hb : toBall (aimMap e R q') =
      aimPoint (turnAngle R q'.1) (modelRatio e R q'.1 • q'.2) :=
    toBall_ofBall (norm_aimPoint _ _) h2
  obtain ⟨hW, hexp⟩ := aimPoint_snd_div (turnAngle R q'.1) (modelRatio e R q'.1 • q'.2)
  set r' := ‖(aimPoint (turnAngle R q'.1) (modelRatio e R q'.1 • q'.2)).1‖
  have hr' : 0 < r' := by simp [r', aimPoint, norm_exp_ofReal_mul_I]; positivity
  have harg : arg ((toBall (aimMap e R q')).1 * exp (-s₀ * I)) = turnAngle R q'.1 - s₀ := by
    rw [hb, hexp, Complex.real_smul, mul_assoc, ← Complex.exp_add, arg_real_mul _ hr',
      show (turnAngle R q'.1 : ℂ) * I + -s₀ * I = ((turnAngle R q'.1 - s₀ : ℝ) : ℂ) * I by
        push_cast; ring, arg_exp, (toIocMod_eq_self _).2]
    · simp
    have hpi := Real.two_le_pi
    obtain ⟨ha, hb⟩ := abs_lt.1 h1
    simp only [mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, add_zero]
    constructor <;> linarith
  simp only [hKdef, harg, sub_add_cancel, hψl]
  rw [hb, hW, smul_smul, inv_mul_cancel₀ h3, one_smul]

/-! ### The map -/

theorem modelMap_eq (e R : ℝ) :
    modelMap e R = aimMap e R ∘ gainMap ∘ latLong ∘ toBall := rfl

theorem gainMap_latLong_snd_ne_zero_or (hR : 0 < R) {p : ℝ × ℂ} (hp : p ∈ modelNorth)
    (hσ : |turnAngle R (modelLatitude p)| < 2 * Real.pi) :
    (gainMap (latLong (toBall p))).2 ≠ 0 ∨
      Real.cos (turnAngle R (gainMap (latLong (toBall p))).1) < 1 := by
  by_contra! h
  obtain ⟨h2, hc⟩ := h
  rw [gainMap_latLong_fst hp] at hc
  have hs : turnAngle R (modelLatitude p) = turnAngle R 0 := by
    conv_rhs => rw [turnAngle_of_le hR (by simpa using hR.le), Real.arctan_zero]
    obtain ⟨h1, h3⟩ := abs_lt.1 hσ
    exact (Real.cos_eq_one_iff_of_lt_of_lt h1 h3).1 (le_antisymm (Real.cos_le_one _) hc)
  have hf : (gainMap (latLong (toBall p))).1 = (gainMap (0, 0)).1 := by
    rw [gainMap_latLong_fst hp, (bijective_turnAngle hR).1 hs]
    simp [gainMap, spread]
  have he := bijective_gainMap.1 (Prod.ext hf (h2.trans (by simp [gainMap])))
  have hv := congrArg (fun v : ℂ × ℂ => v.1.re) (unLatLong_latLong_toBall hp)
  rw [he] at hv
  simp only [unLatLong, northShare] at hv
  simp at hv
  exact (toBall_re_lt_one p).ne hv.symm

variable {p : ℝ × ℂ}

theorem contDiffAt_modelMap (hR : 0 < R) (hp : p ∈ modelNorth)
    (hσ : |turnAngle R (modelLatitude p)| < 2 * Real.pi)
    (hM : ContDiffAt ℝ ∞ (modelRatio e R) (modelLatitude p))
    (hM0 : modelRatio e R (modelLatitude p) ≠ 0) : ContDiffAt ℝ ∞ (modelMap e R) p := by
  have h := gainMap_latLong_snd_ne_zero_or hR hp hσ
  rw [← gainMap_latLong_fst hp] at hM hM0
  rw [modelMap_eq]
  exact (contDiffAt_aimMap hR hM (h.imp (smul_ne_zero hM0) id)).comp p
    ((contDiff_gainMap.contDiffAt).comp p ((contDiffAt_latLong hp).comp p
      contDiff_toBall.contDiffAt))

/-- **The model is a local diffeomorphism.** -/
theorem bijective_fderiv_modelMap (hR : 0 < R) (hp : p ∈ modelNorth)
    (hσ : |turnAngle R (modelLatitude p)| < 2 * Real.pi)
    (hM : ContDiffAt ℝ ∞ (modelRatio e R) (modelLatitude p))
    (hM0 : modelRatio e R (modelLatitude p) ≠ 0) :
    Function.Bijective (fderiv ℝ (modelMap e R) p) := by
  have h := gainMap_latLong_snd_ne_zero_or hR hp hσ
  rw [← gainMap_latLong_fst hp] at hM hM0
  have hl : DifferentiableAt ℝ (latLong ∘ toBall) p :=
    ((contDiffAt_latLong hp).comp p contDiff_toBall.contDiffAt).differentiableAt (by simp)
  have hg : DifferentiableAt ℝ gainMap (latLong (toBall p)) :=
    contDiff_gainMap.differentiable (by simp) _
  have ha : DifferentiableAt ℝ (aimMap e R) (gainMap (latLong (toBall p))) :=
    (contDiffAt_aimMap hR hM (h.imp (smul_ne_zero hM0) id)).differentiableAt (by simp)
  have hinj : Function.Injective (fderiv ℝ (latLong ∘ toBall) p) := by
    refine injective_fderiv_of_eventually_leftInverse
      (K := ofBall ∘ unLatLong) ?_ hl ?_
    · refine (ContDiffAt.comp (g := ofBall) _ (contDiffAt_ofBall ?_)
        contDiff_unLatLong.contDiffAt).differentiableAt (by simp)
      rw [Function.comp_apply, unLatLong_latLong_toBall hp]
      exact toBall_re_lt_one p
    · filter_upwards [isOpen_modelNorth.mem_nhds hp] with y hy
      rw [Function.comp_apply, Function.comp_apply, unLatLong_latLong_toBall hy, ofBall_toBall]
  refine bijective_of_injective ?_
  rw [modelMap_eq, fderiv_comp p ha (hg.comp p hl), fderiv_comp p hg hl]
  exact (injective_fderiv_aimMap hR hM hM0 h).comp
    ((bijective_fderiv_gainMap _).1.comp hinj)

theorem aimPoint_injective {σ σ' : ℝ} {W W' : ℂ} (h : aimPoint σ W = aimPoint σ' W') :
    exp (σ * I) = exp (σ' * I) ∧ W = W' := by
  obtain ⟨h1, h2⟩ := aimPoint_snd_div σ W
  obtain ⟨h1', h2'⟩ := aimPoint_snd_div σ' W'
  rw [h] at h1 h2
  exact ⟨smul_right_injective ℂ (show ‖(aimPoint σ' W').1‖ ≠ 0 by
    simp [aimPoint, norm_exp_ofReal_mul_I]; positivity) (h2.symm.trans h2'), h1.symm.trans h1'⟩

/-- **The model is one to one in one period.** -/
theorem injOn_modelMap (hR : 0 < R) (hM0 : ∀ f, turnAngle R f ∈ Ico (-Real.pi) Real.pi →
    modelRatio e R f ≠ 0) :
    InjOn (modelMap e R)
      (modelNorth ∩ {p | turnAngle R (modelLatitude p) ∈ Ico (-Real.pi) Real.pi}) := by
  rintro p ⟨hp, hσ⟩ p' ⟨hp', hσ'⟩ h
  have hpi := Real.pi_pos
  have hlt : ∀ p ∈ modelNorth, turnAngle R (modelLatitude p) ∈ Ico (-Real.pi) Real.pi →
      toBall (modelMap e R p) = aimPoint (turnAngle R (gainMap (latLong (toBall p))).1)
        (modelRatio e R (gainMap (latLong (toBall p))).1 • (gainMap (latLong (toBall p))).2) := by
    intro p hp hσ
    refine toBall_ofBall (norm_aimPoint _ _) (aimPoint_re_lt ?_)
    refine (gainMap_latLong_snd_ne_zero_or hR hp (abs_lt.2 ⟨?_, ?_⟩)).imp (smul_ne_zero ?_) id
    · linarith [hσ.1]
    · linarith [hσ.2]
    · rw [gainMap_latLong_fst hp]; exact hM0 _ hσ
  obtain ⟨he, hW⟩ := aimPoint_injective ((hlt p hp hσ).symm.trans
    ((congrArg toBall h).trans (hlt p' hp' hσ')))
  rw [gainMap_latLong_fst hp, gainMap_latLong_fst hp'] at he hW
  have hs : modelLatitude p = modelLatitude p' := by
    obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 he
    have hk' := congrArg Complex.im hk
    simp at hk'
    refine (bijective_turnAngle hR).1 ?_
    rcases le_or_gt k (-1) with hk1 | hk1
    · nlinarith [hσ.1, hσ'.2, (show (k : ℝ) ≤ -1 by exact_mod_cast hk1)]
    rcases le_or_gt 1 k with hk2 | hk2
    · nlinarith [hσ.2, hσ'.1, (show (1 : ℝ) ≤ k by exact_mod_cast hk2)]
    obtain rfl : k = 0 := by omega
    simpa using hk'
  rw [hs] at hW
  have hq : gainMap (latLong (toBall p)) = gainMap (latLong (toBall p')) :=
    Prod.ext (by rw [gainMap_latLong_fst hp, gainMap_latLong_fst hp', hs])
      (smul_right_injective ℂ (hM0 _ hσ') hW)
  have hv := congrArg (ofBall ∘ unLatLong) (bijective_gainMap.1 hq)
  simpa [unLatLong_latLong_toBall hp, unLatLong_latLong_toBall hp', ofBall_toBall] using hv

theorem toBall_fst_ne_zero {t : ℝ × ℂ} (ht : t ∉ crossingCircle) : (toBall t).1 ≠ 0 := by
  intro h
  refine ht ?_
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  set a := (13 - levelOf (‖t.2‖ ^ 2)) / (4 * (1 + t.1 ^ 2)) with ha
  have him' : (toBall t).1.im = a * t.1 := by
    simp only [toBall, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, a]
    ring
  rw [toBall_fst_re] at hre
  have ha1 : a = 1 := by simp at hre; linarith
  rw [him', ha1] at him
  have hu : t.1 = 0 := by simpa using him
  rw [ha, hu, div_eq_iff (by positivity)] at ha1
  have hq : levelOf (‖t.2‖ ^ 2) = 9 := by linarith
  have h9 := levelHeight_levelOf (‖t.2‖ ^ 2)
  rw [hq, levelHeight_of_mem (by norm_num) (by norm_num)] at h9
  exact ⟨hu, by nlinarith [norm_nonneg t.2]⟩

/-- **The model is onto the complement of the circle.** -/
theorem surjOn_modelMap (hR : 0 < R) (hM0 : ∀ f, turnAngle R f ∈ Ico (-Real.pi) Real.pi →
    modelRatio e R f ≠ 0) :
    SurjOn (modelMap e R)
      (modelNorth ∩ {p | turnAngle R (modelLatitude p) ∈ Ico (-Real.pi) Real.pi})
      crossingCircleᶜ := by
  intro t ht
  set ζ := (toBall t).1
  set η := (toBall t).2
  have hζ : ζ ≠ 0 := toBall_fst_ne_zero ht
  set σ := if arg ζ = Real.pi then -Real.pi else arg ζ with hσdef
  have hσ : σ ∈ Ico (-Real.pi) Real.pi := by
    rw [hσdef]
    split_ifs with h
    · exact ⟨le_rfl, by linarith [Real.pi_pos]⟩
    · exact ⟨(neg_pi_lt_arg ζ).le, lt_of_le_of_ne (arg_le_pi ζ) h⟩
  have hexp : ζ = ‖ζ‖ • exp (σ * I) := by
    rw [Complex.real_smul]
    conv_lhs => rw [← norm_mul_exp_arg_mul_I ζ]
    rw [hσdef]
    split_ifs with h
    · rw [h, show ((-Real.pi : ℝ) : ℂ) * I = -(Real.pi * I) by push_cast; ring, exp_neg,
        exp_pi_mul_I]
      norm_num
    · rfl
  have hs := sq_norm_toBall t
  have hn : (√(1 + ‖‖ζ‖⁻¹ • η‖ ^ 2))⁻¹ = ‖ζ‖ := by
    rw [norm_smul, norm_inv, norm_norm, show 1 + (‖ζ‖⁻¹ * ‖η‖) ^ 2 = ‖ζ‖⁻¹ ^ 2 by
      field_simp; linarith, Real.sqrt_sq (inv_nonneg.2 (norm_nonneg ζ)), inv_inv]
  have haim : aimPoint σ (‖ζ‖⁻¹ • η) = toBall t := by
    simp only [aimPoint, hn]
    refine Prod.ext hexp.symm ?_
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hζ), one_smul]
  obtain ⟨f, hf⟩ := (bijective_turnAngle hR).2 σ
  obtain ⟨q, hq⟩ := bijective_gainMap.2 (f, (modelRatio e R f)⁻¹ • ‖ζ‖⁻¹ • η)
  have hre : (unLatLong q).1.re < 1 := by
    have hle : (unLatLong q).1.re ≤ 1 := by
      have hn : 1 ≤ √(1 + q.1 ^ 2) := Real.one_le_sqrt.2 (le_add_of_nonneg_right (sq_nonneg _))
      have hν := northShare_le_one q.2
      simp only [unLatLong, smul_re, add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, smul_eq_mul,
        mul_zero, mul_one, sub_zero, add_zero]
      rw [inv_mul_le_iff₀ (by linarith), mul_one]
      linarith
    refine hle.lt_of_ne fun h1 => ?_
    have h2 : √(1 + q.1 ^ 2) = northShare q.2 := by
      simp only [unLatLong, smul_re, add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, smul_eq_mul,
        mul_zero, mul_one, sub_zero, add_zero] at h1
      rwa [inv_mul_eq_one₀ (Real.sqrt_ne_zero'.2 (by positivity))] at h1
    have hν := northShare_le_one q.2
    have hn : 1 ≤ √(1 + q.1 ^ 2) := Real.one_le_sqrt.2 (le_add_of_nonneg_right (sq_nonneg _))
    have hu : q.2 = 0 := by
      have : northShare q.2 = 1 := by linarith
      rw [northShare, div_eq_one_iff_eq (by positivity)] at this
      exact norm_eq_zero.1 (by nlinarith [norm_nonneg q.2])
    have hx : q.1 = 0 := by
      have : √(1 + q.1 ^ 2) = 1 := by linarith
      rw [Real.sqrt_eq_one] at this
      nlinarith
    rw [Prod.ext hx hu (y := (0, 0))] at hq
    have hf0 : f = 0 := by simpa [gainMap, spread] using (congrArg Prod.fst hq).symm
    have hη : η = 0 := by
      have h3 := congrArg Prod.snd hq
      simp only [gainMap, smul_zero] at h3
      exact ((smul_eq_zero.1 ((smul_eq_zero.1 h3.symm).resolve_left
        (inv_ne_zero (hM0 f (hf ▸ hσ))))).resolve_left (inv_ne_zero (norm_ne_zero_iff.2 hζ)))
    have h4 := congrArg (fun v : ℂ × ℂ => v.1.re) haim
    rw [← hf, hf0, turnAngle_of_le hR (by simpa using hR.le), Real.arctan_zero, hη] at h4
    simp [aimPoint] at h4
    exact (toBall_re_lt_one t).ne h4.symm
  have hnorm : ‖(unLatLong q).1‖ ^ 2 + ‖(unLatLong q).2‖ ^ 2 = 1 := by
    have hp : (0 : ℝ) < 1 + q.1 ^ 2 := by positivity
    simp only [unLatLong, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hp.le,
      ← Complex.normSq_eq_norm_sq, normSq_add_mul_I, northShare]
    have hs : (1 + normSq q.2) ≠ 0 := by linarith [normSq_nonneg q.2]
    field_simp
    ring
  have hb : toBall (ofBall (unLatLong q)) = unLatLong q := toBall_ofBall hnorm hre
  have hnorth : ofBall (unLatLong q) ∈ modelNorth := by
    simp only [modelNorth, mem_ofPred_eq]
    rw [hb, poleDist_unLatLong]
    have hν : -1 < northShare q.2 := by
      rw [northShare, lt_div_iff₀ (by positivity)]; linarith
    have hn : 0 < (√(1 + q.1 ^ 2))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (by positivity))
    simp only [unLatLong, smul_re, add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, smul_eq_mul,
      mul_zero, mul_one, sub_zero, add_zero]
    nlinarith
  have hlat : modelLatitude (ofBall (unLatLong q)) = f := by
    rw [← gainMap_latLong_fst hnorth, hb, latLong_unLatLong, hq]
  refine ⟨ofBall (unLatLong q), ⟨hnorth, ?_⟩, ?_⟩
  · simp only [mem_ofPred_eq]
    rw [hlat, hf]
    exact hσ
  · rw [modelMap, hb, latLong_unLatLong, hq]
    simp only [smul_smul, ← mul_assoc, mul_inv_cancel₀ (hM0 f (hf ▸ hσ)), one_mul, hf, haim,
      ofBall_toBall]

end SeibergWitten.TorsionSide.BallCut

end
