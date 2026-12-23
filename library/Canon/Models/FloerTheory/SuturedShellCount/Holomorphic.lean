/-
The lifts of the holomorphic disks of the crossed diagram of the shell that avoid the outer part.
-/
import Canon.Models.FloerTheory.SuturedShellCount.Lifts
import Canon.Lemmas.FloerAnalysis.NICE.ModelDomain
import Canon.Lemmas.FloerAnalysis.NICE.ModelLocalisation
import Mathlib.Analysis.Complex.OpenMapping

/-!
# Holomorphic disks that avoid the outer regions

The lift of a holomorphic disk is holomorphic.  If the disk avoids the outer regions the lift
stays in `|u| ≤ |cos θ|`, and an open map cannot pass a point of pinching of this set.  So a lift
that starts at `θ = - π / 2` and ends over `i` ends at `π / 2` or at `- 3 π / 2`.

## Main results

* `FloerTheory.SuturedShellCount.differentiableAt_lift`: the lift is holomorphic.
* `FloerTheory.SuturedShellCount.exists_lift_end`: the two possible ends of a lift.
-/

open scoped Manifold ContDiff Topology Real
open Set Metric Complex Filter HeegaardFloer HeegaardFloer.ModelDisk HeegaardFloer.PlaneModel
open Sutured.Shell

noncomputable section

namespace FloerTheory.SuturedShellCount

attribute [local instance] finrank_real_complex_fact'

/-- The lift of a holomorphic disk is complex differentiable inside. -/
theorem differentiableAt_lift {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace Equator 1)}
    (hv : IsHolomorphicDisk 𝓘(ℝ, Fin 1 → ℂ) StandardDisk.smulI v)
    {L : C(closedBall (0 : ℂ) 1, ℂ)} (hL : ∀ z, v z = point (L z)) {z₀ : ℂ}
    (hz₀ : z₀ ∈ ball (0 : ℂ) 1) : DifferentiableAt ℂ (diskExtension L) z₀ := by
  set ℓ := diskExtension L with hℓ
  have hg : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (Subtype.val : Equator → ℂ) univ :=
    (contMDiff_subtype_val (n := ω)).contMDiffOn.mdifferentiableOn (by simp)
  have hp := FloerAnalysis.NICE.differentiableAt_sum_points hv hz₀ isOpen_univ hg
    fun _ _ => mem_univ _
  have hcl : ∀ z ∈ closedBall (0 : ℂ) 1, diskExtension v z = point (ℓ z) := fun z hz => by
    simp only [hℓ, diskExtension, dif_pos hz, hL]
  have hexp : DifferentiableAt ℂ (fun z => Complex.exp (ℓ z)) z₀ := by
    refine hp.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hz₀] with z hz
    rw [hcl z (ball_subset_closedBall hz)]
    simp [point, SymmetricProductSpace.points_mk, expPoint]
  have hc : ContinuousAt ℓ z₀ := (MultiplicityUnique.continuousOn_diskExtension L).continuousAt
    (mem_of_superset (isOpen_ball.mem_nhds hz₀) ball_subset_closedBall)
  have hev : ℓ =ᶠ[𝓝 z₀]
      fun z => ℓ z₀ + Complex.log (Complex.exp (ℓ z) / Complex.exp (ℓ z₀)) := by
    filter_upwards [hc.preimage_mem_nhds (ball_mem_nhds (ℓ z₀) Real.pi_pos)] with z hz
    rw [mem_preimage, mem_ball, dist_eq_norm] at hz
    have h := (Complex.abs_im_le_norm (ℓ z - ℓ z₀)).trans_lt hz
    rw [abs_lt] at h
    rw [← Complex.exp_sub, Complex.log_exp h.1 h.2.le]
    ring
  refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
  refine (differentiableAt_const _).add ((hexp.div_const _).clog ?_)
  simp

/-- The imaginary part of an open map into the set `|u| ≤ |cos θ|` does not pass a zero of the
cosine. -/
theorem im_sub_mul_nonneg {ℓ : ℂ → ℂ} (hc : ContinuousOn ℓ (closedBall 0 1))
    (hd : DifferentiableOn ℂ ℓ (ball 0 1))
    (hK : ∀ z ∈ ball (0 : ℂ) 1, |(ℓ z).re| ≤ |Real.cos (ℓ z).im|) {c : ℝ} (h0 : Real.cos c = 0)
    {a b : ℂ} (ha : a ∈ closedBall (0 : ℂ) 1) (hb : b ∈ closedBall (0 : ℂ) 1) :
    0 ≤ ((ℓ a).im - c) * ((ℓ b).im - c) := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨a', ha', b', hb', hlt'⟩ : ∃ a' ∈ ball (0 : ℂ) 1, ∃ b' ∈ ball (0 : ℂ) 1,
      ((ℓ a').im - c) * ((ℓ b').im - c) < 0 := by
    have hcball : ball (0 : ℂ) 1 ⊆ closedBall 0 1 := ball_subset_closedBall
    have hcl : ∀ x ∈ closedBall (0 : ℂ) 1, (𝓝[ball 0 1] x).NeBot := fun x hx =>
      mem_closure_iff_nhdsWithin_neBot.1 (by rwa [closure_ball _ one_ne_zero])
    have := hcl a ha
    have := hcl b hb
    have hg : ∀ x ∈ closedBall (0 : ℂ) 1, Tendsto (fun z => (ℓ z).im - c) (𝓝[ball 0 1] x)
        (𝓝 ((ℓ x).im - c)) := fun x hx =>
      ((Complex.continuous_im.continuousAt.tendsto.comp
        ((hc x hx).mono hcball)).sub_const c)
    rcases mul_neg_iff.1 hlt with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨a', e1, ha'⟩ := (((hg a ha).eventually (Ioi_mem_nhds h1)).and
        self_mem_nhdsWithin).exists
      obtain ⟨b', e2, hb'⟩ := (((hg b hb).eventually (Iio_mem_nhds h2)).and
        self_mem_nhdsWithin).exists
      exact ⟨a', ha', b', hb', mul_neg_of_pos_of_neg e1 e2⟩
    · obtain ⟨a', e1, ha'⟩ := (((hg a ha).eventually (Iio_mem_nhds h1)).and
        self_mem_nhdsWithin).exists
      obtain ⟨b', e2, hb'⟩ := (((hg b hb).eventually (Ioi_mem_nhds h2)).and
        self_mem_nhdsWithin).exists
      exact ⟨a', ha', b', hb', mul_neg_of_neg_of_pos e1 e2⟩
  have hf : ContinuousOn (fun z => (ℓ z).im - c) (ball 0 1) :=
    ((Complex.continuous_im.comp_continuousOn hc).sub continuousOn_const).mono
      ball_subset_closedBall
  obtain ⟨z, hz, hz0⟩ : ∃ z ∈ ball (0 : ℂ) 1, (ℓ z).im - c = 0 := by
    have hp := ((convex_ball (0 : ℂ) 1).isPreconnected.image _ hf)
    rcases mul_neg_iff.1 hlt' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hp.Icc_subset (mem_image_of_mem _ hb') (mem_image_of_mem _ ha')
        ⟨h2.le, h1.le⟩
    · exact hp.Icc_subset (mem_image_of_mem _ ha') (mem_image_of_mem _ hb')
        ⟨h1.le, h2.le⟩
  rcases (hd.analyticOnNhd isOpen_ball).is_constant_or_isOpen
    (convex_ball (0 : ℂ) 1).isPreconnected with ⟨k, hk⟩ | hopen
  · rw [hk a' ha', hk b' hb'] at hlt'
    exact absurd hlt' (not_lt.2 (mul_self_nonneg _))
  · obtain ⟨ε, hε, hεs⟩ := Metric.isOpen_iff.1 (hopen _ subset_rfl isOpen_ball) (ℓ z)
      (mem_image_of_mem _ hz)
    obtain ⟨w, hw, hwe⟩ := hεs (show ℓ z + ((ε / 2 : ℝ) : ℂ) ∈ ball (ℓ z) ε by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      linarith)
    have hzre : (ℓ z).re = 0 := by
      have h := hK z hz
      rw [show (ℓ z).im = c by linarith, h0, abs_zero] at h
      exact abs_nonpos_iff.1 h
    have h := hK w hw
    rw [hwe] at h
    simp only [add_re, add_im, ofReal_re, ofReal_im, add_zero, hzre, zero_add,
      show (ℓ z).im = c by linarith, h0, abs_zero] at h
    linarith [abs_nonpos_iff.1 h]

/-- **The ends of a lift.**  A holomorphic disk from `- i` to `i` whose class has multiplicity
zero where `|u| > |cos θ|` has a lift from `- π / 2` to `π / 2` or to `- 3 π / 2`. -/
theorem exists_lift_end {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace Equator 1)}
    (hW : IsWhitneyDisk (torus lowerSet) (torus upperSet) (point (((-(π / 2) : ℝ) : ℂ) * I))
      (point ((π / 2 : ℝ) * I)) v)
    (hv : IsHolomorphicDisk 𝓘(ℝ, Fin 1 → ℂ) StandardDisk.smulI v)
    (h0 : ∀ p : Equator, |cosArg (p : ℂ)| < |logRadius (p : ℂ)| →
      HasClassMultiplicity SymmetricProductSpace.mk lowerSet upperSet p
        (Quot.mk _ ⟨v, hW⟩ : WhitneyClass (torus lowerSet) (torus upperSet) _ _) 0) :
    ∃ L : C(closedBall (0 : ℂ) 1, ℂ), (∀ z, v z = point (L z)) ∧
      (∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = -I → L z = ((-(π / 2) : ℝ) : ℂ) * I) ∧
      ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = I →
        L z = (π / 2 : ℝ) * I ∨ L z = ((-(3 * π / 2) : ℝ) : ℂ) * I := by
  obtain ⟨L, hL, hL₀⟩ := exists_lift v hW.1
  refine ⟨L, hL, hL₀, fun z hz => ?_⟩
  have hK : ∀ w, |(L w).re| ≤ |Real.cos (L w).im| := by
    intro w
    by_contra hlt
    rw [not_le, ← logRadius_expPoint, ← cosArg_expPoint] at hlt
    have hoff : expPoint (L w) ∈ FloerAnalysis.offCurves lowerSet upperSet := by
      simp only [upperSet_eq, FloerAnalysis.offCurves, FloerAnalysis.curveUnion, iUnion_const, mem_compl_iff,
       
        mem_union, expPoint_mem_range_iff, not_or]
      rw [logRadius_expPoint, cosArg_expPoint] at hlt
      constructor <;> intro h <;> simp [h] at hlt
    refine (FloerAnalysis.NICE.hasClassMultiplicity_zero_iff hv hW hoff).1 (h0 _ hlt) w ?_
    rw [hL]
    exact SymmetricProductSpace.mem_points_mk.2 ⟨0, rfl⟩
  obtain ⟨m, hm⟩ := point_eq_iff.1 ((hL z).symm.trans (hW.2.1 z hz))
  set ℓ := diskExtension L
  have hℓ : ∀ w : closedBall (0 : ℂ) 1, ℓ w = L w := fun w => by simp [ℓ, diskExtension, w.2]
  have key : ∀ c, Real.cos c = 0 → 0 ≤ (-(π / 2) - c) * (π / 2 + m * (2 * π) - c) := by
    intro c hc
    have h := im_sub_mul_nonneg (MultiplicityUnique.continuousOn_diskExtension L)
      (fun w hw => (differentiableAt_lift hv hL hw).differentiableWithinAt)
      (fun w hw => by
        have := hK ⟨w, ball_subset_closedBall hw⟩
        rwa [← hℓ ⟨w, ball_subset_closedBall hw⟩] at this) hc
      (circlePt (-(π / 2))).2 z.2
    change 0 ≤ ((ℓ (circlePt (-(π / 2)) : ℂ)).im - c) * ((ℓ (z : ℂ)).im - c) at h
    rw [hℓ (circlePt (-(π / 2))), hℓ z, hL₀ _ coe_circlePt_neg_pi_div_two, hm] at h
    simpa using h
  have hm₀ : m ≤ 0 := by
    by_contra hpos
    have h' : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    have := key (π / 2) Real.cos_pi_div_two
    nlinarith [Real.pi_pos, mul_pos Real.pi_pos Real.pi_pos]
  have hm₁ : -1 ≤ m := by
    by_contra hneg
    have h' : (m : ℝ) ≤ -2 := by exact_mod_cast (by omega : m ≤ -2)
    have := key (-(π / 2) - π) (by rw [Real.cos_sub_pi, Real.cos_neg, Real.cos_pi_div_two, neg_zero])
    nlinarith [Real.pi_pos, mul_pos Real.pi_pos Real.pi_pos]
  rcases (show m = 0 ∨ m = -1 by omega) with rfl | rfl
  · left
    rw [hm]
    simp
  · right
    rw [hm]
    push_cast
    ring

end FloerTheory.SuturedShellCount
