/-
The annulus between the image of a round circle in a chart of the plane and a curve around it.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.RadialAnnulus
import Canon.Lemmas.Skein.ChebyshevFrobenius.RadialGraph
import Canon.Lemmas.Skein.ChebyshevFrobenius.SmallCircle
import Canon.Lemmas.Skein.FiniteGeneration.BallEngulf
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# The annulus in the planar model

Let `h` be an injective local diffeomorphism of the disc of radius `3 / 2` of the plane and `C`
a smooth closed curve in the open unit disc which goes once around the image of a closed disc of
radius `r₃ > 1`: it has greater norm than the points of that image, it turns with the angle
around the point `h 0` and it is transverse to the rays from `h 0`.  Then the image of the round
circle of a radius `r₁`, `1 < r₁ < r₃`, and the curve `C` cobound a smooth annulus in the
complement of the image of the closed unit disc in the open unit disc.

## Main statements

* `Skein.KCF.exists_planar_annulus`: the statement above.
* `Skein.KCF.ne_add_mul_exp_of_norm_lt`: if the image of a round circle is a radial graph about
  `h 0`, the image of the open disc it bounds lies below the graph.

A diffeomorphism `S` of the plane squeezes the chart towards its centre, `S (h x) = h (μ x)`, and
fixes the points of the curve.  For small `μ` the image of the circle of radius `μ r₁` is a radial
graph about `h 0`, as is `C`, and the first graph lies below the second one; the annulus is the
image under the inverse of `S` of the radial annulus between the two graphs.  The height of the
radial annulus is reparametrised off the strip `0 ≤ t ≤ 1` so as to stay in a slightly larger
annulus, which still misses the image of the closed disc of radius `μ`.
-/

open scoped Manifold ContDiff
open Set Metric Complex

noncomputable section

namespace Skein.KCF

/-- A continuous periodic real function attains its minimum. -/
theorem exists_forall_le_of_periodic {f : ℝ → ℝ} (hf : Continuous f) {T : ℝ} (hT : 0 < T)
    (hper : Function.Periodic f T) : ∃ x₀, ∀ x, f x₀ ≤ f x := by
  obtain ⟨x₀, -, hx₀⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hT.le) hf.continuousOn
  refine ⟨x₀, fun x => ?_⟩
  obtain ⟨y, hy, hxy⟩ := hper.exists_mem_Ico₀ hT x
  rw [hxy]
  exact hx₀ (Ico_subset_Icc_self hy)

/-- A continuous function of period `2π` of the argument is continuous off the origin. -/
theorem continuousAt_comp_arg {R : ℝ → ℝ} (hR : Continuous R)
    (hper : ∀ ψ, R (ψ + 2 * Real.pi) = R ψ) {z : ℂ} (hz : z ≠ 0) :
    ContinuousAt (fun z : ℂ => R (Complex.arg z)) z := by
  have hp : Function.Periodic R (2 * Real.pi) := hper
  have hlift : Continuous (hp.lift : Real.Angle → ℝ) := by
    refine continuous_quot_lift _ hR
  exact hlift.continuousAt.comp (Complex.continuousAt_arg_coe_angle hz)

/-- Let `h` be continuous and injective on a ball about the origin and suppose that the image of
the sphere of radius `s` contains the radial graph `ψ ↦ h 0 + R ψ e^{iψ}` of a continuous positive
function `R` of period `2π`.  Then the image of the open ball of radius `s` lies below the graph:
it has no point `h 0 + ρ e^{iψ}` with `R ψ ≤ ρ`. -/
theorem ne_add_mul_exp_of_norm_lt {h : ℂ → ℂ} {ρ₀ : ℝ} (hcont : ContinuousOn h (ball 0 ρ₀))
    (hinj : InjOn h (ball 0 ρ₀)) {s : ℝ} (hs : s < ρ₀) {R : ℝ → ℝ} (hR : Continuous R)
    (hper : ∀ ψ, R (ψ + 2 * Real.pi) = R ψ) (hpos : ∀ ψ, 0 < R ψ)
    (hgraph : ∀ ψ : ℝ, h 0 + (R ψ : ℂ) * Complex.exp (ψ * Complex.I) ∈ h '' sphere 0 s)
    {x : ℂ} (hx : ‖x‖ < s) {ψ ρ : ℝ} (hρ : R ψ ≤ ρ) :
    h x ≠ h 0 + (ρ : ℂ) * Complex.exp (ψ * Complex.I) := by
  intro heq
  have hs0 : 0 < s := (norm_nonneg x).trans_lt hx
  have hρ0 : 0 < ρ := (hpos ψ).trans_le hρ
  -- the points `t • x` stay in the open ball of radius `s`
  have hball : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * x ∈ ball (0 : ℂ) ρ₀ := by
    intro t ht
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    nlinarith [norm_nonneg x, ht.2]
  have hx0 : x ≠ 0 := by
    rintro rfl
    have : (ρ : ℂ) * Complex.exp (ψ * Complex.I) = 0 := by simpa using heq.symm
    rcases mul_eq_zero.1 this with h1 | h1
    · exact hρ0.ne' (by exact_mod_cast h1)
    · exact Complex.exp_ne_zero _ h1
  set w : ℝ → ℂ := fun t => h ((t : ℂ) * x) - h 0 with hw
  have hwc : ContinuousOn w (Icc 0 1) :=
    (hcont.comp (by fun_prop) hball).sub continuousOn_const
  have hw0 : w 0 = 0 := by simp [hw]
  have hwne : ∀ t ∈ Icc (0 : ℝ) 1, t ≠ 0 → w t ≠ 0 := by
    intro t ht ht0 h0
    have h1 : h ((t : ℂ) * x) = h 0 := sub_eq_zero.1 h0
    have h2 := hinj (hball t ht) (mem_ball_self (hs0.trans hs)) h1
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact ht0 (by exact_mod_cast h3)
    · exact hx0 h3
  -- the minimum of `R` and a point near `0` below it
  obtain ⟨φ₀, hφ₀⟩ := exists_forall_le_of_periodic hR Real.two_pi_pos hper
  obtain ⟨δ, hδ, hδw⟩ := Metric.continuousWithinAt_iff.1
    (hwc 0 (left_mem_Icc.2 zero_le_one)) (R φ₀) (hpos φ₀)
  set t₀ : ℝ := min 1 (δ / 2) with ht₀
  have ht₀pos : 0 < t₀ := lt_min one_pos (by positivity)
  have ht₀le : t₀ ≤ 1 := min_le_left _ _
  have ht₀mem : t₀ ∈ Icc (0 : ℝ) 1 := ⟨ht₀pos.le, ht₀le⟩
  have hwt₀ : ‖w t₀‖ < R φ₀ := by
    have := hδw ht₀mem (by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht₀pos]
      exact (min_le_right _ _).trans_lt (by linarith))
    rwa [hw0, dist_zero_right] at this
  -- the function `‖w‖ - R (arg w)` changes sign on `[t₀, 1]`
  set F : ℝ → ℝ := fun t => ‖w t‖ - R (Complex.arg (w t)) with hF
  have hFc : ContinuousOn F (Icc t₀ 1) := by
    have hsub : Icc t₀ 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left ht₀pos.le
    refine (hwc.mono hsub).norm.sub fun t ht => ?_
    exact (continuousAt_comp_arg hR hper
      (hwne t (hsub ht) (ht₀pos.trans_le ht.1).ne')).comp_continuousWithinAt
      ((hwc.mono hsub) t ht)
  have hF0 : F t₀ < 0 := by
    have := hφ₀ (Complex.arg (w t₀))
    simp only [hF]
    linarith
  have hw1 : w 1 = (ρ : ℂ) * Complex.exp (ψ * Complex.I) := by
    simp only [hw, Complex.ofReal_one, one_mul, heq, add_sub_cancel_left]
  have hn1 : ‖w 1‖ = ρ := by
    rw [hw1, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hρ0.le]
  have hF1 : 0 ≤ F 1 := by
    have h1 := Complex.norm_mul_exp_arg_mul_I (w 1)
    rw [hn1] at h1
    have h2 : Complex.exp (Complex.arg (w 1) * Complex.I) = Complex.exp (ψ * Complex.I) := by
      have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ0.ne'
      exact mul_left_cancel₀ hρc (h1.trans hw1)
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
    have h3 : Complex.arg (w 1) = ψ + n * (2 * Real.pi) := by
      have h4 : ((Complex.arg (w 1) : ℝ) : ℂ) = ((ψ + n * (2 * Real.pi) : ℝ) : ℂ) := by
        have hI : Complex.I ≠ 0 := Complex.I_ne_zero
        apply mul_right_cancel₀ hI
        rw [hn]
        push_cast
        ring
      exact_mod_cast h4
    have hp : Function.Periodic R (2 * Real.pi) := hper
    have h5 : R (Complex.arg (w 1)) = R ψ := by
      rw [h3]
      exact hp.int_mul n ψ
    simp only [hF]
    rw [hn1, h5]
    linarith
  obtain ⟨t₁, ht₁, hFt₁⟩ := intermediate_value_Icc ht₀le hFc ⟨hF0.le, hF1⟩
  -- at the zero `t₁` the point `h (t₁ • x)` is on the graph
  have ht₁mem : t₁ ∈ Icc (0 : ℝ) 1 := ⟨ht₀pos.le.trans ht₁.1, ht₁.2⟩
  have h6 : h ((t₁ : ℂ) * x) =
      h 0 + (R (Complex.arg (w t₁)) : ℂ) * Complex.exp (Complex.arg (w t₁) * Complex.I) := by
    have h7 : ‖w t₁‖ = R (Complex.arg (w t₁)) := by
      simp only [hF] at hFt₁
      linarith
    rw [← h7, Complex.norm_mul_exp_arg_mul_I]
    simp [hw]
  obtain ⟨y, hy, hyx⟩ := hgraph (Complex.arg (w t₁))
  rw [← h6] at hyx
  have hy' : y ∈ ball (0 : ℂ) ρ₀ := by
    rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hy]
    exact hs
  have h8 := hinj hy' (hball t₁ ht₁mem) hyx
  have h9 : ‖y‖ = s := mem_sphere_zero_iff_norm.1 hy
  rw [h8, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht₁mem.1] at h9
  nlinarith [norm_nonneg x, ht₁mem.2]

/-- **The annulus in the planar model.**  Let `h` be an injective local diffeomorphism of the disc
of radius `3 / 2` into the plane, `1 < r₁ < r₃ < 3 / 2`, and `C` a smooth closed curve of period
`2π` in the open unit disc, of norm greater than the norms of the points `h x`, `‖x‖ ≤ r₃`, which
turns with the angle around `h 0` and is transverse to the rays from `h 0`.  Then
`h '' sphere 0 r₁` and the image of `C` cobound a smooth annulus in
`ball 0 1 \ h '' closedBall 0 1`: there is a smooth map `G` of the plane, of period `1` in the
first variable, with values in that set, which on the strip `0 ≤ t ≤ 1` is an immersion, injective
up to the period, with the two curves as the levels `0` and `1`. -/
theorem exists_planar_annulus {h : ℂ → ℂ}
    (hloc : ∀ z ∈ ball (0 : ℂ) (3 / 2), IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ h z)
    (hinj : InjOn h (ball (0 : ℂ) (3 / 2)))
    {r₁ r₃ : ℝ} (hr₁ : 1 < r₁) (h13 : r₁ < r₃) (hr₃ : r₃ < 3 / 2)
    {C : ℝ → ℂ} (hC : ContDiff ℝ ∞ C) (hper : ∀ θ, C (θ + 2 * Real.pi) = C θ)
    (hC1 : ∀ θ, ‖C θ‖ < 1) (hCout : ∀ θ x, ‖x‖ ≤ r₃ → ‖h x‖ < ‖C θ‖)
    (hre : ∀ θ : ℝ, 0 < ((C θ - h 0) * Complex.exp (-(θ * Complex.I))).re)
    (htr : ∀ θ : ℝ, 0 < ((starRingEnd ℂ) (C θ - h 0) * deriv C θ).im) :
    ∃ G : ℝ × ℝ → ℂ, ContDiff ℝ ∞ G ∧ (∀ s t, G (s + 1, t) = G (s, t)) ∧
      (∀ p, G p ∈ ball (0 : ℂ) 1 \ h '' closedBall 0 1) ∧
      (∀ s t, t ∈ Icc (0 : ℝ) 1 → Function.Injective (fderiv ℝ G (s, t))) ∧
      (∀ s t s' t', t ∈ Icc (0 : ℝ) 1 → t' ∈ Icc (0 : ℝ) 1 → G (s, t) = G (s', t') →
        t = t' ∧ ∃ k : ℤ, s' = s + k) ∧
      (range fun s => G (s, 0)) = h '' sphere 0 r₁ ∧ (range fun s => G (s, 1)) = range C := by
  have hcont : ContinuousOn h (ball 0 (3 / 2)) := fun z hz =>
    (hloc z hz).contMDiffAt.continuousAt.continuousWithinAt
  have hcd : ContDiffOn ℝ ∞ h (ball 0 (3 / 2)) := fun z hz =>
    (contMDiffAt_iff_contDiffAt.1 (hloc z hz).contMDiffAt).contDiffWithinAt
  have h0mem : (0 : ℂ) ∈ ball (0 : ℂ) (3 / 2) := mem_ball_self (by norm_num)
  have hr₁pos : 0 < r₁ := by linarith
  -- the outer curve is a radial graph about `h 0`
  obtain ⟨R₁, hR₁, hR₁per, hR₁pos, hR₁range⟩ := exists_radial_of_transverse hC hper hre htr
  -- the gap between the image of the closed ball of radius `r₃` and the outer curve
  obtain ⟨θ₀, hθ₀⟩ := exists_forall_le_of_periodic (f := fun θ => ‖C θ‖) hC.continuous.norm
    Real.two_pi_pos fun θ => congrArg norm (hper θ)
  obtain ⟨x₀, hx₀, hx₀max⟩ := (isCompact_closedBall (0 : ℂ) r₃).exists_isMaxOn
    (nonempty_closedBall.2 (by linarith)) (hcont.mono (closedBall_subset_ball hr₃)).norm
  have hgap : ‖h x₀‖ < ‖C θ₀‖ := hCout θ₀ x₀ (mem_closedBall_zero_iff.1 hx₀)
  set ε₀ : ℝ := 1 - (‖h x₀‖ + ‖C θ₀‖) / 2 with hε₀def
  have hε₀ : ∀ x : ℂ, ‖x‖ ≤ r₃ → ‖h x‖ ≤ 1 - ε₀ := by
    intro x hx
    have h1 : ‖h x‖ ≤ ‖h x₀‖ := hx₀max (mem_closedBall_zero_iff.2 hx)
    rw [hε₀def]
    linarith
  have hCε : ∀ θ, 1 - ε₀ < ‖C θ‖ := by
    intro θ
    have h1 : ‖C θ₀‖ ≤ ‖C θ‖ := hθ₀ θ
    rw [hε₀def]
    linarith
  -- the small circles in the chart are transverse to the rays from `h 0`
  obtain ⟨L, hL⟩ := BallEngulf.exists_hasStrictFDerivAt (hloc 0 h0mem)
  obtain ⟨u, e, hu, he, s₀, hs₀, hs₀ρ, hT⟩ :=
    exists_forall_transverse_small_circle (by norm_num : (0 : ℝ) < 3 / 2) hcd hL.hasFDerivAt
  -- the factor of the squeeze
  obtain ⟨ψ₁, hψ₁⟩ := exists_forall_le_of_periodic hR₁.continuous Real.two_pi_pos hR₁per
  obtain ⟨δ, hδ, hδh⟩ := Metric.continuousAt_iff.1
    (hcont.continuousAt (isOpen_ball.mem_nhds h0mem)) (R₁ ψ₁) (hR₁pos ψ₁)
  set μ : ℝ := min (1 / 2) (min (s₀ / (2 * r₁)) (δ / (2 * r₁))) with hμdef
  have hμ : 0 < μ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hμ1 : μ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  set s : ℝ := μ * r₁ with hsdef
  have hs : 0 < s := mul_pos hμ hr₁pos
  have hss₀ : s < s₀ := by
    have h1 : μ ≤ s₀ / (2 * r₁) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : μ * r₁ ≤ s₀ / (2 * r₁) * r₁ := mul_le_mul_of_nonneg_right h1 hr₁pos.le
    have h3 : s₀ / (2 * r₁) * r₁ = s₀ / 2 := by field_simp
    rw [hsdef]
    linarith
  have hsδ : s < δ := by
    have h1 : μ ≤ δ / (2 * r₁) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : μ * r₁ ≤ δ / (2 * r₁) * r₁ := mul_le_mul_of_nonneg_right h1 hr₁pos.le
    have h3 : δ / (2 * r₁) * r₁ = δ / 2 := by field_simp
    rw [hsdef]
    linarith
  have hμs : μ < s := by
    rw [hsdef]
    nlinarith
  have hs32 : s < 3 / 2 := hss₀.trans hs₀ρ
  have hsr₃ : s ≤ r₃ := by
    rw [hsdef]
    nlinarith
  -- the image of the circle of radius `s` is a radial graph about `h 0`
  obtain ⟨hcre, hctr⟩ := hT s hs hss₀
  have hnorm : ∀ θ : ℝ, ‖(s : ℂ) * u * Complex.exp (e * θ * Complex.I)‖ = s := by
    intro θ
    rw [norm_mul, norm_mul, hu, Complex.norm_real, Real.norm_of_nonneg hs.le, mul_one,
      ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hc : ContDiff ℝ ∞ fun θ : ℝ => h (s * u * Complex.exp (e * θ * Complex.I)) := by
    refine hcd.comp_contDiff
      (f := fun θ : ℝ => (s : ℂ) * u * Complex.exp (e * θ * Complex.I)) ?_ fun θ => ?_
    · exact contDiff_const.mul (Complex.contDiff_exp.comp
        ((contDiff_const.mul Complex.ofRealCLM.contDiff).mul contDiff_const))
    · rw [mem_ball_zero_iff, hnorm]
      exact hs32
  have hcper : ∀ θ : ℝ, h (s * u * Complex.exp (e * (θ + 2 * Real.pi : ℝ) * Complex.I)) =
      h (s * u * Complex.exp (e * θ * Complex.I)) := by
    intro θ
    congr 2
    refine Complex.exp_eq_exp_iff_exists_int.2 ?_
    rcases he with rfl | rfl
    · exact ⟨1, by push_cast; ring⟩
    · exact ⟨-1, by push_cast; ring⟩
  have hcrange : (range fun θ : ℝ => h (s * u * Complex.exp (e * θ * Complex.I))) =
      h '' sphere 0 s := by
    ext y
    constructor
    · rintro ⟨θ, rfl⟩
      exact ⟨_, mem_sphere_zero_iff_norm.2 (hnorm θ), rfl⟩
    · rintro ⟨x, hx, rfl⟩
      have hx' : ‖x‖ = s := mem_sphere_zero_iff_norm.1 hx
      have hu0 : u ≠ 0 := by
        rintro rfl
        simp at hu
      have hsu : (s : ℂ) * u ≠ 0 := mul_ne_zero (by exact_mod_cast hs.ne') hu0
      have h1 : ‖x / ((s : ℂ) * u)‖ = 1 := by
        rw [norm_div, norm_mul, hu, Complex.norm_real, Real.norm_of_nonneg hs.le, mul_one, hx',
          div_self hs.ne']
      obtain ⟨φ, hφ⟩ := (Complex.norm_eq_one_iff _).1 h1
      refine ⟨e * φ, ?_⟩
      have he2 : (e : ℂ) * ((e * φ : ℝ) : ℂ) = φ := by
        rcases he with rfl | rfl <;> push_cast <;> ring
      simp only
      rw [he2, hφ, mul_comm, div_mul_cancel₀ _ hsu]
  obtain ⟨R₀, hR₀, hR₀per, hR₀pos, hR₀range⟩ := exists_radial_of_transverse hc hcper hcre hctr
  rw [hcrange] at hR₀range
  have hgraph₀ : ∀ ψ : ℝ,
      h 0 + (R₀ ψ : ℂ) * Complex.exp (ψ * Complex.I) ∈ h '' sphere 0 s := fun ψ => by
    rw [hR₀range]
    exact ⟨ψ, rfl⟩
  have hgraph₁ : ∀ ψ : ℝ, h 0 + (R₁ ψ : ℂ) * Complex.exp (ψ * Complex.I) ∈ range C := fun ψ => by
    rw [hR₁range]
    exact ⟨ψ, rfl⟩
  -- the inner graph is below the outer graph
  have hlt : ∀ ψ, R₀ ψ < R₁ ψ := by
    intro ψ
    obtain ⟨x, hx, hxe⟩ := hgraph₀ ψ
    have h1 : dist (h x) (h 0) < R₁ ψ₁ := hδh (by
      rw [dist_zero_right, mem_sphere_zero_iff_norm.1 hx]
      exact hsδ)
    rw [hxe, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (hR₀pos ψ).le] at h1
    exact h1.trans_le (hψ₁ ψ)
  have hpos : ∀ σ t : ℝ, t ∈ Icc (0 : ℝ) 1 →
      0 < (1 - t) * R₀ (2 * Real.pi * σ) + t * R₁ (2 * Real.pi * σ) := by
    intro σ t ht
    nlinarith [hlt (2 * Real.pi * σ), hR₀pos (2 * Real.pi * σ), ht.1]
  -- the squeeze
  obtain ⟨S, S', hS, hS', hS'S, hSS', hSid, hS'id, hSh, hS'h⟩ :=
    BallEngulf.exists_chartSqueeze (fun x => hloc x.1 x.2) hinj hμ hμ1 hr₁pos h13 hr₃ hε₀
  have hε₀pos : 0 < ε₀ := by
    have h1 := hC1 θ₀
    have h2 := hCε θ₀
    linarith
  have hS'ball : ∀ y : ℂ, ‖y‖ < 1 → ‖S' y‖ < 1 := by
    intro y hy
    by_cases h1 : 1 - ε₀ < ‖y‖
    · rw [hS'id y h1]
      exact hy
    · by_contra h2
      have h3 : 1 - ε₀ < ‖S' y‖ := by linarith [not_lt.1 h2]
      have h4 := hSid (S' y) h3
      rw [hSS'] at h4
      rw [← h4] at h3
      exact h1 h3
  -- the image of the open ball of radius `s` is below the inner graph
  have hin : ∀ x : ℂ, ‖x‖ < s → ∀ ψ ρ : ℝ, R₀ ψ ≤ ρ →
      h x ≠ h 0 + (ρ : ℂ) * Complex.exp (ψ * Complex.I) := fun x hx ψ ρ hρ =>
    ne_add_mul_exp_of_norm_lt hcont hinj hs32 hR₀.continuous hR₀per hR₀pos hgraph₀ hx hρ
  -- the radial annulus between the graphs, in the coordinates (angle, height)
  set P : ℝ × ℝ → ℂ := fun q => h 0 + (((1 - q.2) * R₀ q.1 + q.2 * R₁ q.1 : ℝ) : ℂ) *
    Complex.exp ((q.1 : ℂ) * Complex.I) with hPdef
  have hRA : ∀ σ t : ℝ, radialAnnulus (h 0) R₀ R₁ (σ, t) = P (2 * Real.pi * σ, t) :=
    fun σ t => rfl
  have hPc : Continuous P := by
    have h1 := hR₀.continuous
    have h2 := hR₁.continuous
    fun_prop
  have hPper : ∀ ψ t : ℝ, P (ψ + 2 * Real.pi, t) = P (ψ, t) := by
    intro ψ t
    simp only [hPdef, hR₀per, hR₁per]
    congr 2
    exact Complex.exp_eq_exp_iff_exists_int.2 ⟨1, by push_cast; ring⟩
  have hKU : ∀ ψ t : ℝ, t ∈ Icc (0 : ℝ) 1 →
      P (ψ, t) ∈ ball (0 : ℂ) 1 \ h '' closedBall 0 μ := by
    intro ψ t ht
    constructor
    · have h1 : h 0 + (R₀ ψ : ℂ) * Complex.exp (ψ * Complex.I) ∈ ball (0 : ℂ) 1 := by
        obtain ⟨x, hx, hxe⟩ := hgraph₀ ψ
        rw [← hxe, mem_ball_zero_iff]
        exact (hCout 0 x (by rw [mem_sphere_zero_iff_norm.1 hx]; exact hsr₃)).trans (hC1 0)
      have h2 : h 0 + (R₁ ψ : ℂ) * Complex.exp (ψ * Complex.I) ∈ ball (0 : ℂ) 1 := by
        obtain ⟨θ, hθ⟩ := hgraph₁ ψ
        rw [← hθ, mem_ball_zero_iff]
        exact hC1 θ
      have h3 := convex_ball (0 : ℂ) 1 h1 h2 (sub_nonneg.2 ht.2) ht.1 (by ring)
      convert h3 using 1
      simp only [hPdef, Complex.real_smul]
      push_cast
      ring
    · rintro ⟨x, hx, hxe⟩
      refine hin x ((mem_closedBall_zero_iff.1 hx).trans_lt hμs) ψ
        ((1 - t) * R₀ ψ + t * R₁ ψ) ?_ hxe
      nlinarith [hlt ψ, ht.1]
  -- a margin for the height
  have hQ : IsClosed (h '' closedBall (0 : ℂ) μ) :=
    ((isCompact_closedBall (0 : ℂ) μ).image_of_continuousOn
      (hcont.mono (closedBall_subset_ball (by linarith)))).isClosed
  have hUopen : IsOpen (P ⁻¹' (ball (0 : ℂ) 1 \ h '' closedBall 0 μ)) :=
    (isOpen_ball.sdiff hQ).preimage hPc
  obtain ⟨η, hη, hthick⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) 1)).exists_cthickening_subset_open hUopen
    (fun q hq => hKU q.1 q.2 hq.2)
  have hPη : ∀ ψ t : ℝ, t ∈ Icc (-η) (1 + η) →
      P (ψ, t) ∈ ball (0 : ℂ) 1 \ h '' closedBall 0 μ := by
    intro ψ t ht
    obtain ⟨ψ', hψ', hψe⟩ := (show Function.Periodic (fun ψ => P (ψ, t)) (2 * Real.pi) from
      fun ψ => hPper ψ t).exists_mem_Ico₀ Real.two_pi_pos ψ
    rw [show P (ψ, t) = P (ψ', t) from hψe]
    refine hthick (Metric.mem_cthickening_of_dist_le (ψ', t) (ψ', max 0 (min 1 t)) η _
      ⟨Ico_subset_Icc_self hψ', le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩ ?_)
    rw [Prod.dist_eq, dist_self, Real.dist_eq]
    refine max_le hη.le ?_
    rw [abs_le]
    simp only [max_def, min_def]
    split_ifs <;> constructor <;> linarith [ht.1, ht.2]
  -- the reparametrisation of the height
  let b : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 2 + η / 2, 1 / 2 + η, by positivity, by linarith⟩
  set τ : ℝ → ℝ := fun t => 1 / 2 + (t - 1 / 2) * b t with hτdef
  have hτ : ContDiff ℝ ∞ τ :=
    contDiff_const.add ((contDiff_id.sub contDiff_const).mul b.contDiff)
  have hτid : ∀ t : ℝ, |t - 1 / 2| ≤ 1 / 2 + η / 2 → τ t = t := by
    intro t ht
    have h1 : b t = 1 := b.one_of_mem_closedBall (by rwa [mem_closedBall, Real.dist_eq])
    simp only [hτdef, h1]
    ring
  have hτ01 : ∀ t ∈ Icc (0 : ℝ) 1, τ t = t := fun t ht =>
    hτid t (by rw [abs_le]; constructor <;> linarith [ht.1, ht.2])
  have hτmem : ∀ t : ℝ, τ t ∈ Icc (-η) (1 + η) := by
    intro t
    rcases le_or_gt (1 / 2 + η) (dist t (1 / 2)) with h1 | h1
    · have h2 : b t = 0 := b.zero_of_le_dist h1
      simp only [hτdef, h2, mul_zero, add_zero]
      constructor <;> linarith
    · rw [Real.dist_eq] at h1
      have h2 : |(t - 1 / 2) * b t| ≤ |t - 1 / 2| := by
        rw [abs_mul, abs_of_nonneg b.nonneg]
        exact mul_le_of_le_one_right (abs_nonneg _) b.le_one
      have h3 := abs_le.1 (h2.trans h1.le)
      simp only [hτdef]
      constructor <;> linarith [h3.1, h3.2]
  -- the annulus
  refine ⟨fun p => S' (radialAnnulus (h 0) R₀ R₁ (p.1, τ p.2)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hS'.comp ((contDiff_radialAnnulus (h 0) hR₀ hR₁).comp
      (contDiff_fst.prodMk (hτ.comp contDiff_snd)))
  · exact fun σ t => congrArg S' (radialAnnulus_add_one (h 0) hR₀per hR₁per σ (τ t))
  · intro p
    have hA := hPη (2 * Real.pi * p.1) (τ p.2) (hτmem p.2)
    rw [← hRA] at hA
    refine ⟨mem_ball_zero_iff.2 (hS'ball _ (mem_ball_zero_iff.1 hA.1)), ?_⟩
    rintro ⟨x, hx, hxe⟩
    have hxe' : h x = S' (radialAnnulus (h 0) R₀ R₁ (p.1, τ p.2)) := hxe
    have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.1 hx
    refine hA.2 ⟨μ • x, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hμ.le]
      nlinarith [norm_nonneg x]
    · rw [← hSh x (hx1.trans hr₁.le), hxe', hSS']
  · intro σ t ht
    have hτt : ∀ᶠ q : ℝ × ℝ in nhds (σ, t), τ q.2 = q.2 := by
      have hopen : IsOpen {q : ℝ × ℝ | |q.2 - 1 / 2| < 1 / 2 + η / 2} :=
        isOpen_lt (by fun_prop) continuous_const
      filter_upwards [hopen.mem_nhds (show |t - 1 / 2| < 1 / 2 + η / 2 by
        rw [abs_lt]; constructor <;> linarith [ht.1, ht.2])] with q hq
      exact hτid q.2 (le_of_lt hq)
    have heq : (fun p : ℝ × ℝ => S' (radialAnnulus (h 0) R₀ R₁ (p.1, τ p.2))) =ᶠ[nhds (σ, t)]
        S' ∘ radialAnnulus (h 0) R₀ R₁ := by
      filter_upwards [hτt] with q hq
      simp only [Function.comp_apply, hq]
    rw [heq.fderiv_eq]
    obtain ⟨D, hD⟩ := BallEngulf.exists_hasFDerivAt_of_inverse (hS'.differentiable (by simp))
      (hS.differentiable (by simp)) hSS' hS'S (radialAnnulus (h 0) R₀ R₁ (σ, t))
    have hRAd : DifferentiableAt ℝ (radialAnnulus (h 0) R₀ R₁) (σ, t) :=
      ((contDiff_radialAnnulus (h 0) hR₀ hR₁).differentiable (by simp)).differentiableAt
    rw [fderiv_comp _ hD.differentiableAt hRAd, hD.fderiv]
    exact D.injective.comp
      (injective_fderiv_radialAnnulus (h 0) hR₀ hR₁ (hpos σ t ht) (hlt _).ne)
  · intro σ t σ' t' ht ht' hG
    have h1 : radialAnnulus (h 0) R₀ R₁ (σ, τ t) = radialAnnulus (h 0) R₀ R₁ (σ', τ t') := by
      have h2 := congrArg S hG
      simpa only [hSS'] using h2
    rw [hτ01 t ht, hτ01 t' ht'] at h1
    exact radialAnnulus_eq_iff (h 0) hR₀per hR₁per hlt (hpos σ t ht) (hpos σ' t' ht') h1
  · have hG0 : ∀ σ : ℝ, S' (radialAnnulus (h 0) R₀ R₁ (σ, τ 0)) =
        S' (h 0 + (R₀ (2 * Real.pi * σ) : ℂ) *
          Complex.exp (((2 * Real.pi * σ : ℝ) : ℂ) * Complex.I)) := by
      intro σ
      rw [hτ01 0 ⟨le_rfl, zero_le_one⟩]
      simp [radialAnnulus]
    ext y
    constructor
    · rintro ⟨σ, rfl⟩
      show S' (radialAnnulus (h 0) R₀ R₁ (σ, τ 0)) ∈ _
      rw [hG0]
      obtain ⟨x, hx, hxe⟩ := hgraph₀ (2 * Real.pi * σ)
      have hx' : ‖x‖ = s := mem_sphere_zero_iff_norm.1 hx
      rw [← hxe, hS'h x hx'.le]
      refine ⟨μ⁻¹ • x, ?_, rfl⟩
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg hμ.le, hx', hsdef]
      field_simp
    · rintro ⟨x, hx, rfl⟩
      have hx' : ‖x‖ = r₁ := mem_sphere_zero_iff_norm.1 hx
      have hμx : ‖μ • x‖ = s := by
        rw [norm_smul, Real.norm_of_nonneg hμ.le, hx']
      have hmem : h (μ • x) ∈ h '' sphere 0 s := ⟨μ • x, mem_sphere_zero_iff_norm.2 hμx, rfl⟩
      rw [hR₀range] at hmem
      obtain ⟨ψ, hψ⟩ := hmem
      have hψ' : h 0 + (R₀ ψ : ℂ) * Complex.exp (ψ * Complex.I) = h (μ • x) := hψ
      refine ⟨ψ / (2 * Real.pi), ?_⟩
      show S' (radialAnnulus (h 0) R₀ R₁ (ψ / (2 * Real.pi), τ 0)) = h x
      rw [hG0, show 2 * Real.pi * (ψ / (2 * Real.pi)) = ψ by field_simp, hψ',
        hS'h (μ • x) hμx.le, smul_smul, inv_mul_cancel₀ hμ.ne', one_smul]
  · have hG1 : ∀ σ : ℝ, S' (radialAnnulus (h 0) R₀ R₁ (σ, τ 1)) =
        h 0 + (R₁ (2 * Real.pi * σ) : ℂ) *
          Complex.exp (((2 * Real.pi * σ : ℝ) : ℂ) * Complex.I) := by
      intro σ
      rw [hτ01 1 ⟨zero_le_one, le_rfl⟩]
      obtain ⟨θ, hθ⟩ := hgraph₁ (2 * Real.pi * σ)
      have h1 : radialAnnulus (h 0) R₀ R₁ (σ, 1) = C θ := by
        rw [hθ]
        simp [radialAnnulus]
      rw [h1, hS'id _ (hCε θ), hθ]
    ext y
    constructor
    · rintro ⟨σ, rfl⟩
      show S' (radialAnnulus (h 0) R₀ R₁ (σ, τ 1)) ∈ _
      rw [hG1]
      exact hgraph₁ _
    · rintro ⟨θ, rfl⟩
      have hmem : C θ ∈ range C := ⟨θ, rfl⟩
      rw [hR₁range] at hmem
      obtain ⟨ψ, hψ⟩ := hmem
      refine ⟨ψ / (2 * Real.pi), ?_⟩
      show S' (radialAnnulus (h 0) R₀ R₁ (ψ / (2 * Real.pi), τ 1)) = C θ
      rw [hG1, show 2 * Real.pi * (ψ / (2 * Real.pi)) = ψ by field_simp]
      exact hψ

end Skein.KCF
