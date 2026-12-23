/-
A holomorphic function on a half disc whose boundary values lie on two rays at the origin.
-/
import Canon.Lemmas.Analysis.Complex.HalfPlaneReflection
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Boundary punctures with values in a sector

Let `f` be continuous on an upper half disc, holomorphic inside, with `f 0 = 0` its only zero, and
let a continuous argument `θ` of `f` stay in `[a, b]`, take values in a finite set on the diameter
and both of `a`, `b` arbitrarily near the origin.  Then in a holomorphic coordinate `φ`, real on
the axis, `f` is `exp (i a) φ ^ ((b - a) / π)`: the reflection of the logarithm of `f` less the
logarithm of this power has bounded imaginary part, so no singularity at the origin.

## Main definitions

* `SectorPuncture.upperLog`: the logarithm with argument in `(-π / 2, 3 π / 2]`.

## Main results

* `SectorPuncture.exists_sector_coordinate`: the normal form.
* `SectorPuncture.exists_argument_mem`: with no sector given, the argument lies between its two
  values on the diameter.
* `SectorPuncture.exists_encard_preimage`: small values in the sector have one preimage near the
  origin, the others none.
-/

open Set Filter Metric Complex
open scoped ComplexConjugate Real Topology

noncomputable section

namespace SectorPuncture

/-- The logarithm with argument in `(-π / 2, 3 π / 2]`, continuous on the closed upper
half-plane without the origin. -/
def upperLog (z : ℂ) : ℂ :=
  log (-I * z) + (π / 2 : ℝ) * I

/-- The exponential inverts the upper logarithm. -/
theorem exp_upperLog {z : ℂ} (hz : z ≠ 0) : exp (upperLog z) = z := by
  rw [upperLog, Complex.exp_add, exp_log (mul_ne_zero (by simp) hz)]
  push_cast
  rw [exp_pi_div_two_mul_I]
  calc -I * z * I = -(I * I) * z := by ring
    _ = z := by simp

/-- The upper logarithm inverts the exponential in its strip. -/
theorem upperLog_exp {w : ℂ} (h₁ : -(π / 2) < w.im) (h₂ : w.im ≤ 3 * π / 2) :
    upperLog (exp w) = w := by
  have h : -I * exp w = exp (w - (π / 2 : ℝ) * I) := by
    rw [Complex.exp_sub]
    push_cast
    rw [exp_pi_div_two_mul_I, div_I]
    ring
  rw [upperLog, h, log_exp (by simp; linarith) (by simp; linarith)]
  ring

/-- The real part of the upper logarithm. -/
theorem upperLog_re (z : ℂ) : (upperLog z).re = Real.log ‖z‖ := by
  simp [upperLog, log_re]

/-- On the closed upper half-plane the upper logarithm has imaginary part in `[0, π]`. -/
theorem upperLog_im_mem {z : ℂ} (hz : 0 ≤ z.im) : (upperLog z).im ∈ Icc 0 π := by
  have h := abs_le.1 (abs_arg_le_pi_div_two_iff.2 (show 0 ≤ (-I * z).re by simpa using hz))
  have he : (upperLog z).im = arg (-I * z) + π / 2 := by simp [upperLog, log_im]
  rw [he]
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- The upper logarithm is real at positive numbers. -/
theorem upperLog_im_of_pos {z : ℂ} (hz : z.im = 0) (h : 0 < z.re) : (upperLog z).im = 0 := by
  have ha : arg (-I * z) = -(π / 2) :=
    arg_eq_neg_pi_div_two_iff.2 ⟨by simp [hz], by simp [h]⟩
  rw [show (upperLog z).im = arg (-I * z) + π / 2 by simp [upperLog, log_im], ha]
  ring

/-- The upper logarithm has imaginary part `π` at negative numbers. -/
theorem upperLog_im_of_neg {z : ℂ} (hz : z.im = 0) (h : z.re < 0) : (upperLog z).im = π := by
  have ha : arg (-I * z) = π / 2 :=
    arg_eq_pi_div_two_iff.2 ⟨by simp [hz], by simp [h]⟩
  rw [show (upperLog z).im = arg (-I * z) + π / 2 by simp [upperLog, log_im], ha]
  ring

/-- The upper logarithm is holomorphic near the closed upper half-plane without the origin. -/
theorem differentiableAt_upperLog {z : ℂ} (hz : 0 ≤ z.im) (h0 : z ≠ 0) :
    DifferentiableAt ℂ upperLog z := by
  have hs : -I * z ∈ slitPlane := by
    rw [mem_slitPlane_iff]
    rcases hz.lt_or_eq with h | h
    · exact Or.inl (by simpa using h)
    · refine Or.inr ?_
      have : z.re ≠ 0 := fun e => h0 (Complex.ext e h.symm)
      simpa using this
  exact ((differentiableAt_id.const_mul (-I)).clog hs).add_const _

/-- A continuous logarithm of a holomorphic function is holomorphic. -/
theorem differentiableAt_of_exp {f L : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z)
    (hL : ContinuousAt L z) (he : ∀ᶠ w in 𝓝 z, exp (L w) = f w) : DifferentiableAt ℂ L z := by
  have hz : exp (L z) = f z := he.self_of_nhds
  have hone : f z * exp (-L z) = 1 := by rw [← hz, ← Complex.exp_add, add_neg_cancel, exp_zero]
  refine (DifferentiableAt.congr_of_eventuallyEq
    (((hf.mul_const (exp (-L z))).clog (by rw [hone]; exact one_mem_slitPlane)).add_const (L z)) ?_)
  have hsmall : ∀ᶠ w in 𝓝 z, |(L w - L z).im| < π := by
    have : ContinuousAt (fun w => |(L w - L z).im|) z := by fun_prop
    exact this.eventually (gt_mem_nhds (by simpa using Real.pi_pos))
  filter_upwards [he, hsmall] with w hw hs
  rw [← hw, ← Complex.exp_add, ← sub_eq_add_neg, log_exp (abs_lt.1 hs).1 (abs_lt.1 hs).2.le,
    sub_add_cancel]

/-- A punctured disc is preconnected. -/
theorem isPreconnected_ball_diff (r : ℝ) : IsPreconnected (ball (0 : ℂ) r \ {0}) := by
  have h : ball (0 : ℂ) r \ {0} =
      (fun p : ℝ × ℝ => (p.1 : ℂ) * exp ((p.2 : ℂ) * I)) '' (Ioo 0 r ×ˢ univ) := by
    refine Subset.antisymm (fun z hz => ⟨(‖z‖, arg z),
      ⟨⟨norm_pos_iff.2 hz.2, mem_ball_zero_iff.1 hz.1⟩, mem_univ _⟩,
      norm_mul_exp_arg_mul_I z⟩) ?_
    rintro _ ⟨p, ⟨hp, -⟩, rfl⟩
    exact ⟨by simp [norm_exp_ofReal_mul_I, abs_of_pos hp.1, hp.2],
      by simp [hp.1.ne']⟩
  rw [h]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop)

/-- A continuous function with values in a finite set is constant on an interval. -/
theorem eqOn_of_finite_range {g : ℝ → ℝ} {s : Set ℝ} {Φ : Set ℝ} (hs : IsPreconnected s)
    (hg : ContinuousOn g s) (hΦ : Φ.Finite) (hm : MapsTo g s Φ) {x y : ℝ} (hx : x ∈ s)
    (hy : y ∈ s) : g x = g y := by
  have hpc := hs.image g hg
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact (Icc_infinite h) (hΦ.subset ((hpc.Icc_subset (mem_image_of_mem _ hx)
      (mem_image_of_mem _ hy)).trans hm.image_subset))
  · exact (Icc_infinite h) (hΦ.subset ((hpc.Icc_subset (mem_image_of_mem _ hy)
      (mem_image_of_mem _ hx)).trans hm.image_subset))

variable {f : ℂ → ℂ} {θ : ℂ → ℝ} {r a b : ℝ} {Φ : Set ℝ}

/-- **The argument at a puncture.**  Less a multiple of the upper logarithm, the logarithm of a
function with bounded argument, constant on each half of the diameter, extends across the origin
to a holomorphic function real on the axis, and the multiple is positive. -/
theorem exists_argument_extension (hr : 0 < r)
    (hf : ContinuousOn f (ball 0 r ∩ {z | 0 ≤ z.im}))
    (hd : DifferentiableOn ℂ f (ball 0 r ∩ {z | 0 < z.im})) (h0 : f 0 = 0)
    (hne : ∀ z ∈ ball 0 r ∩ {z : ℂ | 0 ≤ z.im}, z ≠ 0 → f z ≠ 0)
    (hθ : ContinuousOn θ ((ball 0 r ∩ {z | 0 ≤ z.im}) \ {0}))
    (hpolar : ∀ z ∈ ball 0 r ∩ {z : ℂ | 0 ≤ z.im}, z ≠ 0 →
      f z = (‖f z‖ : ℂ) * exp ((θ z : ℂ) * I) ∧ θ z ∈ Icc a b)
    (hΦ : Φ.Finite) (hreal : ∀ z ∈ ball (0 : ℂ) r, z.im = 0 → z ≠ 0 → θ z ∈ Φ) :
    ∃ (ρ θR θL : ℝ) (G : ℂ → ℂ), 0 < ρ ∧ ρ ≤ r ∧ θR < θL ∧ DifferentiableOn ℂ G (ball 0 ρ) ∧
      (∀ z ∈ ball (0 : ℂ) ρ, G (conj z) = conj (G z)) ∧
      (∀ z ∈ ball (0 : ℂ) r, z.im = 0 → 0 < z.re → θ z = θR) ∧
      (∀ z ∈ ball (0 : ℂ) r, z.im = 0 → z.re < 0 → θ z = θL) ∧
      ∀ z ∈ ball (0 : ℂ) ρ, 0 ≤ z.im → z ≠ 0 → G z = (Real.log ‖f z‖ : ℂ) +
        ((θ z - θR : ℝ) : ℂ) * I - (((θL - θR) / π : ℝ) : ℂ) * upperLog z := by
  set D : Set ℂ := ball 0 r ∩ {z | 0 ≤ z.im} with hD
  -- the values of the argument on the two halves of the diameter
  have hline : ∀ x : ℝ, |x| < r → x ≠ 0 → ((x : ℂ) ∈ D \ {0}) := fun x hx h =>
    ⟨⟨mem_ball_zero_iff.2 (by simpa using hx), show (0 : ℝ) ≤ (x : ℂ).im by simp⟩,
      by simp [h]⟩
  set θR := θ ((r / 2 : ℝ) : ℂ) with hθR
  set θL := θ ((-(r / 2) : ℝ) : ℂ) with hθL
  have hside : ∀ s : Set ℝ, IsPreconnected s → (∀ x ∈ s, |x| < r ∧ x ≠ 0) → ∀ x ∈ s, ∀ y ∈ s,
      θ (x : ℂ) = θ (y : ℂ) := fun s hs hsub x hx y hy =>
    eqOn_of_finite_range (g := fun t : ℝ => θ (t : ℂ)) hs (hθ.comp (by fun_prop) fun t ht => hline t (hsub t ht).1 (hsub t ht).2) hΦ
      (fun t ht => hreal _ (hline t (hsub t ht).1 (hsub t ht).2).1.1 (by simp)
        (by simpa using (hsub t ht).2)) hx hy
  have hright : ∀ z ∈ ball (0 : ℂ) r, z.im = 0 → 0 < z.re → θ z = θR := fun z hz him hre => by
    have hzr : z.re < r := (le_abs_self _).trans_lt
      ((abs_re_le_norm z).trans_lt (mem_ball_zero_iff.1 hz))
    conv_lhs => rw [show z = (z.re : ℂ) from Complex.ext rfl (by simp [him])]
    exact hside (Ioo 0 r) isPreconnected_Ioo
      (fun x hx => ⟨by rw [abs_of_pos hx.1]; exact hx.2, hx.1.ne'⟩) _ ⟨hre, hzr⟩ _
      ⟨by linarith, by linarith⟩
  have hleft : ∀ z ∈ ball (0 : ℂ) r, z.im = 0 → z.re < 0 → θ z = θL := fun z hz him hre => by
    have hzr : -r < z.re := (abs_lt.1 ((abs_re_le_norm z).trans_lt (mem_ball_zero_iff.1 hz))).1
    conv_lhs => rw [show z = (z.re : ℂ) from Complex.ext rfl (by simp [him])]
    exact hside (Ioo (-r) 0) isPreconnected_Ioo
      (fun x hx => ⟨by rw [abs_of_neg hx.2]; linarith [hx.1], hx.2.ne⟩) _ ⟨hzr, hre⟩ _
      ⟨by linarith, by linarith⟩
  set κ : ℝ := (θL - θR) / π with hκ
  -- the logarithm of `f` less that of the power
  set G : ℂ → ℂ := fun z =>
    (Real.log ‖f z‖ : ℂ) + ((θ z - θR : ℝ) : ℂ) * I - (κ : ℂ) * upperLog z with hG
  have hGim : ∀ z, (G z).im = θ z - θR - κ * (upperLog z).im := fun z => by simp [hG]
  have hGc : ContinuousOn G (D \ {0}) := by
    intro z hz
    have h1 : ContinuousWithinAt (fun w => Real.log ‖f w‖) (D \ {0}) z :=
      ((hf z hz.1).mono sdiff_subset).norm.log (norm_ne_zero_iff.2 (hne z hz.1 hz.2))
    have h2 : ContinuousWithinAt θ (D \ {0}) z := hθ z hz
    have h3 : ContinuousWithinAt upperLog (D \ {0}) z :=
      (differentiableAt_upperLog hz.1.2 hz.2).continuousAt.continuousWithinAt
    fun_prop
  have hopen : IsOpen (ball (0 : ℂ) r ∩ {z | 0 < z.im}) :=
    isOpen_ball.inter (isOpen_lt continuous_const continuous_im)
  have hsubD : ball (0 : ℂ) r ∩ {z | 0 < z.im} ⊆ D \ {0} := fun z hz =>
    ⟨⟨hz.1, show (0 : ℝ) ≤ z.im from le_of_lt hz.2⟩, fun e => by
      have := hz.2
      simp [show z = 0 from e] at this⟩
  have hGd : DifferentiableOn ℂ G (ball 0 r ∩ {z | 0 < z.im}) := by
    intro z hz
    have hzD := hsubD hz
    have hL : DifferentiableAt ℂ
        (fun w => (Real.log ‖f w‖ : ℂ) + (θ w : ℂ) * I) z := by
      refine differentiableAt_of_exp (hd.differentiableAt (hopen.mem_nhds hz)) ?_ ?_
      · refine ContinuousWithinAt.continuousAt ?_ (hopen.mem_nhds hz)
        have h1 : ContinuousWithinAt (fun w => Real.log ‖f w‖) (D \ {0}) z :=
          ((hf z hzD.1).mono sdiff_subset).norm.log (norm_ne_zero_iff.2 (hne z hzD.1 hzD.2))
        have h2 : ContinuousWithinAt θ (D \ {0}) z := hθ z hzD
        exact ContinuousWithinAt.mono (by fun_prop) hsubD
      · filter_upwards [hopen.mem_nhds hz] with w hw
        obtain ⟨hwD, hw0⟩ := hsubD hw
        rw [Complex.exp_add, ← ofReal_exp, Real.exp_log (norm_pos_iff.2 (hne w hwD hw0)),
          ← (hpolar w hwD hw0).1]
    refine (((hL.sub_const ((θR : ℂ) * I)).sub
      ((differentiableAt_upperLog hzD.1.2 hzD.2).const_mul (κ : ℂ))).congr_of_eventuallyEq
      (Eventually.of_forall fun w => ?_)).differentiableWithinAt
    simp only [hG, Pi.sub_apply]
    push_cast
    ring
  have hπ := Real.pi_pos
  have hGreal : ∀ z ∈ ball (0 : ℂ) r \ {0}, z.im = 0 → (G z).im = 0 := fun z hz him => by
    rw [hGim]
    rcases lt_or_gt_of_ne (show z.re ≠ 0 from fun e => hz.2 (Complex.ext e him)) with h | h
    · rw [hleft z hz.1 him h, upperLog_im_of_neg him h, hκ]
      field_simp
      ring
    · rw [hright z hz.1 him h, upperLog_im_of_pos him h]
      ring
  have hinter : (ball (0 : ℂ) r \ {0}) ∩ {z | 0 ≤ z.im} = D \ {0} := by
    ext z
    simp [hD, and_comm, and_assoc, and_left_comm]
  obtain ⟨g, hgd, hge, hgs⟩ := exists_differentiableOn_eqOn_conj_symm (f := G)
    (U := ball (0 : ℂ) r \ {0}) (isOpen_ball.sdiff isClosed_singleton)
    (fun z hz => ⟨by simpa using hz.1, by simpa using hz.2⟩) (hinter ▸ hGc)
    (hGd.mono fun z hz => ⟨hz.1.1, hz.2⟩) hGreal
  -- the imaginary part is bounded, so the exponential has no singularity and no zero
  set M := |b - a| + |κ| * π with hM
  have hbound : ∀ z ∈ ball (0 : ℂ) r \ {0}, |(g z).im| ≤ M := fun z hz => by
    have hup : ∀ w ∈ D \ {0}, |(G w).im| ≤ M := fun w hw => by
      rw [hGim]
      obtain ⟨h1, h2⟩ := (hpolar w hw.1 hw.2).2
      obtain ⟨h3, h4⟩ := (hpolar _ (hline (r / 2) (by rw [abs_of_pos] <;> linarith)
        (by positivity)).1 (by simpa using hr.ne')).2
      obtain ⟨h5, h6⟩ := upperLog_im_mem hw.1.2
      calc |θ w - θR - κ * (upperLog w).im| ≤ |θ w - θR| + |κ * (upperLog w).im| := abs_sub _ _
        _ ≤ M := by
          rw [abs_mul, abs_of_nonneg h5, hM]
          refine add_le_add ?_ (mul_le_mul_of_nonneg_left h6 (abs_nonneg _))
          exact (abs_le.2 ⟨by linarith, by linarith⟩ : |θ w - θR| ≤ b - a).trans (le_abs_self _)
    rcases le_total 0 z.im with h | h
    · rw [hge ⟨hz, h⟩]
      exact hup z ⟨⟨hz.1, h⟩, hz.2⟩
    · have hz' : conj z ∈ D \ {0} :=
        ⟨⟨by simpa using hz.1, by simpa using h⟩, by simpa using hz.2⟩
      have e := hgs z hz
      rw [hge (hinter.symm ▸ hz' : conj z ∈ (ball (0 : ℂ) r \ {0}) ∩ {z | 0 ≤ z.im})] at e
      have := hup _ hz'
      rwa [e, conj_im, abs_neg] at this
  set H0 : ℂ → ℂ := fun z => exp (I * g z) with hH0
  have hH0norm : ∀ z, ‖H0 z‖ = Real.exp (-(g z).im) := fun z => by simp [hH0, Complex.norm_exp]
  set H : ℂ → ℂ := Function.update H0 0 (limUnder (𝓝[≠] 0) H0) with hH
  have hHd : DifferentiableOn ℂ H (ball 0 r) := by
    refine differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds 0 hr)
      ((hgd.const_mul I).cexp) ⟨Real.exp M, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    simp only [Function.comp_apply, hH0norm]
    exact Real.exp_le_exp.2 (by linarith [(abs_le.1 (hbound z hz)).1])
  have hHeq : ∀ z, z ≠ 0 → H z = H0 z := fun z hz => Function.update_of_ne hz _ _
  have hH0ne : H 0 ≠ 0 := by
    have htend : Tendsto (fun z => ‖H z‖) (𝓝[≠] 0) (𝓝 ‖H 0‖) :=
      ((hHd.differentiableAt (ball_mem_nhds 0 hr)).continuousAt.norm.tendsto).mono_left
        nhdsWithin_le_nhds
    intro e
    have := ge_of_tendsto htend (show ∀ᶠ z in 𝓝[≠] (0 : ℂ), Real.exp (-M) ≤ ‖H z‖ by
      filter_upwards [sdiff_mem_nhdsWithin_compl (ball_mem_nhds 0 hr) {0}] with z hz
      rw [hHeq z hz.2, hH0norm]
      exact Real.exp_le_exp.2 (by linarith [(abs_le.1 (hbound z hz)).2]))
    rw [e, norm_zero] at this
    exact (Real.exp_pos _).not_ge this
  obtain ⟨ρ₀, hρ₀, hρ₀r, hρ₀s⟩ : ∃ ρ₀ > 0, ρ₀ ≤ r ∧
      ∀ z ∈ ball (0 : ℂ) ρ₀, H z / H 0 ∈ slitPlane := by
    have hc : ContinuousAt (fun z => H z / H 0) 0 :=
      (hHd.differentiableAt (ball_mem_nhds 0 hr)).continuousAt.div_const _
    obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhds_iff.1
      (hc.preimage_mem_nhds (isOpen_slitPlane.mem_nhds (by simp [div_self hH0ne])))
    exact ⟨min δ r, lt_min hδ hr, min_le_right _ _,
      fun z hz => hδs (ball_subset_ball (min_le_left _ _) hz)⟩
  have hsub₀ : ball (0 : ℂ) ρ₀ ⊆ ball 0 r := ball_subset_ball hρ₀r
  set G0 : ℂ → ℂ := fun z => -I * log (H z / H 0) with hG0
  have hG0d : DifferentiableOn ℂ G0 (ball 0 ρ₀) := fun z hz =>
    ((((hHd.differentiableAt (isOpen_ball.mem_nhds (hsub₀ hz))).div_const (H 0)).clog
      (hρ₀s z hz)).const_mul (-I)).differentiableWithinAt
  set U₀ : Set ℂ := ball (0 : ℂ) ρ₀ \ {0} with hU₀
  have hU₀o : IsOpen U₀ := isOpen_ball.sdiff isClosed_singleton
  have hgU : ∀ z ∈ U₀, DifferentiableAt ℂ g z := fun z hz =>
    hgd.differentiableAt ((isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨hsub₀ hz.1, hz.2⟩)
  have hddiff : DifferentiableOn ℂ (fun z => g z - G0 z) U₀ := fun z hz =>
    ((hgU z hz).sub (hG0d.differentiableAt
      (isOpen_ball.mem_nhds hz.1))).differentiableWithinAt
  have hderiv : U₀.EqOn (deriv fun z => g z - G0 z) 0 := fun z hz => by
    have hdz := (hddiff.differentiableAt (hU₀o.mem_nhds hz)).hasDerivAt
    have h1 := (hdz.const_mul I).cexp
    have h2 : HasDerivAt (fun w => exp (I * (g w - G0 w))) 0 z := by
      refine (hasDerivAt_const z (H 0)).congr_of_eventuallyEq ?_
      filter_upwards [hU₀o.mem_nhds hz] with w hw
      have hHw : H w ≠ 0 := by
        rw [hHeq w hw.2]
        exact exp_ne_zero _
      rw [mul_sub, Complex.exp_sub, show I * G0 w = log (H w / H 0) by
        simp [hG0, ← mul_assoc], exp_log (div_ne_zero hHw hH0ne),
        show exp (I * g w) = H w from (hHeq w hw.2).symm]
      field_simp
    have := h1.unique h2
    simpa [exp_ne_zero] using this
  have hhalf : ((ρ₀ / 2 : ℝ) : ℂ) ∈ U₀ :=
    ⟨by rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs, abs_of_pos] <;> linarith,
      by simp [hρ₀.ne']⟩
  set c := g ((ρ₀ / 2 : ℝ) : ℂ) - G0 ((ρ₀ / 2 : ℝ) : ℂ) with hc
  set Gf : ℂ → ℂ := fun z => G0 z + c with hGf
  have hgGf : ∀ z ∈ U₀, g z = Gf z := fun z hz => by
    have := hU₀o.is_const_of_deriv_eq_zero (isPreconnected_ball_diff ρ₀) hddiff hderiv hz hhalf
    simp only [hGf, hc]
    linear_combination this
  have hGfd : DifferentiableOn ℂ Gf (ball 0 ρ₀) := hG0d.add_const c
  -- the exponent is positive as `f` tends to zero
  have hκpos : 0 < κ := by
    by_contra hle
    have hGfc : ContinuousAt (fun x : ℝ => (Gf x).re) 0 := by
      have : ContinuousAt Gf ((0 : ℝ) : ℂ) := by
        simpa using (hGfd.differentiableAt (ball_mem_nhds 0 hρ₀)).continuousAt
      exact continuous_re.continuousAt.comp (this.comp continuous_ofReal.continuousAt)
    have hfz : Tendsto (fun x : ℝ => ‖f x‖) (𝓝[>] 0) (𝓝 0) := by
      have hw : ContinuousWithinAt f D 0 := hf 0 ⟨mem_ball_self hr, le_refl (0 : ℝ)⟩
      have hin : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 0) (𝓝[D] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · exact (continuous_ofReal.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
        · filter_upwards [Ioo_mem_nhdsGT hr] with x hx
          exact (hline x (by rw [abs_of_pos hx.1]; exact hx.2) hx.1.ne').1
      simpa [h0] using (hw.tendsto.comp hin).norm
    have hev : ∀ᶠ x : ℝ in 𝓝[>] 0, Real.exp ((Gf 0).re - 1) ≤ ‖f x‖ := by
      filter_upwards [Ioo_mem_nhdsGT (lt_min hρ₀ one_pos),
        (hGfc.eventually (lt_mem_nhds (show (Gf ((0 : ℝ) : ℂ)).re - 1 < (Gf ((0 : ℝ) : ℂ)).re by
          linarith))).filter_mono nhdsWithin_le_nhds] with x hx hG'
      have hx1 := lt_min_iff.1 hx.2
      have hxU : (x : ℂ) ∈ U₀ :=
        ⟨by rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs, abs_of_pos hx.1]; exact hx1.1,
          by simp [hx.1.ne']⟩
      have hxD := hline x (by rw [abs_of_pos hx.1]; linarith) hx.1.ne'
      have hre := congrArg Complex.re ((hgGf _ hxU).symm.trans (hge (hinter.symm ▸ hxD :
        (x : ℂ) ∈ (ball (0 : ℂ) r \ {0}) ∩ {z | 0 ≤ z.im})))
      have hlog : Real.log ‖f x‖ = (Gf x).re + κ * Real.log x := by
        rw [hre]
        simp [hG, upperLog_re, abs_of_pos hx.1]
      rw [← Real.exp_log (norm_pos_iff.2 (hne _ hxD.1 hxD.2)), hlog]
      refine Real.exp_le_exp.2 ?_
      have : 0 ≤ κ * Real.log x :=
        mul_nonneg_of_nonpos_of_nonpos (not_lt.1 hle) (Real.log_nonpos hx.1.le hx1.2.le)
      simp only [ofReal_zero] at hG'
      linarith
    exact (Real.exp_pos _).not_ge (ge_of_tendsto hfz hev)
  have hlt : θR < θL := by
    rw [hκ] at hκpos
    have := mul_pos hκpos hπ
    rw [div_mul_cancel₀ _ hπ.ne'] at this
    linarith
  refine ⟨ρ₀, θR, θL, Gf, hρ₀, hρ₀r, hlt, hGfd, fun z hz => ?_, hright, hleft,
    fun z hz him hz0 => (hgGf z ⟨hz, hz0⟩).symm.trans (hge ⟨⟨hsub₀ hz, hz0⟩, him⟩)⟩
  rcases eq_or_ne z 0 with rfl | hz0
  · -- real on the axis, so real at the origin
    have hsy : ∀ᶠ w in 𝓝[≠] (0 : ℂ), Gf (conj w) = conj (Gf w) := by
      filter_upwards [sdiff_mem_nhdsWithin_compl (ball_mem_nhds 0 hρ₀) {0}] with w hw
      rw [← hgGf w hw, ← hgGf (conj w) ⟨by simpa using hw.1, by simpa using hw.2⟩,
        hgs w ⟨hsub₀ hw.1, hw.2⟩]
    have hc : ContinuousAt Gf 0 := (hGfd.differentiableAt (ball_mem_nhds 0 hρ₀)).continuousAt
    exact tendsto_nhds_unique_of_eventuallyEq
      (((by simpa using hc : ContinuousAt Gf (conj 0)).comp
        continuous_conj.continuousAt).tendsto.mono_left nhdsWithin_le_nhds)
      ((continuous_conj.continuousAt.comp hc).tendsto.mono_left nhdsWithin_le_nhds) hsy
  · rw [← hgGf z ⟨hz, hz0⟩, ← hgGf (conj z) ⟨by simpa using hz, by simpa using hz0⟩,
      hgs z ⟨hsub₀ hz, hz0⟩]

/-- **The argument is between its values on the diameter** near the origin, and these differ. -/
theorem exists_argument_mem (hr : 0 < r)
    (hf : ContinuousOn f (ball 0 r ∩ {z | 0 ≤ z.im}))
    (hd : DifferentiableOn ℂ f (ball 0 r ∩ {z | 0 < z.im})) (h0 : f 0 = 0)
    (hne : ∀ z ∈ ball 0 r ∩ {z : ℂ | 0 ≤ z.im}, z ≠ 0 → f z ≠ 0)
    (hθ : ContinuousOn θ ((ball 0 r ∩ {z | 0 ≤ z.im}) \ {0}))
    (hpolar : ∀ z ∈ ball 0 r ∩ {z : ℂ | 0 ≤ z.im}, z ≠ 0 →
      f z = (‖f z‖ : ℂ) * exp ((θ z : ℂ) * I) ∧ θ z ∈ Icc a b)
    (hΦ : Φ.Finite) (hreal : ∀ z ∈ ball (0 : ℂ) r, z.im = 0 → z ≠ 0 → θ z ∈ Φ) :
    ∃ (ρ θR θL : ℝ), 0 < ρ ∧ ρ ≤ r ∧ θR < θL ∧
      (∀ z ∈ ball (0 : ℂ) r, z.im = 0 → 0 < z.re → θ z = θR) ∧
      (∀ z ∈ ball (0 : ℂ) r, z.im = 0 → z.re < 0 → θ z = θL) ∧
      ∀ z ∈ ball (0 : ℂ) ρ, 0 ≤ z.im → z ≠ 0 → θ z ∈ Icc θR θL := by
  obtain ⟨ρ₀, θR, θL, G, hρ₀, hρ₀r, hlt, hGd, hGs, hright, hleft, hG⟩ :=
    exists_argument_extension hr hf hd h0 hne hθ hpolar hΦ hreal
  set κ : ℝ := (θL - θR) / π with hκ
  have hκpos : 0 < κ := div_pos (by linarith) Real.pi_pos
  have hsub : closedBall (0 : ℂ) (ρ₀ / 2) ⊆ ball 0 ρ₀ := closedBall_subset_ball (by linarith)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) (ρ₀ / 2)).exists_bound_of_continuousOn
    ((hGd.deriv isOpen_ball).continuousOn.mono hsub)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by simp; linarith))
  refine ⟨min (ρ₀ / 2) (κ / (C + 1)), θR, θL, lt_min (half_pos hρ₀) (by positivity),
    (min_le_left _ _).trans (by linarith), hlt, hright, hleft, fun z hz him hz0 => ?_⟩
  rw [mem_ball_zero_iff, lt_min_iff] at hz
  obtain ⟨hz₁, hz₂⟩ := hz
  have hzm : z ∈ closedBall (0 : ℂ) (ρ₀ / 2) := mem_closedBall_zero_iff.2 hz₁.le
  have hxm : (z.re : ℂ) ∈ closedBall (0 : ℂ) (ρ₀ / 2) := mem_closedBall_zero_iff.2
    (by rw [norm_real, Real.norm_eq_abs]; linarith [abs_re_le_norm z])
  -- the extension is real on the axis, so small near it
  have hGim : |(G z).im| ≤ C * z.im := by
    have h1 : (G (z.re : ℂ)).im = 0 :=
      conj_eq_iff_im.1 (by rw [← hGs _ (hsub hxm), conj_ofReal])
    have h2 := (convex_closedBall (0 : ℂ) (ρ₀ / 2)).norm_image_sub_le_of_norm_deriv_le
      (fun w hw => hGd.differentiableAt (isOpen_ball.mem_nhds (hsub hw))) hC hxm hzm
    rw [show z - (z.re : ℂ) = (z.im : ℂ) * I by apply Complex.ext <;> simp, norm_mul, norm_I,
      mul_one, norm_real, Real.norm_of_nonneg him] at h2
    have h3 := (abs_im_le_norm _).trans h2
    rwa [sub_im, h1, sub_zero] at h3
  set φ := (upperLog z).im with hφ
  obtain ⟨hφ0, hφπ⟩ := upperLog_im_mem him
  have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hsin : z.im = ‖z‖ * Real.sin φ := by
    conv_lhs => rw [← exp_upperLog hz0, exp_im, upperLog_re, Real.exp_log hzn]
  have hCy : C * z.im ≤ κ * Real.sin φ := by
    have h4 : C * ‖z‖ ≤ κ := by
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < C + 1)] at hz₂
      nlinarith
    rw [hsin, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h4 (Real.sin_nonneg_of_nonneg_of_le_pi hφ0 hφπ)
  have hval : θ z = θR + (κ * φ + (G z).im) := by
    rw [hG z (mem_ball_zero_iff.2 (by linarith)) him hz0]
    simp [← hφ]
  have hs1 : Real.sin φ ≤ φ := Real.sin_le hφ0
  have hs2 : Real.sin φ ≤ π - φ := Real.sin_pi_sub φ ▸ Real.sin_le (by linarith)
  have hκπ : κ * π = θL - θR := div_mul_cancel₀ _ Real.pi_ne_zero
  obtain ⟨h5, h6⟩ := abs_le.1 hGim
  constructor <;> nlinarith

/-- **The normal form at a puncture with values in a sector.** -/
theorem exists_sector_coordinate (hr : 0 < r)
    (hf : ContinuousOn f (ball 0 r ∩ {z | 0 ≤ z.im}))
    (hd : DifferentiableOn ℂ f (ball 0 r ∩ {z | 0 < z.im})) (h0 : f 0 = 0)
    (hne : ∀ z ∈ ball 0 r ∩ {z : ℂ | 0 ≤ z.im}, z ≠ 0 → f z ≠ 0)
    (hθ : ContinuousOn θ ((ball 0 r ∩ {z | 0 ≤ z.im}) \ {0}))
    (hpolar : ∀ z ∈ ball 0 r ∩ {z : ℂ | 0 ≤ z.im}, z ≠ 0 →
      f z = (‖f z‖ : ℂ) * exp ((θ z : ℂ) * I) ∧ θ z ∈ Icc a b)
    (hΦ : Φ.Finite) (hreal : ∀ z ∈ ball (0 : ℂ) r, z.im = 0 → z ≠ 0 → θ z ∈ Φ) (hab : a < b)
    (hboth : ∀ ε > 0, ∀ c, c = a ∨ c = b →
      ∃ z ∈ ball (0 : ℂ) ε, z.im = 0 ∧ z ≠ 0 ∧ θ z = c) :
    ∃ (ρ : ℝ) (φ : ℂ → ℂ), 0 < ρ ∧ ρ ≤ r ∧ DifferentiableOn ℂ φ (ball 0 ρ) ∧ φ 0 = 0 ∧
      deriv φ 0 ≠ 0 ∧ (∀ z ∈ ball (0 : ℂ) ρ, φ (conj z) = conj (φ z)) ∧
      ∀ z ∈ ball (0 : ℂ) ρ, 0 ≤ z.im → z ≠ 0 → φ z ≠ 0 ∧ 0 ≤ (φ z).im ∧
        f z = exp ((a : ℂ) * I + ((b - a) / π : ℝ) * upperLog (φ z)) := by
  obtain ⟨ρ₀, θR, θL, Gf, hρ₀, hρ₀r, hlt, hGfd, hGfs, hright, hleft, hform⟩ :=
    exists_argument_extension hr hf hd h0 hne hθ hpolar hΦ hreal
  have hπ := Real.pi_pos
  have hends : ∀ c, c = a ∨ c = b → c = θR ∨ c = θL := fun c hc => by
    obtain ⟨z, hz, him, hz0, rfl⟩ := hboth r hr c hc
    rcases lt_or_gt_of_ne (show z.re ≠ 0 from fun e => hz0 (Complex.ext e him)) with h | h
    exacts [Or.inr (hleft z hz him h), Or.inl (hright z hz him h)]
  set κ : ℝ := (θL - θR) / π with hκ
  have hκpos : 0 < κ := div_pos (by linarith) hπ
  have hθeq : θR = a ∧ θL = b := by
    rcases hends a (Or.inl rfl) with h | h <;> rcases hends b (Or.inr rfl) with h' | h' <;>
      constructor <;> linarith
  -- the coordinate
  set φ : ℂ → ℂ := fun z => z * exp (Gf z / κ) with hφ
  have hφd : DifferentiableOn ℂ φ (ball 0 ρ₀) :=
    differentiableOn_id.mul ((hGfd.div_const _).cexp)
  refine ⟨ρ₀, φ, hρ₀, hρ₀r, hφd, by simp [hφ], ?_, fun z hz => ?_, fun z hz him hz0 => ?_⟩
  · have h2 := (hasDerivAt_id (0 : ℂ)).mul
      (((hGfd.differentiableAt (ball_mem_nhds 0 hρ₀)).hasDerivAt.div_const (κ : ℂ)).cexp)
    rw [show deriv φ 0 = _ from h2.deriv]
    simp [exp_ne_zero]
  · simp only [hφ]
    rw [hGfs z hz, map_mul, ← exp_conj, map_div₀, conj_ofReal]
  · have hzD : z ∈ ball (0 : ℂ) r ∩ {z : ℂ | 0 ≤ z.im} := ⟨ball_subset_ball hρ₀r hz, him⟩
    have hGfz := hform z hz him hz0
    have hκne : (κ : ℂ) ≠ 0 := ofReal_ne_zero.2 hκpos.ne'
    have hw : exp (upperLog z + Gf z / κ) = φ z := by
      rw [Complex.exp_add, exp_upperLog hz0]
    have hwim : (upperLog z + Gf z / κ).im = (θ z - θR) / κ := by
      rw [add_im, div_ofReal_im, hGfz]
      simp
      field_simp
      ring
    have hwmem : (upperLog z + Gf z / κ).im ∈ Icc 0 π := by
      obtain ⟨h1, h2⟩ := (hpolar z hzD hz0).2
      rw [hwim, hθeq.1]
      refine ⟨div_nonneg (by linarith) hκpos.le, (div_le_iff₀ hκpos).2 ?_⟩
      rw [hκ, hθeq.1, hθeq.2]
      field_simp
      linarith
    refine ⟨hw ▸ exp_ne_zero _, ?_, ?_⟩
    · rw [← hw, exp_im]
      exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi hwmem.1 hwmem.2)
    · rw [← hw, upperLog_exp (by linarith [hwmem.1]) (by linarith [hwmem.2]),
        show ((b - a) / π : ℝ) = κ by rw [hκ, hθeq.1, hθeq.2], mul_add,
        mul_div_cancel₀ _ hκne, hGfz]
      have hexp : (a : ℂ) * I + ((κ : ℂ) * upperLog z + ((Real.log ‖f z‖ : ℂ) +
          ((θ z - θR : ℝ) : ℂ) * I - (κ : ℂ) * upperLog z)) =
          (Real.log ‖f z‖ : ℂ) + (θ z : ℂ) * I := by
        simp only [← hθeq.1]
        push_cast
        ring
      rw [hexp, Complex.exp_add, ← ofReal_exp, Real.exp_log (norm_pos_iff.2 (hne z hzD hz0)),
        ← (hpolar z hzD hz0).1]

/-- **Small values near a puncture with values in a sector.**  Near the origin a small value has
one preimage in the half disc if it lies in the sector, and none otherwise. -/
theorem exists_encard_preimage (hr : 0 < r)
    (hf : ContinuousOn f (ball 0 r ∩ {z | 0 ≤ z.im}))
    (hd : DifferentiableOn ℂ f (ball 0 r ∩ {z | 0 < z.im})) (h0 : f 0 = 0)
    (hne : ∀ z ∈ ball 0 r ∩ {z : ℂ | 0 ≤ z.im}, z ≠ 0 → f z ≠ 0)
    (hθ : ContinuousOn θ ((ball 0 r ∩ {z | 0 ≤ z.im}) \ {0}))
    (hpolar : ∀ z ∈ ball 0 r ∩ {z : ℂ | 0 ≤ z.im}, z ≠ 0 →
      f z = (‖f z‖ : ℂ) * exp ((θ z : ℂ) * I) ∧ θ z ∈ Icc a b)
    (hΦ : Φ.Finite) (hreal : ∀ z ∈ ball (0 : ℂ) r, z.im = 0 → z ≠ 0 → θ z ∈ Φ) (hab : a < b)
    (hboth : ∀ ε > 0, ∀ c, c = a ∨ c = b →
      ∃ z ∈ ball (0 : ℂ) ε, z.im = 0 ∧ z ≠ 0 ∧ θ z = c) :
    ∃ ρ > 0, ρ ≤ r ∧ ∃ ε > (0 : ℝ), ∀ s ∈ Ioo 0 ε, ∀ t ∈ Ioo (b - 2 * π) (a + 2 * π),
      {z ∈ ball (0 : ℂ) ρ | 0 ≤ z.im ∧ f z = (s : ℂ) * exp ((t : ℂ) * I)}.encard =
        if t ∈ Icc a b then 1 else 0 := by
  obtain ⟨ρ₀, φ, hρ₀, hρ₀r, hφd, hφ0, hφ', hφs, hφf⟩ :=
    exists_sector_coordinate hr hf hd h0 hne hθ hpolar hΦ hreal hab hboth
  have hstrict : HasStrictDerivAt φ (deriv φ 0) 0 := by
    have := (hφd.analyticAt (ball_mem_nhds 0 hρ₀)).hasStrictDerivAt
    exact this
  set e := (hstrict.hasStrictFDerivAt_equiv hφ').toOpenPartialHomeomorph φ with he
  have he0 : (0 : ℂ) ∈ e.source :=
    (hstrict.hasStrictFDerivAt_equiv hφ').mem_toOpenPartialHomeomorph_source
  have hecoe : (e : ℂ → ℂ) = φ :=
    (hstrict.hasStrictFDerivAt_equiv hφ').toOpenPartialHomeomorph_coe
  obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhds_iff.1 (e.open_source.mem_nhds he0)
  set ρ := min δ ρ₀ with hρdef
  have hρ : 0 < ρ := lt_min hδ hρ₀
  have hinj : InjOn φ (ball 0 ρ) :=
    hecoe ▸ e.injOn.mono ((ball_subset_ball (min_le_left _ _)).trans hδs)
  have himg : φ '' ball 0 ρ ∈ 𝓝 (0 : ℂ) := by
    have := (e.isOpen_image_of_subset_source isOpen_ball
      ((ball_subset_ball (min_le_left δ ρ₀)).trans hδs)).mem_nhds
      (mem_image_of_mem e (mem_ball_self hρ))
    rwa [hecoe, hφ0] at this
  obtain ⟨η, hη, hηs⟩ := Metric.mem_nhds_iff.1 himg
  set κ : ℝ := (b - a) / π with hκ
  have hπ := Real.pi_pos
  have hκpos : 0 < κ := div_pos (by linarith) hπ
  refine ⟨ρ, hρ, (min_le_right _ _).trans hρ₀r, Real.exp (κ * Real.log η), Real.exp_pos _,
    fun s hs t ht => ?_⟩
  have hsol : ∀ z ∈ ball (0 : ℂ) ρ, 0 ≤ z.im → f z = (s : ℂ) * exp ((t : ℂ) * I) →
      t ∈ Icc a b ∧ φ z = exp (((Real.log s : ℂ) + ((t - a : ℝ) : ℂ) * I) / κ) := by
    intro z hz him hfz
    have hz0 : z ≠ 0 := fun e0 => by
      rw [e0, h0] at hfz
      exact mul_ne_zero (ofReal_ne_zero.2 hs.1.ne') (exp_ne_zero _) hfz.symm
    obtain ⟨hn0, hnim, hform⟩ := hφf z (ball_subset_ball (min_le_right _ _) hz) him hz0
    rw [hform, ← Real.exp_log hs.1, ofReal_exp, ← Complex.exp_add] at hfz
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 hfz
    have him' := congrArg Complex.im hn
    simp [mul_assoc] at him'
    obtain ⟨h1, h2⟩ := upperLog_im_mem hnim
    have hk : κ * (upperLog (φ z)).im ∈ Icc 0 (b - a) :=
      ⟨mul_nonneg hκpos.le h1, by
        calc κ * (upperLog (φ z)).im ≤ κ * π := by gcongr
          _ = b - a := by rw [hκ]; field_simp⟩
    have hn0' : n = 0 := by
      by_contra hne'
      rcases lt_or_gt_of_ne hne' with hneg | hpos
      · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
        nlinarith [ht.2, hk.1]
      · have : (1 : ℝ) ≤ n := by exact_mod_cast hpos
        nlinarith [ht.1, hk.2]
    subst hn0'
    simp at him' hn
    refine ⟨⟨by linarith [hk.1], by linarith [hk.2]⟩, ?_⟩
    rw [← exp_upperLog hn0]
    congr 1
    rw [eq_div_iff (ofReal_ne_zero.2 hκpos.ne')]
    push_cast
    linear_combination hn
  split_ifs with htab
  swap
  · convert Set.encard_empty (α := ℂ)
    exact eq_empty_of_forall_notMem fun z hz => htab (hsol z hz.1 hz.2.1 hz.2.2).1
  set w : ℂ := ((Real.log s : ℂ) + ((t - a : ℝ) : ℂ) * I) / κ with hw
  have hwim : w.im ∈ Icc 0 π := by
    rw [hw, div_ofReal_im]
    simp only [add_im, ofReal_im, zero_add, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
      add_zero]
    refine ⟨div_nonneg (by linarith [htab.1]) hκpos.le, (div_le_iff₀ hκpos).2 ?_⟩
    rw [hκ]
    field_simp
    linarith [htab.2]
  have hwre : Real.exp w.re < η := by
    rw [hw, div_ofReal_re]
    simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one, sub_zero,
      add_zero]
    rw [← Real.exp_log hη, Real.exp_lt_exp, div_lt_iff₀ hκpos]
    calc Real.log s < Real.log (Real.exp (κ * Real.log η)) := Real.log_lt_log hs.1 hs.2
      _ = Real.log η * κ := by rw [Real.log_exp]; ring
  obtain ⟨z, hz, hzw⟩ := hηs (show exp w ∈ ball (0 : ℂ) η by
    rwa [mem_ball_zero_iff, Complex.norm_exp])
  have hzim : 0 ≤ z.im := by
    by_contra hneg
    have hz' : conj z ∈ ball (0 : ℂ) ρ := by simpa using hz
    have hc := hφs z (ball_subset_ball (min_le_right _ _) hz)
    have hsin : 0 ≤ (exp w).im := by
      rw [exp_im]
      exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi hwim.1 hwim.2)
    have hne0 : conj z ≠ 0 := fun e0 => hneg (by
      have : z = 0 := by simpa using e0
      simp [this])
    have h2 := (hφf _ (ball_subset_ball (min_le_right _ _) hz')
      (by simpa using (not_le.1 hneg).le) hne0).2.1
    rw [hc, conj_im, hzw] at h2
    have heq : φ (conj z) = φ z := by
      rw [hc, hzw, conj_eq_iff_im.2 (by linarith)]
    have := congrArg Complex.im (hinj hz' hz heq)
    rw [conj_im] at this
    linarith [not_le.1 hneg]
  refine Set.encard_eq_one.2 ⟨z, eq_singleton_iff_unique_mem.2 ⟨⟨hz, hzim, ?_⟩, fun z' hz' =>
    hinj hz'.1 hz ((hsol z' hz'.1 hz'.2.1 hz'.2.2).2.trans hzw.symm)⟩⟩
  have hz0 : z ≠ 0 := fun e0 => exp_ne_zero w (by rw [← hzw, e0, hφ0])
  rw [(hφf z (ball_subset_ball (min_le_right _ _) hz) hzim hz0).2.2, hzw,
    upperLog_exp (by linarith [hwim.1]) (by linarith [hwim.2]), hw,
    mul_div_cancel₀ _ (ofReal_ne_zero.2 hκpos.ne')]
  conv_rhs => rw [← Real.exp_log hs.1, ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

end SectorPuncture
