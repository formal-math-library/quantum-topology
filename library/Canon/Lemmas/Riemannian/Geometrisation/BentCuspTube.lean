/-
A tube of scalar curvature at least -6 that ends as the thin end of a cusp.
-/
import Canon.Lemmas.Riemannian.Geometrisation.CuspFilling

/-!
# Tubes bent to a decreasing cusp

The tube of `Riemannian.exists_cusp_filling` ends as a cusp in the direction of growing tori.
Where both of its logarithmic derivatives are `1` they are bent down to `-1` by a monotone step
`1 - 2 s`; the bound on `f''/f + h''/h + f'h'/(fh)` survives as `3 - 12 s (1 - s) - 4 s' ≤ 3`.
So a tube closes a cusp on the side of the core, with a volume at most the area of the torus
where they meet.

* `Riemannian.exists_bent_cusp_filling`: the warping functions.
-/

open Filter Set
open scoped ContDiff Topology

noncomputable section

namespace Riemannian

/-- **A tube can end as the thin end of a cusp.** For every `A > 0` there are `0 < r₀ ≤ R` and
smooth `f`, `h`, positive for `r > 0`, equal to `sinh`, `cosh` up to `r₀` and decreasing
exponentials from `R` on, with `f R = A`, with `f''/f + h''/h + f'h'/(fh) ≤ 3` and with
`∫₀ᴿ f h ≤ f(R) h(R)`. -/
theorem exists_bent_cusp_filling {A : ℝ} (hA : 0 < A) :
    ∃ (r₀ R : ℝ) (f h : ℝ → ℝ), 0 < r₀ ∧ r₀ ≤ R ∧ ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ h ∧
      (∀ r, r ≤ r₀ → f r = Real.sinh r ∧ h r = Real.cosh r) ∧
      (∀ r, R ≤ r → f r = A * Real.exp (R - r) ∧ h r = h R * Real.exp (R - r)) ∧
      f R = A ∧ (∀ r, 0 < r → 0 < f r) ∧ (∀ r, 0 < h r) ∧
      (∀ r, 0 < r → deriv (deriv f) r / f r + deriv (deriv h) r / h r +
        deriv f r * deriv h r / (f r * h r) ≤ 3) ∧
      (∫ r in (0 : ℝ)..R, f r * h r) ≤ f R * h R := by
  obtain ⟨r₀, ρ, f, h, hr₀, hr₀ρ, hf, hh, hnear, hfar, hfa, hfpos, hhpos, hric, hint⟩ :=
    exists_cusp_filling hA
  have hfρ : 0 < f ρ := hfpos ρ (hr₀.trans hr₀ρ)
  -- the bend starts at `b`, where `f = A exp (1/16)`
  set b : ℝ := ρ + Real.log (A / f ρ) + 1 / 16 with hb
  have hlog : 0 ≤ Real.log (A / f ρ) := Real.log_nonneg ((one_le_div hfρ).2 hfa)
  have hρb : ρ < b := by linarith
  have hb0 : 0 < b := by linarith
  have hfb : f b = A * Real.exp (1 / 16) := by
    rw [(hfar b hρb.le).1, show b - ρ = Real.log (A / f ρ) + 1 / 16 by rw [hb]; ring,
      Real.exp_add, Real.exp_log (div_pos hA hfρ)]
    field_simp
  set s : ℝ → ℝ := fun t => Real.smoothTransition ((t - b) * 16) with hsdef
  have hsc : ContDiff ℝ ∞ s :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).mul contDiff_const)
  have hs0 : ∀ t, 0 ≤ s t := fun t => Real.smoothTransition.nonneg _
  have hs1 : ∀ t, s t ≤ 1 := fun t => Real.smoothTransition.le_one _
  have hsle : ∀ t, t ≤ b → s t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hsge : ∀ t, b + 1 / 16 ≤ t → s t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hs' : ∀ t, 0 ≤ deriv s t := fun t => Monotone.deriv_nonneg fun x y hxy =>
    Real.smoothTransition.monotone (by linarith)
  set ψ : ℝ → ℝ := fun t => -2 * s t with hψdef
  have hψc : ContDiff ℝ ∞ ψ := contDiff_const.mul hsc
  set E : ℝ → ℝ := fun r => Real.exp (∫ t in (0 : ℝ)..r, ψ t) with hEdef
  have hψi : ∀ x y, IntervalIntegrable ψ MeasureTheory.volume x y := fun x y =>
    hψc.continuous.intervalIntegrable x y
  have hE0 : ∀ r, r ≤ b → E r = 1 := fun r hr => by
    rw [hEdef]
    simp only
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => by
      simp [hψdef, hsle t (ht.2.trans (max_le hb0.le hr))]]
    simp
  have hEle : ∀ r, b ≤ r → E r ≤ 1 ∧ Real.exp (-(2 * (r - b))) ≤ E r := fun r hr => by
    have h0 : ∫ t in (0 : ℝ)..b, ψ t = 0 := by
      simpa [hEdef, Real.exp_eq_one_iff] using hE0 b le_rfl
    have hI : ∫ t in (0 : ℝ)..r, ψ t = ∫ t in b..r, ψ t := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hψi 0 b) (hψi b r), h0, zero_add]
    have h1 : -2 * (r - b) ≤ ∫ t in b..r, ψ t := by
      have := intervalIntegral.integral_mono_on (f := fun _ => (-2 : ℝ)) (g := ψ) hr
        intervalIntegrable_const (hψi b r) fun t _ => by
          simp only [hψdef]
          linarith [hs1 t]
      rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at this
    have h2 : ∫ t in b..r, ψ t ≤ 0 := by
      have := intervalIntegral.integral_mono_on (f := ψ) (g := fun _ => (0 : ℝ)) hr
        (hψi b r) intervalIntegrable_const fun t _ => by
          simp only [hψdef]
          linarith [hs0 t]
      simpa using this
    simp only [hEdef, hI]
    exact ⟨Real.exp_le_one_iff.2 h2, Real.exp_le_exp.2 (by linarith)⟩
  set F : ℝ → ℝ := fun r => f r * E r with hFdef
  set K : ℝ → ℝ := fun r => h r * E r with hKdef
  have hFc : ContDiff ℝ ∞ F := hf.mul (contDiff_exp_integral hψc)
  have hKc : ContDiff ℝ ∞ K := hh.mul (contDiff_exp_integral hψc)
  have hFpos : ∀ r, 0 < r → 0 < F r := fun r hr => mul_pos (hfpos r hr) (Real.exp_pos _)
  have hKpos : ∀ r, 0 < K r := fun r => mul_pos (hhpos r) (Real.exp_pos _)
  have hexp : ∀ g : ℝ → ℝ, (∀ r, ρ ≤ r → g r = g ρ * Real.exp (r - ρ)) → ∀ r, ρ < r →
      deriv g r = g r ∧ deriv (deriv g) r = g r := fun g hg r hr => by
    have hd : ∀ x, ρ < x → deriv g x = g x := fun x hx => by
      have he : g =ᶠ[𝓝 x] fun y => g ρ * Real.exp (y - ρ) :=
        eventually_of_mem (Ioi_mem_nhds hx) fun y hy => hg y (le_of_lt hy)
      rw [he.deriv_eq, ((((hasDerivAt_id' x).sub_const ρ).exp).const_mul (g ρ)).deriv, hg x hx.le,
        mul_one]
    have he : deriv g =ᶠ[𝓝 r] g := eventually_of_mem (Ioi_mem_nhds hr) hd
    exact ⟨hd r hr, he.deriv_eq.trans (hd r hr)⟩
  -- beyond `b + 1/16` the bent functions decrease exponentially
  have hdec : ∀ g : ℝ → ℝ, (∀ r, ρ ≤ r → g r = g ρ * Real.exp (r - ρ)) →
      ∀ r, b + 1 / 16 ≤ r →
        g r * E r = g (b + 1 / 16) * E (b + 1 / 16) * Real.exp (b + 1 / 16 - r) := fun g hg r hr => by
    have hI : ∫ t in (0 : ℝ)..r, ψ t =
        (∫ t in (0 : ℝ)..(b + 1 / 16), ψ t) + -2 * (r - (b + 1 / 16)) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hψi 0 (b + 1 / 16))
        (hψi (b + 1 / 16) r), intervalIntegral.integral_congr (a := b + 1 / 16)
          (g := fun _ => (-2 : ℝ)) fun t ht => by
            rw [uIcc_of_le hr] at ht
            simp [hψdef, hsge t ht.1]]
      simp [mul_comm]
    rw [hg r (by linarith), hg (b + 1 / 16) (by linarith)]
    simp only [hEdef, hI, Real.exp_add]
    simp only [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  set P := F (b + 1 / 16) with hPdef
  set R : ℝ := b + 1 / 16 + Real.log (P / A) with hRdef
  have hfb16 : f (b + 1 / 16) = f b * Real.exp (1 / 16) := by
    rw [(hfar (b + 1 / 16) (by linarith)).1, (hfar b hρb.le).1, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hAP : A ≤ P ∧ P ≤ A * Real.exp (1 / 8) := by
    obtain ⟨h1, h2⟩ := hEle (b + 1 / 16) (by linarith)
    have e : f (b + 1 / 16) = A * Real.exp (1 / 8) := by
      rw [hfb16, hfb, mul_assoc, ← Real.exp_add]
      norm_num
    refine ⟨?_, ?_⟩
    · calc A = f (b + 1 / 16) * Real.exp (-(1 / 8)) := by
            rw [e, mul_assoc, ← Real.exp_add]; simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_of_eq_of_le (by congr 1; ring) h2)
            (hfpos _ (by linarith)).le
    · exact (mul_le_of_le_one_right (hfpos _ (by linarith)).le h1).trans_eq e
  have hP0 : 0 < P := hA.trans_le hAP.1
  have hR1 : b + 1 / 16 ≤ R := le_add_of_nonneg_right (Real.log_nonneg ((one_le_div hA).2 hAP.1))
  have hR2 : R ≤ b + 3 / 16 := by
    have : Real.log (P / A) ≤ 1 / 8 := by
      rw [Real.log_le_iff_le_exp (div_pos hP0 hA), div_le_iff₀ hA]
      linarith [hAP.2]
    linarith
  have hFR : F R = A := by
    rw [hFdef]
    simp only
    rw [hdec f (fun r hr => (hfar r hr).1) R hR1]
    change P * Real.exp (b + 1 / 16 - R) = A
    rw [show b + 1 / 16 - R = -Real.log (P / A) by rw [hRdef]; ring, Real.exp_neg,
      Real.exp_log (div_pos hP0 hA)]
    field_simp
  have hfarR : ∀ g : ℝ → ℝ, (∀ r, ρ ≤ r → g r = g ρ * Real.exp (r - ρ)) → ∀ r, R ≤ r →
      g r * E r = g R * E R * Real.exp (R - r) := fun g hg r hr => by
    rw [hdec g hg r (hR1.trans hr), hdec g hg R hR1,
      mul_assoc (g (b + 1 / 16) * E (b + 1 / 16)), ← Real.exp_add]
    congr 2
    ring
  refine ⟨r₀, R, F, K, hr₀, by linarith, hFc, hKc, fun r hr => ?_, fun r hr => ⟨?_, ?_⟩, hFR,
    hFpos, hKpos, fun r hr => ?_, ?_⟩
  · obtain ⟨e1, e2⟩ := hnear r hr
    simp [hFdef, hKdef, hE0 r (by linarith), e1, e2]
  · rw [← hFR]
    exact hfarR f (fun r hr => (hfar r hr).1) r hr
  · exact hfarR h (fun r hr => (hfar r hr).2) r hr
  · -- the bound on the scalar curvature
    have hdE : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → g r ≠ 0 →
        deriv (fun x => g x * E x) r / (g r * E r) = deriv g r / g r + ψ r ∧
        deriv (deriv fun x => g x * E x) r / (g r * E r) =
          deriv (deriv g) r / g r + 2 * ψ r * (deriv g r / g r) + ψ r ^ 2 + deriv ψ r := by
      intro g hg hg0
      have hd1 : ∀ x, HasDerivAt (fun x => g x * E x) ((deriv g x + g x * ψ x) * E x) x :=
        fun x => hasDerivAt_mul_exp_integral (hg.differentiable (by simp) x).hasDerivAt
          hψc.continuous
      have hg2 : HasDerivAt (fun x => deriv g x + g x * ψ x)
          (deriv (deriv g) r + (deriv g r * ψ r + g r * deriv ψ r)) r :=
        ((contDiff_infty_iff_deriv.1 hg).2.differentiable (by simp) r).hasDerivAt.add
          ((hg.differentiable (by simp) r).hasDerivAt.mul
            (hψc.differentiable (by simp) r).hasDerivAt)
      have hd2 := hasDerivAt_mul_exp_integral hg2 hψc.continuous
      have hE : E r ≠ 0 := (Real.exp_pos _).ne'
      rw [show deriv (fun x => g x * E x) = fun x => (deriv g x + g x * ψ x) * E x from
        funext fun x => (hd1 x).deriv, hd2.deriv]
      constructor
      · field_simp
      · rw [hEdef]
        field_simp
        ring
    obtain ⟨e1, e2⟩ := hdE f hf (hfpos r hr).ne'
    obtain ⟨e3, e4⟩ := hdE h hh (hhpos r).ne'
    rw [mul_div_mul_comm]
    simp only [hFdef, hKdef]
    rw [e1, e2, e3, e4]
    have hψ' : deriv ψ r = -2 * deriv s r := deriv_const_mul_field _
    have h0 := hric r hr
    rw [mul_div_mul_comm] at h0
    have hd := hs' r
    rcases le_or_gt r b with hrb | hrb
    · rw [hψ']
      simp only [hψdef, hsle r hrb]
      linarith
    · obtain ⟨f1, f2⟩ := hexp f (fun r hr => (hfar r hr).1) r (hρb.trans hrb)
      obtain ⟨g1, g2⟩ := hexp h (fun r hr => (hfar r hr).2) r (hρb.trans hrb)
      rw [f1, f2, g1, g2, div_self (hfpos r hr).ne', div_self (hhpos r).ne', hψ']
      simp only [hψdef]
      linarith [mul_nonneg (hs0 r) (sub_nonneg.2 (hs1 r))]
  · -- the volume
    have hFK : Continuous fun r => F r * K r := hFc.continuous.mul hKc.continuous
    have hi : ∀ x y, IntervalIntegrable (fun r => F r * K r) MeasureTheory.volume x y :=
      fun x y => hFK.intervalIntegrable x y
    have hKR : K R = h ρ / f ρ * A := by
      rw [← hFR]
      simp only [hFdef, hKdef]
      rw [(hfar R (by linarith)).1, (hfar R (by linarith)).2]
      field_simp
    have hk : 0 < h ρ / f ρ := div_pos (hhpos ρ) hfρ
    have hfb' : ∀ r, ρ ≤ r → h r = h ρ / f ρ * f r := fun r hr => by
      rw [(hfar r hr).1, (hfar r hr).2]
      field_simp
    have hM : ∀ r ∈ Icc b R, F r * K r ≤ h ρ / f ρ * (A * Real.exp (1 / 4)) ^ 2 := fun r hr => by
      have hfr : F r ≤ A * Real.exp (1 / 4) := by
        refine (mul_le_of_le_one_right (hfpos r (by linarith [hr.1])).le (hEle r hr.1).1).trans ?_
        calc f r = f b * Real.exp (r - b) := by
              rw [(hfar r (by linarith [hr.1])).1, (hfar b hρb.le).1, mul_assoc, ← Real.exp_add]
              congr 2
              ring
          _ ≤ A * Real.exp (1 / 4) := by
              rw [hfb, mul_assoc, ← Real.exp_add]
              gcongr
              linarith [hr.2]
      have hKr : K r = h ρ / f ρ * F r := by
        simp only [hKdef, hFdef]
        rw [hfb' r (by linarith [hr.1])]
        ring
      rw [hKr, ← mul_assoc, mul_comm (F r), mul_assoc, ← sq]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hFpos r (by linarith [hr.1])).le hfr 2) hk.le
    have h1 : ∫ r in (0 : ℝ)..b, F r * K r ≤ h ρ / f ρ * (A * Real.exp (1 / 16)) ^ 2 / 2 := by
      rw [intervalIntegral.integral_congr (g := fun r => f r * h r) fun t ht => by
        rw [uIcc_of_le hb0.le] at ht
        simp [hFdef, hKdef, hE0 t ht.2]]
      refine (hint b hρb.le).le.trans_eq ?_
      rw [hfb' b hρb.le, hfb]
      ring
    have h2 : ∫ r in b..R, F r * K r ≤ 3 / 16 * (h ρ / f ρ * (A * Real.exp (1 / 4)) ^ 2) := by
      refine (intervalIntegral.integral_mono_on (by linarith) (hi b R) intervalIntegrable_const
        hM).trans ?_
      rw [intervalIntegral.integral_const, smul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have e1 : Real.exp (1 / 16 : ℝ) ^ 2 ≤ 8 / 7 := by
      rw [sq, ← Real.exp_add]
      have := Real.exp_bound_div_one_sub_of_interval (x := (1 / 8 : ℝ)) (by norm_num) (by norm_num)
      norm_num at this ⊢
      linarith
    have e2 : Real.exp (1 / 4 : ℝ) ^ 2 ≤ 2 := by
      rw [sq, ← Real.exp_add]
      have := Real.exp_bound_div_one_sub_of_interval (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      norm_num at this ⊢
      linarith
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 b) (hi b R), hFR, hKR]
    have hkA : 0 < h ρ / f ρ * A ^ 2 := by positivity
    calc (∫ r in (0 : ℝ)..b, F r * K r) + ∫ r in b..R, F r * K r
        ≤ h ρ / f ρ * A ^ 2 * (Real.exp (1 / 16) ^ 2 / 2 + 3 / 16 * Real.exp (1 / 4) ^ 2) := by
          linarith [h1, h2]
      _ ≤ h ρ / f ρ * A ^ 2 * 1 := mul_le_mul_of_nonneg_left (by linarith) hkA.le
      _ = _ := by ring

end Riemannian
