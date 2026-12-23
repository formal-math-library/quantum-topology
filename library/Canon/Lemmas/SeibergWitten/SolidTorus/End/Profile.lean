/-
Exponential decay of the vortex equation on a cylindrical end.
-/
import Canon.Lemmas.SeibergWitten.SolidTorus.RadialVortex
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The profile of a vortex on the end of the solid torus

Where the metric factor is `1 / σ` the logarithm `f` of `σ ^ k exp v`, as a function of
`t = log σ / 2`, solves `f'' = r (exp f - 1)`.  A solution which is non-positive and tends to zero
decays exponentially with its first two derivatives: the energy `f' ^ 2 / 2 - r (exp f - f - 1)`
is zero, and `f' ^ 2 - μ ^ 2 f ^ 2` decreases to zero.

## Main definitions

* `SeibergWitten.SolidTorus.endProfile`, `SeibergWitten.SolidTorus.endProfileDeriv`: the profile
  and its derivative.

## Main results

* `SeibergWitten.SolidTorus.exists_exp_decay`: the decay.
* `SeibergWitten.SolidTorus.IsRadialVortex.pow_mul_exp_le_one`: the norm is at most one.
* `SeibergWitten.SolidTorus.IsRadialVortex.exists_endProfile_decay`: the decay of a vortex.
-/

open Set Filter Topology Real

noncomputable section

namespace SeibergWitten.SolidTorus

/-- A function with non-positive derivative on a half-line, tending to zero, is non-negative. -/
theorem nonneg_of_hasDerivAt_nonpos_of_tendsto_zero {G G' : ℝ → ℝ} {t₀ : ℝ}
    (hG : ∀ t, t₀ ≤ t → HasDerivAt G (G' t) t) (hG' : ∀ t, t₀ ≤ t → G' t ≤ 0)
    (hlim : Tendsto G atTop (𝓝 0)) {t : ℝ} (ht : t₀ ≤ t) : 0 ≤ G t :=
  le_of_tendsto hlim <| eventually_atTop.2 ⟨t, fun _ hs =>
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici t₀)
      (fun x hx => (hG x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hG x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => hG' x (interior_subset hx)) ht (mem_Ici.2 (ht.trans hs)) hs⟩

/-- **Decay of the vortex equation**: a non-positive solution of `f'' = r (exp f - 1)` which tends
to zero decays exponentially with its first two derivatives. -/
theorem exists_exp_decay {f f' : ℝ → ℝ} {r t₀ : ℝ} (hr : 0 < r)
    (hf : ∀ t, t₀ ≤ t → HasDerivAt f (f' t) t)
    (hf' : ∀ t, t₀ ≤ t → HasDerivAt f' (r * (exp (f t) - 1)) t)
    (hle : ∀ t, t₀ ≤ t → f t ≤ 0) (hlim : Tendsto f atTop (𝓝 0)) :
    ∃ μ > 0, ∃ C, ∀ t, t₀ ≤ t → |f t| ≤ C * exp (-(μ * t)) ∧ |f' t| ≤ C * exp (-(μ * t)) ∧
      |r * (exp (f t) - 1)| ≤ C * exp (-(μ * t)) := by
  have hexp : ∀ t, t₀ ≤ t → exp (f t) ≤ 1 := fun t ht => exp_le_one_iff.2 (hle t ht)
  have hanti : AntitoneOn f' (Ici t₀) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici t₀)
      (fun x hx => (hf' x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hf' x (interior_subset hx)).hasDerivWithinAt)
      fun x hx => mul_nonpos_of_nonneg_of_nonpos hr.le
        (by linarith [hexp x (interior_subset (s := Ici t₀) hx)])
  -- a slope with a sign would move `f` to infinity
  have hnonneg : ∀ t, t₀ ≤ t → 0 ≤ f' t := fun t ht => by
    by_contra h
    push Not at h
    have hlow : ∀ u, t ≤ u → f u ≤ f t + f' t * (u - t) := fun u hu => by
      have h1 := image_le_of_deriv_right_le_deriv_boundary (f := f) (a := t) (b := u) (f' := f')
        (B := fun x => f t + f' t * (x - t)) (B' := fun _ => f' t)
        (fun x hx => (hf x (ht.trans hx.1)).continuousAt.continuousWithinAt)
        (fun x hx => (hf x (ht.trans hx.1)).hasDerivWithinAt) (by simp)
        (by fun_prop)
        (fun x _ => by simpa using ((((hasDerivAt_id x).sub_const t).const_mul (f' t)).const_add
          (f t)).hasDerivWithinAt)
        (fun x hx => hanti ht (mem_Ici.2 (ht.trans hx.1)) hx.1)
      exact h1 (right_mem_Icc.2 hu)
    have hbot : Tendsto (fun u => f t + f' t * (u - t)) atTop atBot :=
      tendsto_atBot_add_const_left _ _
        ((tendsto_atTop_add_const_right _ (-t) tendsto_id).const_mul_atTop_of_neg h)
    exact not_tendsto_nhds_of_tendsto_atBot
      (tendsto_atBot_mono' _ (eventually_atTop.2 ⟨t, hlow⟩) hbot) 0 hlim
  have hmono : ∀ t, t₀ ≤ t → f t₀ ≤ f t := fun t ht =>
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici t₀)
      (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hf x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => hnonneg x (interior_subset hx)) (self_mem_Ici) ht ht
  have hlim' : Tendsto f' atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun ε hε => eventually_atTop.2 ⟨t₀, fun t ht =>
      hε.trans_le (hnonneg t ht)⟩, fun ε hε => ?_⟩
    by_contra hcon
    have hbig : ∀ u, t₀ ≤ u → ε ≤ f' u := fun u hu => by
      by_contra h'
      exact hcon (eventually_atTop.2 ⟨u, fun s hs =>
        lt_of_le_of_lt (hanti hu (mem_Ici.2 (hu.trans hs)) hs) (not_le.1 h')⟩)
    have hlow : ∀ u, t₀ ≤ u → f t₀ + ε * (u - t₀) ≤ f u := fun u hu => by
      have h1 := image_le_of_deriv_right_le_deriv_boundary (a := t₀) (b := u)
        (f := fun x => -f x) (f' := fun x => -f' x)
        (B := fun x => -(f t₀ + ε * (x - t₀))) (B' := fun _ => -ε)
        (fun x hx => (hf x hx.1).neg.continuousAt.continuousWithinAt)
        (fun x hx => (hf x hx.1).neg.hasDerivWithinAt) (by simp) (by fun_prop)
        (fun x _ => (((((hasDerivAt_id' x).sub_const t₀).const_mul ε).const_add
          (f t₀)).fun_neg.congr_deriv (by simp)).hasDerivWithinAt)
        (fun x hx => neg_le_neg (hbig x hx.1))
      linarith [h1 (right_mem_Icc.2 hu)]
    have htop : Tendsto (fun u => f t₀ + ε * (u - t₀)) atTop atTop :=
      tendsto_atTop_add_const_left _ _
        ((tendsto_atTop_add_const_right _ (-t₀) tendsto_id).const_mul_atTop hε)
    exact not_tendsto_nhds_of_tendsto_atTop
      (tendsto_atTop_mono' _ (eventually_atTop.2 ⟨t₀, hlow⟩) htop) 0 hlim
  -- the energy vanishes
  set E : ℝ → ℝ := fun t => f' t ^ 2 / 2 - r * (exp (f t) - f t - 1) with hE
  have hEd : ∀ t, t₀ ≤ t → HasDerivAt E 0 t := fun t ht =>
    ((((hf' t ht).pow 2).div_const 2).sub
      (((((hf t ht).exp).sub (hf t ht)).sub_const 1).const_mul r)).congr_deriv (by
        simp
        ring)
  have hEl : Tendsto E atTop (𝓝 0) := by
    simpa [hE] using (hlim'.pow 2).div_const 2 |>.sub
      (((((continuous_exp.tendsto _).comp hlim).sub hlim).sub_const 1).const_mul r)
  have hE0 : ∀ t, t₀ ≤ t → E t = 0 := fun t ht =>
    le_antisymm
      (neg_nonneg.1 (nonneg_of_hasDerivAt_nonpos_of_tendsto_zero (G := fun s => -E s)
        (fun s hs => (hEd s hs).neg) (fun _ _ => by simp) (by simpa using hEl.neg) ht))
      (nonneg_of_hasDerivAt_nonpos_of_tendsto_zero hEd (fun _ _ => le_rfl) hEl ht)
  have hupper : ∀ t, t₀ ≤ t → f' t ≤ sqrt r * -f t := fun t ht => by
    have hx := hle t ht
    have hsq : exp (f t) - f t - 1 ≤ f t ^ 2 / 2 := by
      have h1 : ∀ x : ℝ, HasDerivAt (fun y => y ^ 2 / 2 + 1 + y - exp y) (x + 1 - exp x) x :=
        fun x => ((((((hasDerivAt_id' x).pow 2).div_const 2).add_const 1).add
          (hasDerivAt_id' x)).sub (Real.hasDerivAt_exp x)).congr_deriv (by simp)
      have h2 := antitone_of_hasDerivAt_nonpos h1 (fun x => sub_nonpos.2 (add_one_le_exp x)) hx
      simp at h2
      linarith
    have h2 : f' t ^ 2 ≤ (sqrt r * -f t) ^ 2 := by
      rw [mul_pow, sq_sqrt hr.le]
      have := hE0 t ht
      simp only [hE] at this
      nlinarith
    exact (pow_le_pow_iff_left₀ (hnonneg t ht) (mul_nonneg (sqrt_nonneg r) (by linarith))
      two_ne_zero).1 h2
  -- the comparison
  set lam := r / (1 - f t₀) with hlamdef
  have hden : 0 < 1 - f t₀ := by linarith [hle t₀ le_rfl]
  have hlam : 0 < lam := div_pos hr hden
  have hforce : ∀ t, t₀ ≤ t → r * (exp (f t) - 1) ≤ lam * f t := fun t ht => by
    have hx := hle t ht
    have h1 : exp (f t) * (1 - f t) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left (add_one_le_exp (-f t)) (exp_pos (f t)).le
      rw [← exp_add, add_neg_cancel, exp_zero] at this
      linarith
    have h2 : exp (f t) - 1 ≤ f t / (1 - f t₀) := by
      rw [le_div_iff₀ hden]
      nlinarith [hexp t ht, hmono t ht]
    rw [hlamdef, div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h2 hr.le
  have hlower : ∀ t, t₀ ≤ t → sqrt lam * -f t ≤ f' t := fun t ht => by
    have hG := nonneg_of_hasDerivAt_nonpos_of_tendsto_zero
      (G := fun s => f' s ^ 2 - lam * f s ^ 2) (t₀ := t₀)
      (fun s hs => ((hf' s hs).pow 2).sub (((hf s hs).pow 2).const_mul lam))
      (fun s hs => by
        simp
        nlinarith [mul_le_mul_of_nonneg_left (hforce s hs) (hnonneg s hs)])
      (by simpa using (hlim'.pow 2).sub ((hlim.pow 2).const_mul lam)) ht
    refine (pow_le_pow_iff_left₀ (mul_nonneg (sqrt_nonneg _) (by linarith [hle t ht]))
      (hnonneg t ht) two_ne_zero).1 ?_
    rw [mul_pow, sq_sqrt hlam.le]
    linarith [show (-f t) ^ 2 = f t ^ 2 by ring]
  set μ := sqrt lam with hμdef
  have hdecay : ∀ t, t₀ ≤ t → -f t ≤ -f t₀ * exp (μ * t₀) * exp (-(μ * t)) := fun t ht => by
    have hanti' : AntitoneOn (fun s => -f s * exp (μ * s)) (Ici t₀) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici t₀)
        (fun x hx => ((hf x hx).continuousAt.neg.mul (by fun_prop)).continuousWithinAt)
        (fun x hx => ((hf x (interior_subset hx)).neg.mul
          (((hasDerivAt_id' x).const_mul μ).exp)).hasDerivWithinAt)
        fun x hx => by
          have h1 := mul_le_mul_of_nonneg_right (hlower x (interior_subset (s := Ici t₀) hx))
            (exp_pos (μ * x)).le
          simp
          linarith
    calc -f t = -f t * exp (μ * t) * exp (-(μ * t)) := by
          rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hanti' self_mem_Ici (mem_Ici.2 ht) ht) (exp_pos _).le
  refine ⟨μ, sqrt_pos.2 hlam, (1 + sqrt r + r) * (-f t₀ * exp (μ * t₀)), fun t ht => ?_⟩
  have hg : 0 ≤ -f t := by linarith [hle t ht]
  have hB := hdecay t ht
  have hfac : ∀ c, c ≤ 1 + sqrt r + r → 0 ≤ c →
      c * -f t ≤ (1 + sqrt r + r) * (-f t₀ * exp (μ * t₀)) * exp (-(μ * t)) := fun c hc hc0 => by
    rw [mul_assoc]
    exact mul_le_mul hc hB hg (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_of_nonpos (hle t ht)]
    linarith [hfac 1 (by linarith [sqrt_nonneg r]) zero_le_one]
  · rw [abs_of_nonneg (hnonneg t ht)]
    exact (hupper t ht).trans (hfac _ (by linarith) (sqrt_nonneg r))
  · rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hr.le (by linarith [hexp t ht]))]
    refine le_trans ?_ (hfac r (by linarith [sqrt_nonneg r]) hr.le)
    nlinarith [add_one_le_exp (f t)]

variable {q : ℝ → ℝ} {k : ℕ}

/-- For a bounded metric factor with infinite integral the norm of a vortex is at most one. -/
theorem IsRadialVortex.pow_mul_exp_le_one {v w : ℝ → ℝ} (h : IsRadialVortex q k v w)
    (hqc : ContinuousOn q (Ici 0)) (hq : ∀ σ, 0 ≤ σ → 0 ≤ q σ) {L : ℝ}
    (hL : ∀ σ, 0 ≤ σ → q σ ≤ L) (hdiv : Tendsto (fun T => ∫ τ in (0 : ℝ)..T, q τ) atTop atTop)
    {σ : ℝ} (hσ : 0 ≤ σ) : σ ^ k * exp (v σ) ≤ 1 := by
  obtain ⟨v', w', h', -, hle, -⟩ := exists_isRadialVortex hqc hq hL hdiv k
  rw [h.eq hq h' hσ]
  exact hle σ hσ

/-- The logarithm of `σ ^ k exp v` at `σ = exp (2 t)`. -/
def endProfile (k : ℕ) (v : ℝ → ℝ) (t : ℝ) : ℝ := 2 * k * t + v (exp (2 * t))

/-- Its derivative, for `v' = u`. -/
def endProfileDeriv (k : ℕ) (u : ℝ → ℝ) (t : ℝ) : ℝ := 2 * (k + exp (2 * t) * u (exp (2 * t)))

theorem exp_endProfile (k : ℕ) (v : ℝ → ℝ) (t : ℝ) :
    exp (endProfile k v t) = exp (2 * t) ^ k * exp (v (exp (2 * t))) := by
  rw [endProfile, exp_add, ← exp_nat_mul]
  ring_nf

/-- The derivative of `exp (2 t)`. -/
theorem hasDerivAt_exp_two_mul (t : ℝ) :
    HasDerivAt (fun s => exp (2 * s)) (exp (2 * t) * 2) t :=
  (((hasDerivAt_id' t).const_mul 2).exp).congr_deriv (by ring)

/-- The derivative of the profile. -/
theorem IsRadialVortex.hasDerivAt_endProfile {v u : ℝ → ℝ}
    (h : IsRadialVortex q k v fun σ => σ * u σ) (t : ℝ) :
    HasDerivAt (endProfile k v) (endProfileDeriv k u t) t :=
  (((hasDerivAt_id' t).const_mul (2 * (k : ℝ))).add
    ((h.hasDerivAt (exp (2 * t)) (exp_pos _)).comp t (hasDerivAt_exp_two_mul t))).congr_deriv (by
      have := (exp_pos (2 * t)).ne'
      simp [endProfileDeriv]
      field_simp)

/-- **The equation of the profile** where the metric factor is `(r / 4) / σ`. -/
theorem IsRadialVortex.hasDerivAt_endProfileDeriv {v u : ℝ → ℝ}
    (h : IsRadialVortex q k v fun σ => σ * u σ) {r : ℝ} {t : ℝ}
    (hq : q (exp (2 * t)) = r / 4 / exp (2 * t)) :
    HasDerivAt (endProfileDeriv k u) (r * (exp (endProfile k v t) - 1)) t := by
  have hflux := (h.hasDerivAt_flux (exp (2 * t)) (exp_pos _)).comp t (hasDerivAt_exp_two_mul t)
  have h1 : HasDerivAt (endProfileDeriv k u) _ t := (hflux.const_add (k : ℝ)).const_mul 2
  refine h1.congr_deriv ?_
  have := (exp_pos (2 * t)).ne'
  rw [hq, exp_endProfile]
  field_simp
  ring

/-- **The profile of a vortex decays exponentially** if the metric factor is `(r / 4) / σ` for
`σ ≥ A`. -/
theorem IsRadialVortex.exists_endProfile_decay {v u : ℝ → ℝ}
    (h : IsRadialVortex q k v fun σ => σ * u σ) {r A : ℝ} (hr : 0 < r)
    (hq : ∀ σ, A ≤ σ → q σ = r / 4 / σ) (hle : ∀ σ, 0 ≤ σ → σ ^ k * exp (v σ) ≤ 1) :
    ∃ μ > 0, ∃ C, ∀ t, A ≤ 2 * t →
      |endProfile k v t| ≤ C * exp (-(μ * t)) ∧ |endProfileDeriv k u t| ≤ C * exp (-(μ * t)) ∧
        |r * (exp (endProfile k v t) - 1)| ≤ C * exp (-(μ * t)) := by
  have hA : ∀ t, A / 2 ≤ t → A ≤ exp (2 * t) := fun t ht => by
    linarith [add_one_le_exp (2 * t)]
  have hlim : Tendsto (endProfile k v) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => exp (2 * t)) atTop atTop :=
      tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop two_pos)
    have h2 := (continuousAt_log one_ne_zero).tendsto.comp (h.tendsto_one.comp h1)
    rw [log_one] at h2
    exact h2.congr fun t => by
      show log (exp (2 * t) ^ k * exp (v (exp (2 * t)))) = _
      rw [← exp_endProfile, log_exp]
  obtain ⟨μ, hμ, C, hC⟩ := exists_exp_decay (t₀ := A / 2) hr
    (fun t _ => h.hasDerivAt_endProfile t)
    (fun t ht => h.hasDerivAt_endProfileDeriv (hq _ (hA t ht)))
    (fun t ht => exp_le_one_iff.1 (by
      rw [exp_endProfile]
      exact hle _ (exp_pos _).le)) hlim
  exact ⟨μ, hμ, C, fun t ht => hC t (by linarith)⟩

end SeibergWitten.SolidTorus

end
