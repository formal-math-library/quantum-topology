/-
The times at which the lines behind the pages of a plug run to a zero.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Collar
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The times of the lines behind the pages

The lines of a field of the plug near a curve of the diagram run from the pages through the flat
ball about the zero of the curve. We give them a new time. It begins as in the pages, and at the end
it is a given function of the distance from the axis of the ball.

## Main result

* `SeibergWitten.HeegaardPlug.PlugField.HasCollar.exists_lineTime`
-/

open Complex Set Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- A bounded function that does not fall and is `r` for `s ≤ s₀`. -/
private theorem exists_bounded {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) (hr' : ∀ s, 0 < deriv r s)
    (s₀ : ℝ) : ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ s ≤ s₀, φ s = r s ∧ 0 < deriv φ s) ∧
      (∀ s, 0 ≤ deriv φ s) ∧ ∀ s, φ s ≤ r (s₀ + 1) := by
  let χ (s : ℝ) : ℝ := Real.smoothTransition (s - s₀)
  let m (s : ℝ) : ℝ := s + χ s * (s₀ + 1 - s)
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have hm : ContDiff ℝ ∞ m := contDiff_id.add (hχ.mul (contDiff_const.sub contDiff_id))
  have hχ' (s : ℝ) : HasDerivAt χ (deriv χ s) s := (hχ.differentiable (by simp) s).hasDerivAt
  have hχ0 (s : ℝ) : 0 ≤ deriv χ s := Monotone.deriv_nonneg fun x y h =>
    Real.smoothTransition.monotone (sub_le_sub_right h s₀)
  have h0 (s : ℝ) (hs : s ≤ s₀) : χ s = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  have h1 (s : ℝ) (hs : s₀ + 1 ≤ s) : χ s = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  have h2 (s : ℝ) : χ s ≤ 1 := Real.smoothTransition.le_one _
  have hm' (s : ℝ) : deriv (r ∘ m) s =
      deriv r (m s) * (1 - χ s + deriv χ s * (s₀ + 1 - s)) := by
    refine ((hr.differentiable (by simp) (m s)).hasDerivAt.comp s (((hasDerivAt_id s).add
      ((hχ' s).mul ((hasDerivAt_id s).const_sub (s₀ + 1)))).congr_deriv ?_)).deriv
    simp
    ring
  refine ⟨r ∘ m, hr.comp hm, fun s hs => ⟨by simp [m, h0 s hs], ?_⟩, fun s => ?_, fun s => ?_⟩
  · rw [hm', h0 s hs]
    exact mul_pos (hr' _) (by nlinarith [hχ0 s])
  · rw [hm']
    refine mul_nonneg (hr' _).le (add_nonneg (sub_nonneg.2 (h2 s)) ?_)
    obtain hs | hs := le_total s (s₀ + 1)
    · exact mul_nonneg (hχ0 s) (sub_nonneg.2 hs)
    · rw [IsLocalMax.deriv_eq_zero (.of_forall fun t => (h2 t).trans (h1 s hs).ge), zero_mul]
  · refine (strictMono_of_deriv_pos hr').monotone ?_
    obtain hs | hs := le_total s (s₀ + 1)
    · nlinarith [h2 s]
    · simp [m, h1 s hs]

/-- The distances from the axis at the times `t`. They fall, they are not too small before the end,
and the last ones are prescribed. -/
private theorem exists_radius {δ δ₁ ρ κ : ℝ} (hδ : 0 < δ) (hδ₁ : 0 < δ₁) (hρ : 0 < ρ) (hκ : 0 < κ)
    {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) (hr' : ∀ s, 0 < deriv r s) (hr0 : 0 < r 0) (K : ℝ) {s₀ : ℝ}
    (hs₀ : 0 ≤ s₀) :
    ∀ᶠ μ in 𝓝[>] (0 : ℝ), ∀ l > 0, ρ ^ 2 * l ^ 3 = μ ^ 2 → ∃ Q : ℝ → ℝ, ContDiff ℝ ∞ Q ∧
      (∀ t, deriv Q t < 0) ∧ (∀ t ∈ Ioo 0 (μ * Real.log (κ / μ)), 0 < Q t ∧ δ * Q t ^ 2 < 4 * δ₁ ∧
        (t < μ * Real.log (κ / μ) - μ * (s₀ + 1) → δ₁ ≤ δ * Q t ^ 2) ∧
        δ₁ * Real.exp (-2 * t / μ) ≤ δ * Q t ^ 2 ∧
          ∀ s ≤ s₀, t ≤ μ * Real.log (κ / μ) - μ * s → l * r s ≤ Q t) ∧
      ∀ s ∈ Ioc 0 s₀, μ / 2 ≤ μ * Real.log (κ / μ) - μ * s ∧ K * μ ^ 2 ≤ δ * (l * r s) ^ 2 ∧
        Q (μ * Real.log (κ / μ) - μ * s) = l * r s := by
  obtain ⟨φ, hφ, hφr, hφ0, hφB⟩ := exists_bounded hr hr' s₀
  have hφm : Monotone φ := monotone_of_deriv_nonneg (hφ.differentiable (by simp)) hφ0
  let R₁ := √(δ₁ / δ)
  have hR₁ : 0 < R₁ := Real.sqrt_pos.2 (by positivity)
  have hδR : δ * R₁ ^ 2 = δ₁ := by
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  have hη : ∀ᶠ l in 𝓝[>] (0 : ℝ), r (s₀ + 1) * l < R₁ / 2 ∧
      δ₁ * (Real.exp (s₀ + 1) / κ) ^ 2 * ρ ^ 2 * l < δ * r 0 ^ 2 ∧ K * ρ ^ 2 * l < δ * r 0 ^ 2 := by
    have h {x y : ℝ} (hy : 0 < y) : ∀ᶠ l in 𝓝[>] (0 : ℝ), x * l < y :=
      ((continuous_const_mul x).tendsto' 0 0 (mul_zero x) |>.eventually_lt_const hy).filter_mono
        nhdsWithin_le_nhds
    exact (h (half_pos hR₁)).and ((h (by positivity)).and (h (by positivity)))
  obtain ⟨η, hη0, hη⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hη
  have e1 : ∀ᶠ μ in 𝓝[>] (0 : ℝ), μ ^ 2 < ρ ^ 2 * η ^ 3 :=
    ((continuous_pow 2).tendsto' 0 0 (by simp) |>.eventually_lt_const
      (mul_pos (pow_pos hρ 2) (pow_pos hη0 3))).filter_mono nhdsWithin_le_nhds
  have e2 : ∀ᶠ μ in 𝓝[>] (0 : ℝ), s₀ + 1 / 2 ≤ Real.log (κ / μ) :=
    (Real.tendsto_log_atTop.comp
      (tendsto_inv_nhdsGT_zero.const_mul_atTop hκ)).eventually_ge_atTop _
  filter_upwards [self_mem_nhdsWithin, e1, e2] with μ (hμ : 0 < μ) h1 h2 l hl hμl
  obtain ⟨hl1, hl2, hl3⟩ := hη ⟨hl, show l < η from by
    rw [← hμl] at h1
    exact lt_of_pow_lt_pow_left₀ 3 (le_of_lt hη0) (lt_of_mul_lt_mul_left h1 (by positivity))⟩
  let S := Real.log (κ / μ)
  let χ (t : ℝ) : ℝ := Real.smoothTransition (S - t / μ - s₀)
  let Q (t : ℝ) : ℝ := l * φ (S - t / μ) + R₁ * (χ t * (1 + Real.exp (-t / μ) / 2))
  have hs : ContDiff ℝ ∞ fun t => S - t / μ := contDiff_const.sub (contDiff_id.div_const μ)
  have hs' (t : ℝ) : HasDerivAt (fun t => S - t / μ) (-(1 / μ)) t :=
    ((hasDerivAt_id t).div_const μ).const_sub S
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (hs.sub contDiff_const)
  have hχ1 (t : ℝ) : 0 ≤ χ t ∧ χ t ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  refine ⟨Q, (contDiff_const.mul (hφ.comp hs)).add (contDiff_const.mul (hχ.mul
    (contDiff_const.add ((Real.contDiff_exp.comp (contDiff_neg.div_const μ)).div_const 2)))),
      fun t => ?_, fun t ht => ?_,
      fun s hs => ?_⟩
  · have h3 : HasDerivAt Q (l * (deriv φ (S - t / μ) * -(1 / μ)) + R₁ * (deriv χ t *
        (1 + Real.exp (-t / μ) / 2) + χ t * (Real.exp (-t / μ) * (-1 / μ) / 2))) t :=
      (((hφ.differentiable (by simp) _).hasDerivAt.comp t (hs' t)).const_mul l).add
        (((hχ.differentiable (by simp) t).hasDerivAt.mul
          ((((hasDerivAt_neg t).div_const μ).exp.div_const 2).const_add 1)).const_mul R₁)
    have h4 : deriv χ t ≤ 0 := Antitone.deriv_nonpos fun x y h =>
      Real.smoothTransition.monotone (by gcongr)
    have h5 := Real.exp_pos (-t / μ)
    have h6 := mul_nonneg hl.le (hφ0 (S - t / μ))
    have h7 : 0 < l * deriv φ (S - t / μ) + R₁ * (χ t * (Real.exp (-t / μ) / 2)) := by
      obtain h8 | h8 := le_or_gt (S - t / μ) s₀
      · exact add_pos_of_pos_of_nonneg (mul_pos hl (hφr _ h8).2)
          (mul_nonneg hR₁.le (mul_nonneg (hχ1 t).1 (half_pos h5).le))
      · exact add_pos_of_nonneg_of_pos h6 (mul_pos hR₁ (mul_pos
          (Real.smoothTransition.pos_of_pos (sub_pos.2 h8)) (half_pos h5)))
    have h8 := mul_nonneg hR₁.le (mul_nonneg (neg_nonneg.2 h4)
      (by positivity : 0 ≤ 1 + Real.exp (-t / μ) / 2))
    have h9 := div_pos h7 hμ
    rw [h3.deriv]
    linear_combination (exp := 1) h8 + h9
  · let e := Real.exp (-t / μ)
    have he0 : 0 < e := Real.exp_pos _
    have he1 : e ≤ 1 :=
      Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by linarith [ht.1]) hμ.le)
    have h3 : 0 < S - t / μ := sub_pos.2 ((div_lt_iff₀' hμ).2 ht.2)
    have h4 : r 0 ≤ φ (S - t / μ) := (hφr 0 hs₀).1 ▸ hφm h3.le
    have h5 := mul_nonneg hR₁.le (mul_nonneg (hχ1 t).1 (by positivity : 0 ≤ 1 + e / 2))
    have h6 := mul_le_mul_of_nonneg_left h4 hl.le
    have h7 : 0 < Q t := add_pos_of_pos_of_nonneg ((mul_pos hl hr0).trans_le h6) h5
    have hR (h : s₀ + 1 ≤ S - t / μ) : R₁ ≤ Q t := by
      have h8 : χ t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
      refine le_add_of_nonneg_of_le ((mul_pos hl hr0).le.trans h6) ?_
      rw [h8, one_mul]
      exact le_mul_of_one_le_right hR₁.le (by linarith)
    refine ⟨h7, ?_, fun h => ?_, ?_, fun s hs ht => ?_⟩
    · have h8 : Q t < 2 * R₁ := by
        have h9 := mul_le_mul_of_nonneg_left (hφB (S - t / μ)) hl.le
        have h10 : χ t * (1 + e / 2) ≤ 1 * (1 + 1 / 2) :=
          mul_le_mul (hχ1 t).2 (by linarith) (by positivity) one_pos.le
        linear_combination (exp := 1) h9 + mul_le_mul_of_nonneg_left h10 hR₁.le + hl1
      rw [← hδR]
      nlinarith [pow_lt_pow_left₀ h8 h7.le two_ne_zero]
    · rw [← hδR]
      have h8 : s₀ + 1 ≤ S - t / μ := by
        rw [le_sub_comm, div_le_iff₀' hμ]
        linarith
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR₁.le (hR h8) 2) hδ.le
    · have h8 : Real.exp (-2 * t / μ) = e ^ 2 := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
      rw [h8]
      obtain h9 | h9 := le_total (s₀ + 1) (S - t / μ)
      · rw [← hδR, mul_assoc, ← mul_pow]
        have h10 := (mul_le_of_le_one_right hR₁.le he1).trans (hR h9)
        gcongr
      · have h10 : e ≤ Real.exp (s₀ + 1) / κ * μ := by
          have : e = Real.exp (S - t / μ) / κ * μ := by
            rw [show e = Real.exp (S - t / μ - S) from congrArg Real.exp (by ring),
              Real.exp_sub _ S, Real.exp_log (by positivity)]
            field_simp
          rw [this]
          gcongr
        refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he0.le h10 2) hδ₁.le).trans ?_
        have h11 : (l * r 0) ^ 2 ≤ Q t ^ 2 :=
          pow_le_pow_left₀ (mul_pos hl hr0).le (h6.trans (le_add_of_nonneg_right h5)) 2
        rw [mul_pow _ μ, ← hμl]
        nlinarith [mul_le_mul_of_nonneg_left hl2.le (sq_nonneg l)]
    · rw [← (hφr s hs).1]
      refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (hφm ?_) hl.le) h5
      rw [le_sub_comm, div_le_iff₀' hμ]
      linarith
  · have h3 : μ * S - μ * s = μ * (S - s) := (mul_sub _ _ _).symm
    have h4 : s ≤ s₀ := hs.2
    have h5 := (strictMono_of_deriv_pos hr').monotone hs.1.le
    refine ⟨?_, ?_, ?_⟩
    · nlinarith
    · have h6 := pow_le_pow_left₀ hr0.le h5 2
      rw [← hμl]
      linear_combination mul_le_mul_of_nonneg_left hl3.le (sq_nonneg l) +
        mul_le_mul_of_nonneg_left h6 (mul_nonneg (sq_nonneg l) hδ.le)
    · have h6 : S - (μ * S - μ * s) / μ = s := by
        field_simp
        ring
      have h7 : χ (μ * S - μ * s) = 0 := Real.smoothTransition.zero_of_nonpos (by
        rw [h6]
        linarith)
      change l * φ (S - (μ * S - μ * s) / μ) + R₁ * (χ (μ * S - μ * s) * _) = _
      rw [h6, h7, (hφr s h4).1]
      ring

/-- A function of the point and the distance from the axis that is strictly decreasing in the
distance gives the times of lines. -/
private theorem exists_time {G : ℂ → ℝ → ℝ} {w δ R₀ δ₁ ρ κ : ℝ} (hδ : 0 < δ) (hδ₁ : 0 < δ₁)
    (hρ : 0 < ρ) (hκ : 0 < κ) (hw : ∀ z R, G (z + w) R = G z R)
    (hG : ∀ z, ∀ R ∈ Ioc 0 R₀, |z.im| < δ * R ^ 2 →
      ContDiffAt ℝ ∞ (fun q : ℂ × ℝ => G q.1 q.2) (z, R) ∧ deriv (G z) R < 0)
    (h0 : ∀ z : ℂ, |z.im| < δ₁ → ∀ t ∈ Icc 0 δ₁, ∃ R ∈ Ioc 0 R₀, 16 * δ₁ < δ * R ^ 2 ∧ G z R = t)
    {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) (hr' : ∀ s, 0 < deriv r s) (hr0 : 0 < r 0) (K : ℝ) {s₀ : ℝ}
    (hs₀ : 0 ≤ s₀) :
    ∀ᶠ μ in 𝓝[>] (0 : ℝ), ∀ l > 0, ρ ^ 2 * l ^ 3 = μ ^ 2 → ∃ θ : ℂ × ℝ → ℝ,
      (∀ z t, θ (z + w, t) = θ (z, t)) ∧ (∀ z, ∀ t ≤ μ / 4, θ (z, t) = t) ∧
      (∀ z : ℂ, ∀ t ∈ Ioo 0 (μ * Real.log (κ / μ)), |z.im| < δ₁ →
        (t < μ * Real.log (κ / μ) - μ * (s₀ + 1) ∨ |z.im| < δ₁ * Real.exp (-2 * t / μ)) →
        ContDiffAt ℝ ∞ θ (z, t) ∧ 0 < deriv (fun t => θ (z, t)) t ∧ 0 < θ (z, t) ∧
          ∃ R ∈ Ioc 0 R₀, |z.im| < δ * R ^ 2 ∧ G z R = θ (z, t) ∧
            ∀ s ∈ Icc 0 s₀, t ≤ μ * Real.log (κ / μ) - μ * s → l * r s ≤ R) ∧
      ∀ z, ∀ s ∈ Ioc 0 s₀, |z.im| < K * μ ^ 2 → l * r s ∈ Ioc 0 R₀ ∧ |z.im| < δ * (l * r s) ^ 2 ∧
        θ (z, μ * Real.log (κ / μ) - μ * s) = G z (l * r s) := by
  filter_upwards [self_mem_nhdsWithin, exists_radius hδ hδ₁ hρ hκ hr hr' hr0 K hs₀,
    (eventually_le_nhds (by positivity : 0 < 2 * δ₁)).filter_mono nhdsWithin_le_nhds] with
      μ (hμ : 0 < μ) hQ h2 l hl hμl
  obtain ⟨Q, hQ, hQ', hQ1, hQ2⟩ := hQ l hl hμl
  let ψ (t : ℝ) : ℝ := Real.smoothTransition (4 * t / μ - 1)
  have hψ : ContDiff ℝ ∞ ψ := Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul contDiff_id).div_const μ).sub contDiff_const)
  have hψ1 (t : ℝ) : ψ t ≤ 1 := Real.smoothTransition.le_one _
  have hψ2 (t : ℝ) (ht : μ / 2 ≤ t) : ψ t = 1 := Real.smoothTransition.one_of_one_le (by
    rw [le_sub_iff_add_le, le_div_iff₀ hμ]
    linarith)
  have hlt {t R : ℝ} (ht : t ∈ Ioo 0 (μ * Real.log (κ / μ))) (hR : R ∈ Ioc 0 R₀)
      (h : 16 * δ₁ < δ * R ^ 2) : Q t < R := by
    obtain ⟨-, h3, -⟩ := hQ1 t ht
    exact lt_of_pow_lt_pow_left₀ 2 hR.1.le (lt_of_mul_lt_mul_left (by linarith) hδ.le)
  let θ (p : ℂ × ℝ) : ℝ := p.2 + ψ p.2 * (G p.1 (Q p.2) - p.2)
  refine ⟨θ, fun z t => ?_, fun z t ht => ?_, fun z t ht hz1 hz => ?_, fun z s hs hz => ?_⟩
  · simp only [θ, hw]
  · have : ψ t = 0 := Real.smoothTransition.zero_of_nonpos (by
      rw [sub_nonpos, div_le_one hμ]
      linarith)
    simp [θ, this]
  · obtain ⟨hq0, -, hq, hq1, hq2⟩ := hQ1 t ht
    obtain ⟨A, hA, hA1, hA2⟩ := h0 z hz1 0 ⟨le_rfl, hδ₁.le⟩
    obtain ⟨B, hB, hB1, hB2⟩ := h0 z hz1 δ₁ ⟨hδ₁.le, le_rfl⟩
    have hzQ : |z.im| < δ * Q t ^ 2 :=
      hz.elim (fun h => hz1.trans_le (hq h)) fun h => h.trans_le hq1
    have hzR {R : ℝ} (hR : Q t ≤ R) : |z.im| < δ * R ^ 2 := hzQ.trans_le (by gcongr)
    have hGR (R : ℝ) (hR : R ∈ Icc (Q t) R₀) := hG z R ⟨hq0.trans_le hR.1, hR.2⟩ (hzR hR.1)
    have hGc : ContinuousOn (G z) (Icc (Q t) R₀) := fun R hR =>
      ((hGR R hR).1.continuousAt.comp (f := fun R => (z, R)) (by fun_prop)).continuousWithinAt
    have hGB : δ₁ < G z (Q t) := hB2 ▸ strictAntiOn_of_deriv_neg (convex_Icc _ _) hGc
      (fun R hR => (hGR R (interior_subset hR)).2) ⟨le_rfl, (hlt ht hB hB1).le.trans hB.2⟩
        ⟨(hlt ht hB hB1).le, hB.2⟩ (hlt ht hB hB1)
    have hqR : Q t ∈ Icc (Q t) R₀ := ⟨le_rfl, (hlt ht hA hA1).le.trans hA.2⟩
    have hψ0 : 0 ≤ ψ t := Real.smoothTransition.nonneg _
    have h3 : 0 ≤ (1 - ψ t) * (G z (Q t) - t) ∧ 0 ≤ deriv ψ t * (G z (Q t) - t) := by
      obtain h4 | h4 := le_total t (μ / 2)
      · have h5 : 0 ≤ G z (Q t) - t := by linarith
        exact ⟨mul_nonneg (sub_nonneg.2 (hψ1 t)) h5, mul_nonneg (Monotone.deriv_nonneg fun x y h =>
          Real.smoothTransition.monotone (by gcongr)) h5⟩
      · rw [hψ2 t h4, IsLocalMax.deriv_eq_zero (.of_forall fun s => (hψ1 s).trans (hψ2 t h4).ge)]
        simp
    have h4 : HasDerivAt (fun t => G z (Q t)) (deriv (G z) (Q t) * deriv Q t) t :=
      (differentiableAt_of_deriv_ne_zero (hGR _ hqR).2.ne).hasDerivAt.comp t
        (hQ.differentiable (by simp) t).hasDerivAt
    have h5 : HasDerivAt (fun t => θ (z, t)) (1 + (deriv ψ t * (G z (Q t) - t) +
        ψ t * (deriv (G z) (Q t) * deriv Q t - 1))) t :=
      (hasDerivAt_id t).add ((hψ.differentiable (by simp) t).hasDerivAt.mul
        (h4.sub (hasDerivAt_id t)))
    have h6 := mul_pos_of_neg_of_neg (hGR _ hqR).2 (hQ' t)
    have hpos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < (1 - ψ t) * x + ψ t * y := by
      obtain h7 | h7 := hψ0.eq_or_lt
      · simpa [← h7]
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 (hψ1 t)) hx.le) (mul_pos h7 hy)
    have h7 : 0 < θ (z, t) := by
      change 0 < t + ψ t * (G z (Q t) - t)
      linarith [hpos ht.1 (hδ₁.trans hGB)]
    have h8 : θ (z, t) ≤ G z (Q t) := by
      change t + ψ t * (G z (Q t) - t) ≤ _
      linarith [h3.1]
    refine ⟨?_, ?_, h7, ?_⟩
    · have h9 := (hGR _ hqR).1.comp (z, t)
        (contDiffAt_fst.prodMk (hQ.contDiffAt.comp (z, t) contDiffAt_snd))
      exact contDiffAt_snd.add ((hψ.contDiffAt.comp (z, t) contDiffAt_snd).mul
        (h9.sub contDiffAt_snd))
    · rw [h5.deriv]
      linarith [hpos one_pos h6]
    · obtain ⟨R, hR, hR'⟩ := intermediate_value_Icc' (hlt ht hA hA1).le
        (hGc.mono (Icc_subset_Icc_right hA.2)) ⟨hA2.trans_le h7.le, h8⟩
      exact ⟨R, ⟨hq0.trans_le hR.1, hR.2.trans hA.2⟩, hzR hR.1, hR', fun s hs hst =>
        (hq2 s hs.2 hst).trans hR.1⟩
  · obtain ⟨h3, h4, h5⟩ := hQ2 s hs
    have ht : μ * Real.log (κ / μ) - μ * s ∈ Ioo 0 (μ * Real.log (κ / μ)) :=
      ⟨(half_pos hμ).trans_le h3, sub_lt_self _ (mul_pos hμ hs.1)⟩
    obtain ⟨A, hA, hA1, -⟩ := h0 0 (by simpa) 0 ⟨le_rfl, hδ₁.le⟩
    refine ⟨h5 ▸ ⟨(hQ1 _ ht).1, (hlt ht hA hA1).le.trans hA.2⟩, hz.trans_le h4, ?_⟩
    change _ + ψ _ * (G z (Q _) - _) = _
    rw [hψ2 _ h3, h5]
    ring

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ} {F : PlugField o ι a b c thin T L}
  {C : Set S} {σ w δ R₀ : ℝ} {f : OpenPartialHomeomorph (ℂ × ℝ) M} {P : ℂ → S} {z : ℂ} {R t : ℝ}

/-- The time at which the line of the point `P z` has the distance `R` from the axis of the flat
ball `f`. -/
private def flatTime (F : PlugField o ι a b c thin T L) (f : OpenPartialHomeomorph (ℂ × ℝ) M)
    (σ w : ℝ) (z : ℂ) (R : ℝ) : ℝ :=
  (F.page.symm (f (flatPoint σ F.scale w R z))).2

private theorem flatTime_add (hw : w ≠ 0) (z : ℂ) (R : ℝ) :
    flatTime F f σ w (z + w) R = flatTime F f σ w z R := by
  have h : flatPoint σ F.scale w R (z + w) = flatPoint σ F.scale w R z := by
    have h1 : (2 * π * ((z + w).re : ℝ) / w * I : ℂ) = 2 * π * z.re / w * I + 2 * π * I := by
      have : (w : ℂ) ≠ 0 := by exact_mod_cast hw
      rw [add_re, ofReal_re]
      push_cast
      field_simp
    rw [flatPoint, flatPoint, h1, exp_add, exp_two_pi_mul_I]
    simp
  rw [flatTime, h, flatTime]

private theorem flatTime_eq (ht : (P z, t) ∈ F.page.source)
    (h : F.page (P z, t) = f (flatPoint σ F.scale w R z)) : flatTime F f σ w z R = t := by
  rw [flatTime, ← h, F.page.left_inv ht]

private theorem page_flatTime (h : F.HasCollar σ w δ R₀ f C P) (hR : R ∈ Ioc 0 R₀)
    (hz : |z.im| < δ * R ^ 2) : (P z, flatTime F f σ w z R) ∈ F.page.source ∧
      F.page (P z, flatTime F f σ w z R) = f (flatPoint σ F.scale w R z) := by
  obtain ⟨-, t, ht, e⟩ := h.exists_page_eq z R hR.1 hR.2 hz
  rw [flatTime_eq ht e]
  exact ⟨ht, e⟩

private theorem contDiffAt_flatTime (h : F.HasCollar σ w δ R₀ f C P)
    (hf : F.IsFlatZero σ F.scale f) (hR : R ∈ Ioc 0 R₀) (hz : |z.im| < δ * R ^ 2) :
    ContDiffAt ℝ ∞ (fun q : ℂ × ℝ => flatTime F f σ w q.1 q.2) (z, R) := by
  obtain ⟨hs, t, ht, e⟩ := h.exists_page_eq z R hR.1 hR.2 hz
  have h1 : ContDiffAt ℝ ∞ (fun q : ℂ × ℝ => flatPoint σ F.scale w q.2 q.1) (z, R) := by
    have := F.scale_pos
    have := hR.1
    have h4 : ContDiff ℝ ∞ fun q : ℂ × ℝ => q.1.re := reCLM.contDiff.comp contDiff_fst
    have h5 : ContDiff ℝ ∞ fun q : ℂ × ℝ => q.1.im := imCLM.contDiff.comp contDiff_fst
    have h6 : ContDiff ℝ ∞ fun q : ℂ × ℝ => (q.2 : ℂ) := ofRealCLM.contDiff.comp contDiff_snd
    have h7 : ContDiff ℝ ∞ fun q : ℂ × ℝ => (q.1.re : ℂ) := ofRealCLM.contDiff.comp h4
    exact (h6.mul (((contDiff_const.mul h7).div_const _).mul
      contDiff_const).cexp).contDiffAt.prodMk ((contDiff_const.mul h5).contDiffAt.div
        (contDiff_const.mul (contDiff_snd.pow 2)).contDiffAt (by positivity))
  have h2 := hf.isSmoothChart.contMDiffOn.contMDiffAt (f.open_source.mem_nhds hs)
  have h3 := F.isSmoothChart_page.contMDiffOn_symm.contMDiffAt
    (F.page.open_target.mem_nhds (e ▸ F.page.map_source ht))
  exact (contMDiffAt_snd.comp _ (h3.comp (z, R) (h2.comp (z, R) h1.contMDiffAt))).contDiffAt

/-- The time is strictly monotone in the distance from the axis. -/
private theorem exists_hasDerivAt_flatTime (h : F.HasCollar σ w δ R₀ f C P)
    (hf : F.IsFlatZero σ F.scale f) (hσ : σ = 1 ∨ σ = -1) (hR : R ∈ Ioc 0 R₀)
    (hz : |z.im| < δ * R ^ 2) : ∃ D, 0 < σ * D ∧ HasDerivAt (flatTime F f σ w z) D R := by
  obtain ⟨hs, t, ht, e⟩ := h.exists_page_eq z R hR.1 hR.2 hz
  have hρ := F.scale_pos
  have hR0 := hR.1
  let p := flatPoint σ F.scale w R z
  have h1 : HasDerivAt (fun R => flatPoint σ F.scale w R z) (R⁻¹ • (p.1, -2 * p.2)) R := by
    have h2 : HasDerivAt (fun R : ℝ => (R : ℂ) * exp (2 * π * z.re / w * I)) _ R :=
      (hasDerivAt_id R).ofReal_comp.mul_const _
    have h3 := (((hasDerivAt_pow 2 R).const_mul (π * F.scale ^ 2)).fun_inv
      (by positivity)).const_mul (σ * w * z.im)
    refine (h2.prodMk h3).congr_deriv (Prod.ext ?_ ?_)
    · simp [p, flatPoint, hR0.ne']
    · simp [p, flatPoint]
      field_simp
  have h2 := hf.isSmoothChart.contMDiffOn.contMDiffAt (f.open_source.mem_nhds hs)
  have h3 := F.isSmoothChart_page.contMDiffOn_symm.contMDiffAt
    (F.page.open_target.mem_nhds (e ▸ F.page.map_source ht))
  have h4 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ × ℝ) (fun R => flatPoint σ F.scale w R z) R _ :=
    h1.hasFDerivAt.hasMFDerivAt
  have h5 := (h2.mdifferentiableAt (by simp)).hasMFDerivAt.comp R h4
  have h6 := (h3.mdifferentiableAt (by simp)).hasMFDerivAt.comp R h5
  have h7 := (hasMFDerivAt_snd _).comp R h6
  obtain ⟨k, hk, e'⟩ := F.vector_page (P z, t) ht
  have hσ2 : σ * σ = 1 := by
    obtain rfl | rfl := hσ <;> norm_num
  refine ⟨2 * σ * F.scale / R * k, ?_, ?_⟩
  · have h8 : σ * (2 * σ * F.scale / R * k) = 2 * F.scale / R * k := by
      linear_combination 2 * F.scale / R * k * hσ2
    rw [h8]
    positivity
  · have h8 : HasFDerivAt (𝕜 := ℝ) (E := ℝ) (F := ℝ) (flatTime F f σ w z) _ R := h7.hasFDerivAt
    refine h8.hasDerivAt.congr_deriv ?_
    have h9 : mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f p (R⁻¹ • (p.1, -2 * p.2)) =
        (2 * σ * F.scale / R) • F.vector (F.field (f p)) (f p) := by
      have h10 : ![F.scale * (R⁻¹ • (p.1, -2 * p.2)).1.re, F.scale * (R⁻¹ • (p.1, -2 * p.2)).1.im,
          F.scale * (R⁻¹ • (p.1, -2 * p.2)).2] =
            (2 * σ * F.scale / R) • (σ / 2) • ![p.1.re, p.1.im, -2 * p.2] := by
        ext i
        fin_cases i
        · simp
          linear_combination -F.scale * R⁻¹ * p.1.re * hσ2
        · simp
          linear_combination -F.scale * R⁻¹ * p.1.im * hσ2
        · simp
          linear_combination -2 * F.scale * R⁻¹ * p.2 * hσ2
      rw [hf.mfderiv_apply p hs, hf.field_apply p hs, h10]
      simp only [ExactField.vector, Finset.smul_sum, Pi.smul_apply _ (_ • _), smul_assoc]
    change (mfderiv (𝓡 3) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) F.page.symm (f p)
      (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f p ((1 : ℝ) • R⁻¹ • (p.1, -2 * p.2)))).2 = _
    have h10 : mfderiv (𝓡 3) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) F.page.symm (f p)
        (F.vector (F.field (f p)) (f p)) = k • ((0 : ℂ), (1 : ℝ)) := by
      have h11 : F.page.MDifferentiable (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) :=
        ⟨F.isSmoothChart_page.contMDiffOn.mdifferentiableOn (by simp),
          F.isSmoothChart_page.contMDiffOn_symm.mdifferentiableOn (by simp)⟩
      have h12 := DFunLike.congr_fun (h11.symm_comp_deriv ht) ((0 : ℂ), (1 : ℝ))
      change _ = ((0 : ℂ), (1 : ℝ)) at h12
      rw [← e, e', map_smul]
      exact congrArg (k • ·) h12
    rw [one_smul, h9, map_smul, h10]
    change 2 * σ * F.scale / R * (k * 1) = _
    rw [mul_one]

/-- **The times of the lines behind the pages**: they begin as in the pages, and end as
prescribed. -/
theorem PlugField.HasCollar.exists_lineTime (h : F.HasCollar σ w δ R₀ f C P)
    (hf : F.IsFlatZero σ F.scale f) (hσ : σ = 1 ∨ σ = -1) (hw : 0 < w) (hδ : 0 < δ) {t₀ δ₁ : ℝ}
    (hδ₁ : 0 < δ₁) (h0 : ∀ z : ℂ, |z.im| < δ₁ → ∀ t ∈ Icc 0 δ₁, ∃ R ∈ Ioc 0 R₀,
      16 * δ₁ < δ * R ^ 2 ∧ (P z, t₀ - σ * t) ∈ F.page.source ∧
        F.page (P z, t₀ - σ * t) = f (flatPoint σ F.scale w R z))
    {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) (hr' : ∀ s, 0 < deriv r s) (hr0 : 0 < r 0) {κ : ℝ}
    (hκ : 0 < κ) (K : ℝ) {s₀ : ℝ} (hs₀ : 0 ≤ s₀) :
    ∀ᶠ μ in 𝓝[>] (0 : ℝ), ∀ l > 0, F.scale ^ 2 * l ^ 3 = μ ^ 2 → ∃ θ : ℂ × ℝ → ℝ,
      (∀ z t, θ (z + w, t) = θ (z, t)) ∧ (∀ z, ∀ t ≤ μ / 4, θ (z, t) = t₀ - σ * t) ∧
      (∀ z : ℂ, ∀ t ∈ Ioo 0 (μ * Real.log (κ / μ)), |z.im| < δ₁ →
        (t < μ * Real.log (κ / μ) - μ * (s₀ + 1) ∨ |z.im| < δ₁ * Real.exp (-2 * t / μ)) →
        ContDiffAt ℝ ∞ θ (z, t) ∧ 0 < -σ * deriv (fun t => θ (z, t)) t ∧
          0 < -σ * (θ (z, t) - t₀) ∧ (P z, θ (z, t)) ∈ F.page.source ∧
            ∃ R ∈ Ioc 0 R₀, |z.im| < δ * R ^ 2 ∧
              F.page (P z, θ (z, t)) = f (flatPoint σ F.scale w R z) ∧
                ∀ s ∈ Icc 0 s₀, t ≤ μ * Real.log (κ / μ) - μ * s → l * r s ≤ R) ∧
      ∀ z, ∀ s ∈ Ioc 0 s₀, |z.im| < K * μ ^ 2 →
        (P z, θ (z, μ * Real.log (κ / μ) - μ * s)) ∈ F.page.source ∧
          F.page (P z, θ (z, μ * Real.log (κ / μ) - μ * s)) =
            f (flatPoint σ F.scale w (l * r s) z) := by
  have hσ2 : σ * σ = 1 := by
    obtain rfl | rfl := hσ <;> norm_num
  let G (z : ℂ) (R : ℝ) : ℝ := -σ * (flatTime F f σ w z R - t₀)
  have hG (z : ℂ) (R : ℝ) : t₀ - σ * G z R = flatTime F f σ w z R := by
    linear_combination (flatTime F f σ w z R - t₀) * hσ2
  have h1 := exists_time (G := G) (w := w) (R₀ := R₀) hδ hδ₁ F.scale_pos hκ (fun z R => by
    simp only [G, flatTime_add hw.ne']) (fun z R hR hz => ?_) (fun z hz t ht => ?_) hr hr' hr0 K hs₀
  · filter_upwards [h1] with μ h2 l hl hμl
    obtain ⟨θ, h3, h4, h5, h6⟩ := h2 l hl hμl
    refine ⟨fun p => t₀ - σ * θ p, fun z t => congrArg (t₀ - σ * ·) (h3 z t),
      fun z t ht => congrArg (t₀ - σ * ·) (h4 z t ht), fun z t ht hz hz' => ?_,
        fun z s hs hz => ?_⟩
    · obtain ⟨h7, h8, h9, R, hR, hzR, h10, h11⟩ := h5 z t ht hz hz'
      have h12 : t₀ - σ * θ (z, t) = flatTime F f σ w z R := h10 ▸ hG z R
      have h13 := page_flatTime h hR hzR
      rw [← h12] at h13
      refine ⟨contDiffAt_const.sub (contDiffAt_const.mul h7), ?_, ?_, h13.1, R, hR, hzR, h13.2, h11⟩
      · have h14 := ((differentiableAt_of_deriv_ne_zero h8.ne').hasDerivAt.const_mul σ).const_sub t₀
        rwa [h14.deriv, mul_neg, neg_mul, neg_neg, ← mul_assoc, hσ2, one_mul]
      · rwa [sub_sub_cancel_left, mul_neg, neg_mul, neg_neg, ← mul_assoc, hσ2, one_mul]
    · obtain ⟨h7, h8, h9⟩ := h6 z s hs hz
      simp only [h9, hG]
      exact page_flatTime h h7 h8
  · obtain ⟨D, hD, hD'⟩ := exists_hasDerivAt_flatTime h hf hσ hR hz
    refine ⟨contDiffAt_const.mul ((contDiffAt_flatTime h hf hR hz).sub contDiffAt_const), ?_⟩
    rw [((hD'.sub_const t₀).const_mul (-σ)).deriv]
    linarith
  · obtain ⟨R, hR, hR1, hR2, hR3⟩ := h0 z hz t ht
    refine ⟨R, hR, hR1, ?_⟩
    change -σ * (flatTime F f σ w z R - t₀) = t
    rw [flatTime_eq hR2 hR3]
    linear_combination t * hσ2

end SeibergWitten.HeegaardPlug
