/-
The invariants of a rescaled spectral curve.
-/
import Canon.Lemmas.TopologicalRecursion.Existence
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Rescaling a spectral curve

In the coordinate `s / k` the differentials `dx`, `dy` become `k dx (k s)`, `k dy (k s)`.  If
moreover `dy` is replaced by `α dy + β dx`, the invariants at `(g, n)` are multiplied by
`k ^ n α ^ (2 - 2g - n)`: a multiple of `dx` in `dy` has no difference at conjugate points.

## Main results

* `TopologicalRecursion.HasResidue.comp_const_mul`: residues in a rescaled coordinate.
* `TopologicalRecursion.IsGenusZeroInvariants.rescale`: the invariants of the rescaled curve.
-/

noncomputable section

namespace TopologicalRecursion

open Filter Metric Real
open scoped Topology

/-- The integral along a circle in a coordinate multiplied by `k ≠ 0`. -/
theorem circleIntegral_comp_const_mul (f : ℂ → ℂ) {k : ℂ} (hk : k ≠ 0) (a : ℂ) (r : ℝ) :
    circleIntegral (fun z => k * f (k * z)) (a / k) r = circleIntegral f a (‖k‖ * r) := by
  set ψ := Complex.arg k
  set G : ℝ → ℂ := fun θ => deriv (circleMap a (‖k‖ * r)) θ • f (circleMap a (‖k‖ * r) θ) with hG
  have hper : Function.Periodic G (2 * π) := fun θ => by
    simp only [hG, deriv_circleMap]
    rw [periodic_circleMap 0 (‖k‖ * r) θ, periodic_circleMap a (‖k‖ * r) θ]
  have hpol : k = (‖k‖ : ℂ) * Complex.exp (ψ * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I k).symm
  have hmap : ∀ (c : ℂ) (θ : ℝ), k * circleMap c r θ = circleMap (k * c) (‖k‖ * r) (θ + ψ) := by
    intro c θ
    simp only [circleMap]
    push_cast
    rw [add_mul (θ : ℂ), Complex.exp_add]
    linear_combination (↑r * Complex.exp (↑θ * Complex.I)) * hpol
  have hint : (fun θ : ℝ => deriv (circleMap (a / k) r) θ •
      (k * f (k * circleMap (a / k) r θ))) = fun θ => G (θ + ψ) := funext fun θ => by
    simp only [hG, deriv_circleMap, smul_eq_mul]
    rw [hmap, mul_div_cancel₀ a hk,
      show circleMap 0 (‖k‖ * r) (θ + ψ) = k * circleMap 0 r θ by rw [hmap, mul_zero]]
    ring
  show (∫ θ in (0 : ℝ)..2 * π, deriv (circleMap (a / k) r) θ •
      (k * f (k * circleMap (a / k) r θ))) = ∫ θ in (0 : ℝ)..2 * π, G θ
  rw [hint, intervalIntegral.integral_comp_add_right, zero_add, add_comm (2 * π) ψ,
    hper.intervalIntegral_add_eq ψ 0, zero_add]

/-- **Residues in a rescaled coordinate.** -/
theorem HasResidue.comp_const_mul {f : ℂ → ℂ} {a v k : ℂ} (h : HasResidue f a v) (hk : k ≠ 0) :
    HasResidue (fun z => k * f (k * z)) (a / k) v := by
  have hlim : Tendsto (fun r : ℝ => ‖k‖ * r) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds
      ((continuous_const.mul continuous_id).tendsto' (0 : ℝ) 0 (mul_zero _)),
      eventually_nhdsWithin_of_forall fun r hr => mul_pos (norm_pos_iff.2 hk) hr⟩
  exact (Tendsto.comp h hlim).congr fun r => by
    simp [circleIntegral_comp_const_mul f hk]

/-- A constant factor passes to a residue. -/
theorem HasResidue.const_mul {f : ℂ → ℂ} {a v : ℂ} (c : ℂ) (h : HasResidue f a v) :
    HasResidue (fun z => c * f z) a (c * v) := by
  refine (Tendsto.const_mul c h).congr fun r => ?_
  rw [circleIntegral.integral_const_mul]
  ring

/-- The difference of values in a rescaled coordinate. -/
theorem valueDiff_comp_const_mul (f : ℂ → ℂ) (k z w : ℂ) :
    valueDiff (fun s => k * f (k * s)) z w = valueDiff f (k * z) (k * w) := by
  rw [valueDiff, valueDiff, intervalIntegral.integral_const_mul, mul_left_comm, ← mul_sub,
    mul_assoc]
  congr 2
  refine intervalIntegral.integral_congr fun t _ => ?_
  ring_nf

/-- The difference of values is linear near a point of analyticity. -/
theorem eventually_valueDiff_linear {f g : ℂ → ℂ} {a : ℂ} (hf : AnalyticAt ℂ f a)
    (hg : AnalyticAt ℂ g a) (α β : ℂ) :
    ∀ᶠ x : ℂ × ℂ in 𝓝 (a, a), valueDiff (fun s => α * f s + β * g s) x.1 x.2 =
      α * valueDiff f x.1 x.2 + β * valueDiff g x.1 x.2 := by
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1
    (hf.eventually_analyticAt.and hg.eventually_analyticAt)
  filter_upwards [(isOpen_ball.prod isOpen_ball).mem_nhds
    (⟨mem_ball_self hε, mem_ball_self hε⟩ : (a, a) ∈ ball a ε ×ˢ ball a ε)] with x hx
  have hseg : ∀ t ∈ Set.uIcc (0 : ℝ) 1, x.2 + (t : ℂ) * (x.1 - x.2) ∈ ball a ε := fun t ht => by
    rw [Set.uIcc_of_le zero_le_one] at ht
    simpa [Complex.real_smul] using (convex_ball a ε).add_smul_sub_mem hx.2 hx.1 ht
  have hi : ∀ h : ℂ → ℂ, (∀ z ∈ ball a ε, AnalyticAt ℂ h z) → IntervalIntegrable
      (fun t : ℝ => h (x.2 + (t : ℂ) * (x.1 - x.2))) MeasureTheory.volume 0 1 := fun h hh =>
    ((show ContinuousOn h (ball a ε) from fun z hz =>
      (hh z hz).continuousAt.continuousWithinAt).comp
      (Continuous.continuousOn (by fun_prop)) hseg).intervalIntegrable
  simp only [valueDiff]
  rw [intervalIntegral.integral_add ((hi f fun z hz => (hb (mem_ball.1 hz)).1).const_mul α)
    ((hi g fun z hz => (hb (mem_ball.1 hz)).2).const_mul β),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

/-- The difference of `x` at conjugate points vanishes. -/
theorem IsDeckInvolution.eventually_valueDiff_eq_zero {dx σ : ℂ → ℂ} {a : ℂ}
    (hσ : IsDeckInvolution dx a σ) : ∀ᶠ z in 𝓝 a, valueDiff dx z (σ z) = 0 := by
  obtain ⟨hσa, hσan, -, heq, hdx, -, -⟩ := hσ
  obtain ⟨G, hG, hG', hGe⟩ := exists_valueDiff_eq_sub hdx
  have hlim : Tendsto σ (𝓝 a) (𝓝 a) := by simpa [hσa] using hσan.continuousAt.tendsto
  have hpair : Tendsto (fun z => (z, σ z)) (𝓝 a) (𝓝 (a, a)) := tendsto_id.prodMk_nhds hlim
  have hd : ∀ᶠ z in 𝓝 a, HasDerivAt (fun u => G u - G (σ u)) 0 z := by
    filter_upwards [hG.eventually_analyticAt, hlim.eventually hG.eventually_analyticAt,
      hσan.eventually_analyticAt, hG', hlim.eventually hG', heq] with z h1 h2 h3 h4 h5 h6
    have h := h1.differentiableAt.hasDerivAt.fun_sub
      (h2.differentiableAt.hasDerivAt.comp z h3.differentiableAt.hasDerivAt)
    rwa [h4, h5, h6, sub_self] at h
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 hd
  filter_upwards [hpair.eventually hGe, ball_mem_nhds a hε] with z hz hzb
  rw [hz]
  have := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball a ε).isPreconnected
    (fun u hu => (hb (mem_ball.1 hu)).differentiableAt.differentiableWithinAt)
    (fun u hu => (hb (mem_ball.1 hu)).deriv) hzb (mem_ball_self hε)
  simpa [hσa] using this

/-- The bracket of rescaled differentials. -/
theorem bracket_rescale (ω : ℕ → (m : ℕ) → (Fin m → ℂ) → ℂ) {k α : ℂ} (hα : α ≠ 0)
    (g : ℕ) {n : ℕ} (p : Fin n → ℂ) (z w : ℂ) :
    bracket (fun g m q => k ^ m * α ^ (2 - 2 * (g : ℤ) - m) * ω g m fun i => k * q i) g p z w =
      k ^ (n + 2) * α ^ (2 - 2 * (g : ℤ) - n) * bracket ω g (fun i => k * p i) (k * z) (k * w) := by
  classical
  have hc : ∀ {m : ℕ} (x : ℂ) (q : Fin m → ℂ),
      (fun i => k * (Fin.cons x q : Fin (m + 1) → ℂ) i) = Fin.cons (k * x) fun i => k * q i :=
    fun x q => funext fun i => Fin.cases rfl (fun _ => rfl) i
  unfold bracket
  rw [mul_add, Finset.mul_sum]
  congr 1
  · split_ifs with hg
    · rw [mul_zero]
    · dsimp only
      rw [hc, hc]
      congr 2
      congr 1
      push_cast [Nat.cast_sub (show 1 ≤ g by omega)]
      ring
  · refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    split_ifs
    · rw [mul_zero]
    · dsimp only
      rw [hc, hc]
      have hm' : m ≤ g := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
      have hsum : J.card + Jᶜ.card = n := by simp
      rw [show (2 : ℤ) - 2 * (g : ℤ) - (n : ℤ) = (2 - 2 * (m : ℤ) - ((J.card + 1 : ℕ) : ℤ)) +
          (2 - 2 * ((g - m : ℕ) : ℤ) - ((Jᶜ.card + 1 : ℕ) : ℤ)) by
        have : (J.card : ℤ) + (Jᶜ.card : ℤ) = n := by exact_mod_cast hsum
        push_cast [Nat.cast_sub hm']
        linear_combination this, zpow_add₀ hα,
        show n + 2 = (J.card + 1) + (Jᶜ.card + 1) by omega, pow_add]
      simp only [subTuple, Function.comp_def]
      ring

/-- **The invariants of a rescaled curve.** -/
theorem IsGenusZeroInvariants.rescale {dx dy : ℂ → ℂ} {R : Finset ℂ} {σ : ℂ → ℂ → ℂ}
    {ω : ℕ → (n : ℕ) → (Fin n → ℂ) → ℂ} (h : IsGenusZeroInvariants dx dy R σ ω)
    {k α : ℂ} (hk : k ≠ 0) (hα : α ≠ 0) (β : ℂ) :
    IsGenusZeroInvariants (fun s => k * dx (k * s))
      (fun s => α * (k * dy (k * s)) + β * (k * dx (k * s)))
      (R.map (Equiv.divRight₀ k hk).toEmbedding)
      (fun a z => σ (k * a) (k * z) / k)
      (fun g m q => k ^ m * α ^ (2 - 2 * (g : ℤ) - m) * ω g m fun i => k * q i) := by
  have hmem : ∀ a, a ∈ R.map (Equiv.divRight₀ k hk).toEmbedding ↔
      k * a ∈ R := fun a => by
    rw [Finset.mem_map]
    constructor
    · rintro ⟨b, hb, rfl⟩
      rwa [Equiv.toEmbedding_apply, Equiv.divRight₀_apply, mul_div_cancel₀ b hk]
    · exact fun ha => ⟨k * a, ha, mul_div_cancel_left₀ a hk⟩
  have han : ∀ (f : ℂ → ℂ) (a : ℂ),
      AnalyticAt ℂ (fun s => k * f (k * s)) a ↔ AnalyticAt ℂ f (k * a) := fun f a => by
    refine ⟨fun hf => ?_, fun hf =>
      analyticAt_const.fun_mul (hf.fun_comp (analyticAt_const.fun_mul analyticAt_id))⟩
    have hf' : AnalyticAt ℂ (fun s => k * f (k * s)) (k⁻¹ * (k * a)) := by
      rwa [← mul_assoc, inv_mul_cancel₀ hk, one_mul]
    refine (analyticAt_const (v := k⁻¹).fun_mul
      (hf'.fun_comp (f := fun u : ℂ => k⁻¹ * u)
        (analyticAt_const.fun_mul analyticAt_id))).congr (Eventually.of_forall fun u => ?_)
    show k⁻¹ * (k * f (k * (k⁻¹ * u))) = f u
    rw [← mul_assoc k, mul_inv_cancel₀ hk, one_mul, ← mul_assoc, inv_mul_cancel₀ hk, one_mul]
  obtain ⟨⟨hR, hy, hi⟩, hσ, h02, hrec⟩ := h
  have hdy : ∀ a ∈ R, AnalyticAt ℂ dy a := fun a ha => (hy a ha).1
  refine ⟨⟨fun a => ?_, fun a ha => ?_, fun h => hi ?_⟩, fun a ha => ?_, fun p hp => ?_,
    fun g n hgn p hp => ?_⟩
  · rw [hmem, hR, han, mul_eq_zero, or_iff_right hk]
  · have ha' := (hmem a).1 ha
    obtain ⟨hdx, hx0⟩ := (hR _).1 ha'
    exact ⟨(analyticAt_const.fun_mul ((han dy a).2 (hy _ ha').1)).fun_add
      (analyticAt_const.fun_mul ((han dx a).2 hdx)), by simp [hx0, hα, hk, (hy _ ha').2]⟩
  · have h := (h.comp (tendsto_mul_left_cobounded (inv_ne_zero hk))).const_mul k
    rw [mul_zero] at h
    exact h.congr fun s => by simp [hk, field]
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hσ _ ((hmem a).1 ha)
    have hlim : Tendsto (fun z => k * z) (𝓝 a) (𝓝 (k * a)) :=
      (continuous_const.mul continuous_id).tendsto a
    have hd : ∀ z, deriv (fun u => σ (k * a) (k * u) / k) z = deriv (σ (k * a)) (k * z) :=
      fun z => by
        rw [deriv_div_const, deriv_comp_mul_left k (σ (k * a)), smul_eq_mul,
          mul_div_cancel_left₀ _ hk]
    refine ⟨by simp [h1, hk],
      AnalyticAt.div_const (h2.fun_comp (analyticAt_const.fun_mul analyticAt_id)),
      by rw [hd, h3], ?_, (han dx a).2 h5, by simp [h6], ?_⟩
    · filter_upwards [hlim.eventually h4] with z hz
      rw [hd, mul_div_cancel₀ _ hk, mul_assoc, hz]
    · rw [deriv_const_mul_field, deriv_comp_mul_left k dx, smul_eq_mul]
      exact mul_ne_zero hk (mul_ne_zero hk h7)
  · dsimp only
    rw [h02 _ (by simpa [hk] using hp)]
    norm_num
    field_simp
  · have hp' : ∀ i, k * p i ∉ R := fun i => fun hi => hp i ((hmem _).2 hi)
    obtain ⟨v, hv, hval⟩ := hrec g n hgn (fun i => k * p i) hp'
    refine ⟨fun a => k ^ (n + 1) * α ^ (2 - 2 * (g : ℤ) - (n + 1 : ℕ)) * v (k * a),
      fun a ha => ?_, ?_⟩
    · have ha' := (hmem a).1 ha
      have hσ' := hσ _ ha'
      have hres := ((hv _ ha').comp_const_mul hk).const_mul
        (k ^ (n + 1) * α ^ (2 - 2 * (g : ℤ) - (n + 1 : ℕ)))
      rw [mul_div_cancel_left₀ a hk] at hres
      refine hres.congr ?_
      have hlim : Tendsto (fun z => k * z) (𝓝 a) (𝓝 (k * a)) :=
        (continuous_const.mul continuous_id).tendsto a
      have hpair : Tendsto (fun z => (k * z, σ (k * a) (k * z))) (𝓝 a) (𝓝 (k * a, k * a)) := by
        refine hlim.prodMk_nhds ?_
        have := hσ'.2.1.continuousAt.tendsto
        rw [hσ'.1] at this
        exact this.comp hlim
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        ((hlim.eventually hσ'.eventually_valueDiff_eq_zero).and
          (hpair.eventually (eventually_valueDiff_linear (hdy _ ha') hσ'.2.2.2.2.1 α β)))]
        with z ⟨hz0, hz1⟩
      have hV : valueDiff (fun s => α * (k * dy (k * s)) + β * (k * dx (k * s))) z
          (σ (k * a) (k * z) / k) = α * valueDiff dy (k * z) (σ (k * a) (k * z)) := by
        rw [show (fun s => α * (k * dy (k * s)) + β * (k * dx (k * s))) =
            fun s => k * (fun u => α * dy u + β * dx u) (k * s) from funext fun s => by ring,
          valueDiff_comp_const_mul (fun u => α * dy u + β * dx u), mul_div_cancel₀ _ hk, hz1, hz0,
          mul_zero, add_zero]
      have hdσ : deriv (fun u => σ (k * a) (k * u) / k) z = deriv (σ (k * a)) (k * z) := by
        rw [deriv_div_const, deriv_comp_mul_left k (σ (k * a)), smul_eq_mul,
          mul_div_cancel_left₀ _ hk]
      have ht : (fun i => k * Fin.tail p i) = Fin.tail fun i => k * p i := rfl
      rw [bracket_rescale ω hα, mul_div_cancel₀ _ hk, hdσ, ht, kernel, kernel, hV,
        show p 0 - σ (k * a) (k * z) / k = (k * p 0 - σ (k * a) (k * z)) / k by field_simp,
        show p 0 - z = (k * p 0 - k * z) / k by field_simp,
        show (2 : ℤ) - 2 * (g : ℤ) - (n : ℤ) = 2 - 2 * (g : ℤ) - ((n + 1 : ℕ) : ℤ) + 1 by
          push_cast; ring,
        zpow_add₀ hα, zpow_one, one_div_div, one_div_div]
      field_simp
      ring
    · dsimp only
      rw [hval, Finset.mul_sum, Finset.sum_map]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Equiv.toEmbedding_apply, Equiv.divRight₀_apply, mul_div_cancel₀ b hk]

end TopologicalRecursion
