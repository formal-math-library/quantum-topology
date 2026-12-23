/-
The conjugation of the two sheets at a simple ramification point.
-/
import Canon.Analysis.Complex.TopologicalRecursion.GenusZero
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Simple ramification points

At a simple zero `a` of an analytic `dx` there is a coordinate `τ` with
`dx = dx' a · τ dτ`, that is `x = x a + dx' a · τ ² / 2`.  In it every conjugation of the two
sheets is `τ ↦ -τ`, so there is one, of order two.

## Main results

* `TopologicalRecursion.exists_analyticAt_root`: analytic roots of a non-zero function.
* `TopologicalRecursion.exists_localInverse`: analytic local inverses.
* `TopologicalRecursion.exists_squareRootCoordinate`: the coordinate `τ`.
* `TopologicalRecursion.exists_isDeckInvolution`: existence of the conjugation.
* `TopologicalRecursion.IsDeckInvolution.eventually_eq`: its uniqueness.
-/

noncomputable section

namespace TopologicalRecursion

open Filter Metric
open scoped Topology

variable {dx σ σ' τ : ℂ → ℂ} {a : ℂ}

/-- A function that is analytic and non-zero at `a` has an analytic root of every order there. -/
theorem exists_analyticAt_root {v : ℂ → ℂ} (hv : AnalyticAt ℂ v a) (hva : v a ≠ 0) {n : ℕ}
    (hn : n ≠ 0) : ∃ r : ℂ → ℂ, AnalyticAt ℂ r a ∧ r a ≠ 0 ∧ ∀ z, r z ^ n = v z := by
  refine ⟨fun z => v a ^ ((n : ℂ)⁻¹) * (v z / v a) ^ ((n : ℂ)⁻¹),
    analyticAt_const.mul ((hv.div_const).cpow analyticAt_const ?_), ?_, fun z => ?_⟩
  · rw [div_self hva]
    exact Complex.one_mem_slitPlane
  · simp [Complex.cpow_eq_zero_iff, hva]
  · rw [mul_pow, Complex.cpow_nat_inv_pow _ hn, Complex.cpow_nat_inv_pow _ hn,
      mul_div_cancel₀ _ hva]

/-- An analytic function with non-zero derivative at `a` has an analytic local inverse. -/
theorem exists_localInverse (h : AnalyticAt ℂ τ a) (h' : deriv τ a ≠ 0) :
    ∃ φ : ℂ → ℂ, AnalyticAt ℂ φ (τ a) ∧ φ (τ a) = a ∧ deriv φ (τ a) = (deriv τ a)⁻¹ ∧
      (∀ᶠ z in 𝓝 a, φ (τ z) = z) ∧ ∀ᶠ u in 𝓝 (τ a), τ (φ u) = u :=
  ⟨_, h.analyticAt_localInverse h', HasStrictFDerivAt.localInverse_apply_image _,
    (h.hasStrictDerivAt.to_localInverse h').hasDerivAt.deriv,
    h.hasStrictDerivAt.eventually_left_inverse h', h.hasStrictDerivAt.eventually_right_inverse h'⟩

/-- **The square root coordinate.**  At a simple zero of `dx` there is a coordinate `τ` in which
`dx` is a constant multiple of `τ dτ`. -/
theorem exists_squareRootCoordinate (hdx : AnalyticAt ℂ dx a) (h0 : dx a = 0)
    (h1 : deriv dx a ≠ 0) :
    ∃ τ : ℂ → ℂ, AnalyticAt ℂ τ a ∧ τ a = 0 ∧ deriv τ a = 1 ∧
      ∀ᶠ z in 𝓝 a, dx z = deriv dx a * τ z * deriv τ z := by
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 hdx.eventually_analyticAt
  have hd : DifferentiableOn ℂ dx (ball a ε) := fun z hz =>
    (hb (mem_ball.1 hz)).differentiableAt.differentiableWithinAt
  obtain ⟨G, hG⟩ := hd.isExactOn_ball
  have hG' : ∀ᶠ z in 𝓝 a, HasDerivAt (fun w => G w - G a) (dx z) z := by
    filter_upwards [ball_mem_nhds a hε] with z hz using (hG z hz).sub_const (G a)
  have hGan : AnalyticAt ℂ (fun w => G w - G a) a :=
    Complex.analyticAt_iff_eventually_differentiableAt.2 (hG'.mono fun _ h => h.differentiableAt)
  set d := dslope (dslope (fun w => G w - G a) a) a with hdef
  obtain ⟨p, hp⟩ := hGan
  have hdan : AnalyticAt ℂ d a :=
    ⟨_, hp.has_fpower_series_dslope_fslope.has_fpower_series_dslope_fslope⟩
  have hG2 : ∀ z, G z - G a = (z - a) ^ 2 * d z := fun z => by
    have e1 := sub_smul_dslope (fun w => G w - G a) a z
    have e2 := sub_smul_dslope (dslope (fun w => G w - G a) a) a z
    rw [dslope_same (fun w => G w - G a) a, hG'.self_of_nhds.deriv, h0,
      sub_zero] at e2
    simp only [sub_self, sub_zero, smul_eq_mul] at e1 e2
    rw [← e1, ← e2, hdef]
    ring
  have hdxd : ∀ᶠ z in 𝓝 a, dx z = (z - a) * (2 * d z + (z - a) * deriv d z) := by
    filter_upwards [hG', hdan.eventually_analyticAt] with z hz hdz
    have h2 : HasDerivAt (fun w => G w - G a)
        ((2 : ℕ) * (z - a) ^ 1 * 1 * d z + (z - a) ^ 2 * deriv d z) z :=
      (((hasDerivAt_id z).sub_const a).fun_pow 2 |>.fun_mul
        hdz.differentiableAt.hasDerivAt).congr_of_eventuallyEq
          (Eventually.of_forall fun w => hG2 w)
    rw [hz.unique h2]
    ring
  have hda : deriv dx a = 2 * d a := by
    have h2 : HasDerivAt (fun z => (z - a) * (2 * d z + (z - a) * deriv d z))
        (1 * (2 * d a + (a - a) * deriv d a) +
          (a - a) * deriv (fun z => 2 * d z + (z - a) * deriv d z) a) a :=
      ((hasDerivAt_id a).sub_const a).fun_mul (((analyticAt_const.mul hdan).add
        ((analyticAt_id.sub analyticAt_const).mul hdan.deriv)).differentiableAt.hasDerivAt)
    rw [(h2.congr_of_eventuallyEq hdxd).deriv]
    ring
  have hd0 : d a ≠ 0 := fun h => h1 (by rw [hda, h, mul_zero])
  obtain ⟨r, hr, hr0, hr2⟩ := exists_analyticAt_root hdan hd0 two_ne_zero
  have hτ : AnalyticAt ℂ (fun z => (z - a) * (r z / r a)) a :=
    (analyticAt_id.sub analyticAt_const).mul hr.div_const
  refine ⟨_, hτ, by simp, ?_, ?_⟩
  · have h2 : HasDerivAt (fun z => (z - a) * (r z / r a))
        (1 * (r a / r a) + (a - a) * (deriv r a / r a)) a :=
      ((hasDerivAt_id a).sub_const a).fun_mul (hr.differentiableAt.hasDerivAt.div_const _)
    rw [h2.deriv, div_self hr0, sub_self, zero_mul, add_zero, mul_one]
  filter_upwards [hG', hτ.eventually_analyticAt] with z hz hτz
  have h2 : HasDerivAt (fun w => G w - G a)
      (d a * ((2 : ℕ) * ((z - a) * (r z / r a)) ^ 1 *
        deriv (fun w => (w - a) * (r w / r a)) z)) z := by
    refine ((hτz.differentiableAt.hasDerivAt.fun_pow 2).const_mul (d a)).congr_of_eventuallyEq
      (Eventually.of_forall fun w => ?_)
    show G w - G a = d a * ((w - a) * (r w / r a)) ^ 2
    rw [hG2, mul_pow, div_pow, hr2, hr2]
    field_simp
  rw [hz.unique h2, hda]
  ring

/-- In a square root coordinate a conjugation of the sheets is the change of sign. -/
theorem IsDeckInvolution.eventually_coordinate (hσ : IsDeckInvolution dx a σ)
    (hτ : AnalyticAt ℂ τ a) (hτ0 : τ a = 0) (hτ1 : deriv τ a = 1) {c : ℂ} (hc : c ≠ 0)
    (hdx : ∀ᶠ z in 𝓝 a, dx z = c * τ z * deriv τ z) : ∀ᶠ z in 𝓝 a, τ (σ z) = -τ z := by
  obtain ⟨hσa, hσan, hσd, hσe, -⟩ := hσ
  have hlim : Tendsto σ (𝓝 a) (𝓝 a) := by
    have := hσan.continuousAt.tendsto
    rwa [hσa] at this
  have key : ∀ᶠ z in 𝓝 a, HasDerivAt (fun w => τ (σ w) ^ 2 - τ w ^ 2) 0 z := by
    filter_upwards [hσe, hdx, hlim.eventually hdx, hσan.eventually_analyticAt,
      hτ.eventually_analyticAt, hlim.eventually hτ.eventually_analyticAt] with z he hz hσz hs ht hts
    have h1 := ((hts.differentiableAt.hasDerivAt.comp z hs.differentiableAt.hasDerivAt).fun_pow
      2).fun_sub (ht.differentiableAt.hasDerivAt.fun_pow 2)
    refine h1.congr_deriv ((mul_eq_zero.1 ?_).resolve_left hc)
    rw [hσz, hz] at he
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Function.comp_apply]
    linear_combination 2 * he
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 key
  have hconst : ∀ z ∈ ball a ε, τ (σ z) ^ 2 - τ z ^ 2 = 0 := fun z hz => by
    have := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball a ε).isPreconnected
      (fun w hw => (hb (mem_ball.1 hw)).differentiableAt.differentiableWithinAt)
      (fun w hw => (hb (mem_ball.1 hw)).deriv) hz (mem_ball_self hε)
    simpa [hσa, hτ0] using this
  have hne : ∀ᶠ z in 𝓝[≠] a, τ (σ z) - τ z ≠ 0 := by
    have h1 : HasDerivAt (fun w => τ (σ w) - τ w) (1 * -1 - 1) a := by
      have h2 := hτ.differentiableAt.hasDerivAt
      rw [hτ1] at h2
      refine (HasDerivAt.comp a ?_ ?_).fun_sub h2
      · rwa [hσa]
      · simpa [hσd] using hσan.differentiableAt.hasDerivAt
    exact h1.eventually_ne (by norm_num)
  filter_upwards [ball_mem_nhds a hε, eventually_nhdsWithin_iff.1 hne] with z hz hz'
  rcases eq_or_ne z a with rfl | hza
  · simp [hσa, hτ0]
  · exact (sq_eq_sq_iff_eq_or_eq_neg.1 (sub_eq_zero.1 (hconst z hz))).resolve_left
      fun h => hz' hza (sub_eq_zero.2 h)

/-- **Existence of the conjugation** at a simple zero of `dx`. -/
theorem exists_isDeckInvolution (hdx : AnalyticAt ℂ dx a) (h0 : dx a = 0)
    (h1 : deriv dx a ≠ 0) : ∃ σ, IsDeckInvolution dx a σ := by
  obtain ⟨τ, hτ, hτ0, hτ1, he⟩ := exists_squareRootCoordinate hdx h0 h1
  obtain ⟨φ, hφ, hφ0, hφ1, hl, hr⟩ := exists_localInverse hτ (by simp [hτ1])
  rw [hτ0] at hφ hφ0 hφ1 hr
  have hφ' : AnalyticAt ℂ φ (-τ a) := by rwa [hτ0, neg_zero]
  have hσ : AnalyticAt ℂ (fun z => φ (-τ z)) a := hφ'.comp (f := fun z => -τ z) hτ.neg
  have hσa : φ (-τ a) = a := by rw [hτ0, neg_zero, hφ0]
  refine ⟨fun z => φ (-τ z), hσa, hσ, ?_, ?_, hdx, h0, h1⟩
  · have h2 : HasDerivAt (fun z => φ (-τ z)) ((deriv τ a)⁻¹ * -deriv τ a) a :=
      HasDerivAt.comp a (h₂ := φ)
        (by rw [← hφ1, ← neg_zero, ← hτ0]; exact hφ'.differentiableAt.hasDerivAt)
        hτ.differentiableAt.hasDerivAt.fun_neg
    rw [h2.deriv, hτ1]
    norm_num
  have hlim : Tendsto (fun z => φ (-τ z)) (𝓝 a) (𝓝 a) := by
    have := hσ.continuousAt.tendsto
    rwa [hσa] at this
  have hneg : Tendsto (fun z => -τ z) (𝓝 a) (𝓝 0) := by
    have := hτ.continuousAt.neg.tendsto
    simpa [hτ0, Pi.neg_def] using this
  filter_upwards [he, hlim.eventually he, hσ.eventually_analyticAt,
    hlim.eventually hτ.eventually_analyticAt, hτ.eventually_analyticAt,
    (hneg.eventually hr).eventually_nhds] with z hz hsz hs hts ht hrz
  have h2 : deriv τ (φ (-τ z)) * deriv (fun w => φ (-τ w)) z = -deriv τ z :=
    ((hts.differentiableAt.hasDerivAt.comp z hs.differentiableAt.hasDerivAt).congr_of_eventuallyEq
      (EventuallyEq.symm hrz)).unique ht.differentiableAt.hasDerivAt.fun_neg
  rw [hsz, hz, hrz.self_of_nhds, mul_assoc, h2]
  ring

/-- The conjugation has order two. -/
theorem IsDeckInvolution.eventually_apply_apply (hσ : IsDeckInvolution dx a σ) :
    ∀ᶠ z in 𝓝 a, σ (σ z) = z := by
  obtain ⟨hdx, h0, h1⟩ := hσ.2.2.2.2
  obtain ⟨τ, hτ, hτ0, hτ1, he⟩ := exists_squareRootCoordinate hdx h0 h1
  obtain ⟨φ, -, -, -, hl, -⟩ := exists_localInverse hτ (by simp [hτ1])
  have hlim : Tendsto σ (𝓝 a) (𝓝 a) := by
    have := hσ.2.1.continuousAt.tendsto
    rwa [hσ.1] at this
  have hc := hσ.eventually_coordinate hτ hτ0 hτ1 h1 he
  filter_upwards [hl, (hlim.comp hlim).eventually hl, hc, hlim.eventually hc] with z e1 e2 e3 e4
  simp only [Function.comp_apply] at e2
  rw [← e2, e4, e3, neg_neg, e1]

/-- The conjugation is unique as a germ. -/
theorem IsDeckInvolution.eventually_eq (hσ : IsDeckInvolution dx a σ)
    (hσ' : IsDeckInvolution dx a σ') : ∀ᶠ z in 𝓝 a, σ' z = σ z := by
  obtain ⟨hdx, h0, h1⟩ := hσ.2.2.2.2
  obtain ⟨τ, hτ, hτ0, hτ1, he⟩ := exists_squareRootCoordinate hdx h0 h1
  obtain ⟨φ, -, -, -, hl, -⟩ := exists_localInverse hτ (by simp [hτ1])
  have hlim : ∀ {ρ : ℂ → ℂ}, IsDeckInvolution dx a ρ → Tendsto ρ (𝓝 a) (𝓝 a) := fun hρ => by
    have := hρ.2.1.continuousAt.tendsto
    rwa [hρ.1] at this
  filter_upwards [(hlim hσ).eventually hl, (hlim hσ').eventually hl,
    hσ.eventually_coordinate hτ hτ0 hτ1 h1 he, hσ'.eventually_coordinate hτ hτ0 hτ1 h1 he]
    with z e1 e2 e3 e4
  rw [← e1, ← e2, e3, e4]

/-- Near the ramification point the conjugate points are different. -/
theorem IsDeckInvolution.eventually_ne (hσ : IsDeckInvolution dx a σ) :
    ∀ᶠ z in 𝓝[≠] a, σ z ≠ z ∧ σ z ≠ a := by
  obtain ⟨hσa, hσan, hσd, -⟩ := hσ
  have h : HasDerivAt σ (-1) a := hσd ▸ hσan.differentiableAt.hasDerivAt
  have h2 : HasDerivAt (fun z => σ z - z) (-1 - 1) a := h.fun_sub (hasDerivAt_id a)
  filter_upwards [h.eventually_ne (c := a) (by norm_num), h2.eventually_ne (c := 0) (by norm_num)]
    with z e1 e2 using ⟨sub_ne_zero.1 e2, e1⟩

end TopologicalRecursion
