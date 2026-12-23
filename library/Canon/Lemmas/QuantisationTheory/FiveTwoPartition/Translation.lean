import Canon.Lemmas.AndersenKashaev.Parameter

/-!
# Moving an integral in an imaginary direction

A family of integrals that depends holomorphically on `τ` in a neighbourhood of the segment from
`0` to `i`, under one integrable bound, and is unchanged by real translations of `τ`, takes the
same value at `0` and at `i`.  For integrands `F (x + τ v)` on `ℝⁿ` this moves the contour in any
number of variables at once.

## Main results

* `QuantisationTheory.FiveTwo.integral_eq_of_translation`
-/

noncomputable section

open MeasureTheory Complex Filter
open scoped Topology

namespace QuantisationTheory.FiveTwo

/-- A neighbourhood of the segment from `0` to `i`. -/
def segmentBand (η : ℝ) : Set ℂ :=
  {τ | |τ.re| < η ∧ -η < τ.im ∧ τ.im < 1 + η}

/-- **Moving an integral in an imaginary direction.** -/
theorem integral_eq_of_translation {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {g : ℂ → X → ℂ} {η : ℝ} (hη : 0 < η)
    (hm : ∀ τ ∈ segmentBand η, AEStronglyMeasurable (g τ) μ) {bound : X → ℝ}
    (hb : Integrable bound μ)
    (hd : ∀ x, ∀ τ ∈ segmentBand η,
      DifferentiableAt ℂ (fun τ => g τ x) τ ∧ ‖g τ x‖ ≤ bound x)
    (htr : ∀ τ ∈ segmentBand η, ∫ x, g τ x ∂μ = ∫ x, g (τ.im * I) x ∂μ) :
    ∫ x, g 0 x ∂μ = ∫ x, g I x ∂μ := by
  set G : ℂ → ℂ := fun τ => ∫ x, g τ x ∂μ with hG
  have hopen : IsOpen (segmentBand η) :=
    (isOpen_lt (continuous_abs.comp continuous_re) continuous_const).inter
      ((isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const))
  have hconv : Convex ℝ (segmentBand η) := by
    have : segmentBand η = ({τ : ℂ | -η < τ.re} ∩ {τ | τ.re < η}) ∩
        ({τ | -η < τ.im} ∩ {τ | τ.im < 1 + η}) := by
      ext τ; simp [segmentBand, abs_lt, and_assoc]
    rw [this]
    exact ((convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)).inter
      ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _))
  have hderiv : ∀ τ ∈ segmentBand η, DifferentiableAt ℂ G τ ∧ deriv G τ = 0 := fun τ hτ => by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen τ hτ
    have hdiff : DifferentiableAt ℂ G τ :=
      AndersenKashaev.differentiableAt_integral_of_dominated hr (fun z hz => hm z (hball hz)) hb
        fun x z hz => hd x z (hball hz)
    refine ⟨hdiff, ?_⟩
    have h1 : HasDerivAt (fun s : ℝ => G (τ + s)) (deriv G τ) 0 := by
      have h := hdiff.hasDerivAt
      rw [show τ = τ + ((0 : ℝ) : ℂ) by simp] at h
      simpa using (h.comp_const_add τ ((0 : ℝ) : ℂ)).comp_ofReal
    refine h1.unique ((hasDerivAt_const (0 : ℝ) (G τ)).congr_of_eventuallyEq ?_)
    have he : ∀ᶠ s : ℝ in 𝓝 0, τ + s ∈ segmentBand η :=
      (by fun_prop : Continuous fun s : ℝ => τ + (s : ℂ)).continuousAt.eventually
        (by simpa using hopen.mem_nhds hτ)
    filter_upwards [he] with s hs
    rw [hG]
    simp only
    rw [htr _ hs, htr _ hτ]
    simp
  exact hopen.is_const_of_deriv_eq_zero hconv.isPreconnected
    (fun τ hτ => (hderiv τ hτ).1.differentiableWithinAt) (fun τ hτ => (hderiv τ hτ).2)
    ⟨by simpa using hη, by simpa using hη, by simp only [zero_im]; linarith⟩
    ⟨by simpa using hη, by simp only [I_im]; linarith, by simp only [I_im]; linarith⟩

end QuantisationTheory.FiveTwo

end
