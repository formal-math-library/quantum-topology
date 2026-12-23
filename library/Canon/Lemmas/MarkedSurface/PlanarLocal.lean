/-
Charts for immersed loops and arcs: the inverse function theorem gives the charts of the image of an
immersed curve in the plane, at its simple points and at its transverse crossings.
-/
import Canon.Lemmas.MarkedSurface.SphereCharts
import Canon.MarkedSurface.CurveDiagram
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Charts of immersed curves

* `MarkedSurface.planarAt_of_parametrisation`: a homeomorphism from a neighbourhood of `0` in
  the plane onto a neighbourhood of `p` which matches a set `A` with `K` shows that `K` looks
  like `A` near `p`;
* `MarkedSurface.exists_parametrisation_of_transverse`: by the inverse function theorem, two
  `C¹` curves `α`, `β` through `p` with independent velocities give such a homeomorphism,
  `z ↦ α (re z) + β (im z) - p`;
* `MarkedSurface.planarAt_cross_of_transverse`, `MarkedSurface.planarAt_line_of_hasStrictDerivAt`:
  so two transverse strands make a crossing, and one strand is locally a line.
-/

open Topology Complex

namespace MarkedSurface

/-! ### Immersed loops and arcs -/

section immersion

open Filter Set

/-- A parametrisation gives a chart: let `e₀` be a homeomorphism from an open neighbourhood of
`0` in the plane onto an open subset of `S` with `e₀ 0 = p`.  If `e₀` sends the points of `A`
near `0` into `K`, and every point of `K` near `p` is the image of a point of `A` as close to
`0` as we wish, then near `p` the set `K` looks like `A`. -/
theorem planarAt_of_parametrisation {S : Type*} [TopologicalSpace S] {K : Set S} {p : S}
    {A : Set ℂ} (e₀ : OpenPartialHomeomorph ℂ S) (h0 : (0 : ℂ) ∈ e₀.source) (hp : e₀ 0 = p)
    (h₁ : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ A → e₀ z ∈ K)
    (h₂ : ∀ V ∈ 𝓝 (0 : ℂ), ∀ᶠ x in 𝓝 p, x ∈ K → ∃ z ∈ A ∩ V, e₀ z = x) :
    PlanarAt K p A := by
  obtain ⟨V₁, hV₁sub, hV₁o, hV₁0⟩ :=
    mem_nhds_iff.1 (inter_mem (e₀.open_source.mem_nhds h0) h₁)
  obtain ⟨U, hUsub, hUo, hUp⟩ := mem_nhds_iff.1 (h₂ V₁ (hV₁o.mem_nhds hV₁0))
  have hs : IsOpen (V₁ ∩ e₀ ⁻¹' U) := by
    have h : V₁ ∩ e₀ ⁻¹' U = V₁ ∩ (e₀.source ∩ e₀ ⁻¹' U) := by
      ext z
      exact ⟨fun hz => ⟨hz.1, (hV₁sub hz.1).1, hz.2⟩, fun hz => ⟨hz.1, hz.2.2⟩⟩
    rw [h]
    exact hV₁o.inter (e₀.continuousOn.isOpen_inter_preimage e₀.open_source hUo)
  refine ⟨(e₀.restrOpen _ hs).symm, ?_, ?_, ?_⟩
  · refine ⟨hp ▸ e₀.map_source h0, ?_⟩
    change e₀.symm p ∈ V₁ ∩ e₀ ⁻¹' U
    rw [← hp, e₀.left_inv h0]
    exact ⟨hV₁0, by rw [mem_preimage, hp]; exact hUp⟩
  · change e₀.symm p = 0
    rw [← hp, e₀.left_inv h0]
  · ext z
    constructor
    · rintro ⟨x, ⟨hxK, hxt, hxs⟩, rfl⟩
      change e₀.symm x ∈ V₁ ∩ e₀ ⁻¹' U at hxs
      have hxU : x ∈ U := by
        have := hxs.2
        rwa [mem_preimage, e₀.right_inv hxt] at this
      obtain ⟨z', ⟨hz'A, hz'V⟩, hz'⟩ := hUsub hxU hxK
      have hzz : z' = e₀.symm x := by
        rw [← hz', e₀.left_inv (hV₁sub hz'V).1]
      exact ⟨hzz ▸ hz'A, e₀.map_target hxt, hxs⟩
    · rintro ⟨hzA, hzs, hzV⟩
      exact ⟨e₀ z, ⟨(hV₁sub hzV.1).2 hzA, e₀.map_source hzs, by
        change e₀.symm (e₀ z) ∈ V₁ ∩ e₀ ⁻¹' U
        rw [e₀.left_inv hzs]
        exact hzV⟩, e₀.left_inv hzs⟩

/-- Two curves `α`, `β` through `p` with independent velocities `a`, `b` at the parameter `0`
are the images of the two axes under a parametrisation of a neighbourhood of `p`: the map
`z ↦ α (re z) + β (im z) - p` is a homeomorphism from an open neighbourhood of `0` onto an open
set. -/
theorem exists_parametrisation_of_transverse {α β : ℝ → ℂ} {a b : ℂ} (p : ℂ)
    (hα : HasStrictDerivAt α a 0) (hβ : HasStrictDerivAt β b 0)
    (hab : (a * (starRingEnd ℂ) b).im ≠ 0) :
    ∃ e₀ : OpenPartialHomeomorph ℂ ℂ, (0 : ℂ) ∈ e₀.source ∧
      ∀ z : ℂ, e₀ z = α z.re + β z.im - p := by
  set L : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.toSpanSingleton ℝ a).comp reCLM +
    (ContinuousLinearMap.toSpanSingleton ℝ b).comp imCLM with hL
  have hLz : ∀ z : ℂ, L z = z.re • a + z.im • b := fun z => by
    simp [hL, ContinuousLinearMap.toSpanSingleton_apply]
  have hd : a.im * b.re - a.re * b.im ≠ 0 := by
    have h : (a * (starRingEnd ℂ) b).im = a.im * b.re - a.re * b.im := by
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    rwa [h] at hab
  have hinj : L.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro z hz
    have hz' : z.re • a + z.im • b = 0 := by rw [← hLz]; exact hz
    have h1 := congrArg Complex.re hz'
    have h2 := congrArg Complex.im hz'
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re, Complex.add_im, Complex.mul_im,
      add_zero, Complex.zero_im] at h1 h2
    have hx : z.re * (a.im * b.re - a.re * b.im) = 0 := by linear_combination b.re * h2 - b.im * h1
    have hy : z.im * (a.im * b.re - a.re * b.im) = 0 := by linear_combination a.im * h1 - a.re * h2
    exact Complex.ext ((mul_eq_zero.1 hx).resolve_right hd) ((mul_eq_zero.1 hy).resolve_right hd)
  have hsurj : L.range = ⊤ := LinearMap.ker_eq_bot_iff_range_eq_top.1 hinj
  have hF : HasStrictFDerivAt (fun z : ℂ => α z.re + β z.im - p)
      (ContinuousLinearEquiv.ofBijective L hinj hsurj : ℂ →L[ℝ] ℂ) 0 := by
    rw [ContinuousLinearEquiv.coe_ofBijective]
    have h1 : HasStrictFDerivAt (fun z : ℂ => α z.re)
        ((ContinuousLinearMap.toSpanSingleton ℝ a).comp reCLM) 0 :=
      HasStrictFDerivAt.comp (0 : ℂ) (g := α) (f := reCLM) hα.hasStrictFDerivAt
        reCLM.hasStrictFDerivAt
    have h2 : HasStrictFDerivAt (fun z : ℂ => β z.im)
        ((ContinuousLinearMap.toSpanSingleton ℝ b).comp imCLM) 0 :=
      HasStrictFDerivAt.comp (0 : ℂ) (g := β) (f := imCLM) hβ.hasStrictFDerivAt
        imCLM.hasStrictFDerivAt
    exact (h1.add h2).sub_const p
  exact ⟨hF.toOpenPartialHomeomorph _, hF.mem_toOpenPartialHomeomorph_source, fun z => by
    rw [hF.toOpenPartialHomeomorph_coe]⟩

/-- Two transverse strands make a crossing: let `α`, `β` be curves in the plane through `p` at
the parameter `0`, with independent velocities there, which near `0` stay in `K`.  If every
point of `K` near `p` lies on one of the two curves, at a parameter as close to `0` as we wish,
then near `p` the set `K` looks like the cross. -/
theorem planarAt_cross_of_transverse {K : Set ℂ} {α β : ℝ → ℂ} {a b p : ℂ}
    (hα : HasStrictDerivAt α a 0) (hβ : HasStrictDerivAt β b 0) (hα0 : α 0 = p) (hβ0 : β 0 = p)
    (hab : (a * (starRingEnd ℂ) b).im ≠ 0)
    (hαK : ∀ᶠ t in 𝓝 (0 : ℝ), α t ∈ K) (hβK : ∀ᶠ t in 𝓝 (0 : ℝ), β t ∈ K)
    (hK : ∀ δ > 0, ∀ᶠ x in 𝓝 p, x ∈ K → ∃ t : ℝ, |t| < δ ∧ (α t = x ∨ β t = x)) :
    PlanarAt K p cross := by
  obtain ⟨e₀, h0, he₀⟩ := exists_parametrisation_of_transverse p hα hβ hab
  refine planarAt_of_parametrisation e₀ h0 (by simp [he₀, hα0, hβ0]) ?_ ?_
  · have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), α z.re ∈ K := (Complex.continuous_re.tendsto 0).eventually hαK
    have h2 : ∀ᶠ z in 𝓝 (0 : ℂ), β z.im ∈ K := (Complex.continuous_im.tendsto 0).eventually hβK
    filter_upwards [h1, h2] with z hz1 hz2 hz
    rcases hz with hz | hz
    · rw [he₀, hz, hα0, add_sub_cancel_left]
      exact hz2
    · rw [he₀, hz, hβ0, add_sub_cancel_right]
      exact hz1
  · intro V hV
    obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.1 hV
    filter_upwards [hK δ hδ] with x hx hxK
    obtain ⟨t, ht, h | h⟩ := hx hxK
    · refine ⟨(t : ℂ), ⟨Or.inr (Complex.ofReal_im t), hδV ?_⟩, ?_⟩
      · rw [mem_ball_zero_iff, Complex.norm_real]
        exact ht
      · rw [he₀, Complex.ofReal_re, Complex.ofReal_im, hβ0, add_sub_cancel_right]
        exact h
    · refine ⟨(t : ℂ) * I, ⟨Or.inl (by simp), hδV ?_⟩, ?_⟩
      · rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
        exact ht
      · rw [he₀]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
          Complex.I_im, mul_one, sub_self, Complex.mul_im, add_zero]
        rw [hα0, add_sub_cancel_left]
        exact h

/-- A nonzero velocity and its rotation by a right angle are independent. -/
theorem im_mul_conj_I_mul_ne_zero {a : ℂ} (ha : a ≠ 0) :
    (a * (starRingEnd ℂ) (I * a)).im ≠ 0 := by
  have h : (a * (starRingEnd ℂ) (I * a)).im = -(a.re * a.re + a.im * a.im) := by
    simp only [map_mul, Complex.conj_I, Complex.mul_im, Complex.mul_re, Complex.neg_re,
      Complex.I_re, Complex.neg_im, Complex.I_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [h, neg_ne_zero]
  intro h0
  have h1 : a.re = 0 := by nlinarith [sq_nonneg a.re, sq_nonneg a.im]
  have h2 : a.im = 0 := by nlinarith [sq_nonneg a.re, sq_nonneg a.im]
  exact ha (Complex.ext h1 h2)

/-- The straight line through `p` with velocity `v`. -/
theorem hasStrictDerivAt_add_smul (p v : ℂ) :
    HasStrictDerivAt (fun t : ℝ => p + t • v) v 0 := by
  simpa using ((hasStrictDerivAt_id (0 : ℝ)).smul_const v).const_add p

/-- A strand with nonzero velocity is locally a line: let `α` be a curve in the plane through
`p` at the parameter `0`, with nonzero velocity there, which near `0` stays in `K`.  If every
point of `K` near `p` lies on the curve, at a parameter as close to `0` as we wish, then near
`p` the set `K` looks like the real axis. -/
theorem planarAt_line_of_hasStrictDerivAt {K : Set ℂ} {α : ℝ → ℂ} {a p : ℂ}
    (hα : HasStrictDerivAt α a 0) (hα0 : α 0 = p) (ha : a ≠ 0)
    (hαK : ∀ᶠ t in 𝓝 (0 : ℝ), α t ∈ K)
    (hK : ∀ δ > 0, ∀ᶠ x in 𝓝 p, x ∈ K → ∃ t : ℝ, |t| < δ ∧ α t = x) :
    PlanarAt K p {z | z.im = 0} := by
  obtain ⟨e₀, h0, he₀⟩ := exists_parametrisation_of_transverse p hα
    (hasStrictDerivAt_add_smul p (I * a)) (im_mul_conj_I_mul_ne_zero ha)
  refine planarAt_of_parametrisation e₀ h0 (by simp [he₀, hα0]) ?_ ?_
  · have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), α z.re ∈ K := (Complex.continuous_re.tendsto 0).eventually hαK
    filter_upwards [h1] with z hz1 hz
    rw [he₀, show z.im = 0 from hz, zero_smul, add_zero, add_sub_cancel_right]
    exact hz1
  · intro V hV
    obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.1 hV
    filter_upwards [hK δ hδ] with x hx hxK
    obtain ⟨t, ht, h⟩ := hx hxK
    refine ⟨(t : ℂ), ⟨Complex.ofReal_im t, hδV ?_⟩, ?_⟩
    · rw [mem_ball_zero_iff, Complex.norm_real]
      exact ht
    · rw [he₀, Complex.ofReal_re, Complex.ofReal_im, zero_smul, add_zero, add_sub_cancel_right]
      exact h

end immersion

/-! ### The two diameters of the closed unit disc on the axes -/

section crossedDiameters

open Metric

/-- A planar chart for `K` at `p` is one for every set that agrees with `K` on an open
neighbourhood of `p`. -/
theorem PlanarAt.of_inter_eq {S : Type*} [TopologicalSpace S] {K K' U : Set S} {p : S}
    {A : Set ℂ} (hK : PlanarAt K p A) (hU : IsOpen U) (hp : p ∈ U) (h : K ∩ U = K' ∩ U) :
    PlanarAt K' p A := by
  obtain ⟨e, hpe, hp0, hKe⟩ := hK
  rw [image_inter_source_eq_iff] at hKe
  refine ⟨e.restrOpen U hU, ⟨hpe, hp⟩, hp0, ?_⟩
  rw [image_inter_source_eq_iff]
  rintro x ⟨hx, hxU⟩
  have h1 : x ∈ K' ↔ x ∈ K := by
    have h2 : x ∈ K ∩ U ↔ x ∈ K' ∩ U := by rw [h]
    exact ⟨fun hx' => (h2.2 ⟨hx', hxU⟩).1, fun hx' => (h2.1 ⟨hx', hxU⟩).1⟩
  exact h1.trans (hKe x hx)

/-- The points of the unit circle on the two axes are `1`, `i`, `-1` and `-i`. -/
theorem eq_of_mem_cross_of_norm_eq_one {x : ℂ} (hx : x ∈ cross) (hn : ‖x‖ = 1) :
    x = 1 ∨ x = I ∨ x = -1 ∨ x = -I := by
  rcases hx with h | h
  · have h1 : |x.im| = 1 := (Complex.abs_im_eq_norm.2 h).trans hn
    rcases (abs_eq (zero_le_one' ℝ)).1 h1 with h2 | h2
    · exact Or.inr (Or.inl (Complex.ext (by simpa using h) (by simpa using h2)))
    · exact Or.inr (Or.inr (Or.inr (Complex.ext (by simpa using h) (by simpa using h2))))
  · have h1 : |x.re| = 1 := (Complex.abs_re_eq_norm.2 h).trans hn
    rcases (abs_eq (zero_le_one' ℝ)).1 h1 with h2 | h2
    · exact Or.inl (Complex.ext (by simpa using h2) (by simpa using h))
    · exact Or.inr (Or.inr (Or.inl (Complex.ext (by simpa using h2) (by simpa using h))))

end crossedDiameters

end MarkedSurface
