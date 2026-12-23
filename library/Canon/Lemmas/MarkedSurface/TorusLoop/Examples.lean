/-
Immersed loops on the torus given by formulas: straight loops, loops that wind around the first
circle factor as graphs over it, and a small round circle.
-/
import Canon.Lemmas.MarkedSurface.TorusLoop.Generic
import Canon.Lemmas.MarkedSurface.TorusLoop.Classify

/-!
# Examples of loops on the torus

* `MarkedSurface.exists_loop_graph`: the loop `exp (i θ) ↦ (exp (i d θ), exp (i f θ))`, for an
  integer `d ≠ 0` and a `C¹` function `f` of period `2π` with values in `[-1, 1]`, the graph of
  `f` over the `d`-fold cover of the first circle factor.
* `MarkedSurface.exists_loop_sine`: the case `f = sin`; for `d = 2` the image is a figure eight,
  with the single crossing `(1, 1)`.
* `MarkedSurface.exists_loop_wavy`: the case `d = 2`, `f θ = sin (3 θ)`, with three crossings.
* `MarkedSurface.isCurveDiagram_range_powerLoop`: the straight loop `ζ ↦ (ζ ^ p, ζ ^ q)` for
  coprime `p`, `q`, which is injective and has no crossing.
* `MarkedSurface.exists_loop_smallCircle`: a null-homotopic simple closed curve.
-/

open Set Filter Topology Complex
open scoped Real

namespace MarkedSurface

/-! ### Angles -/

/-- Two real numbers closer than `2π` with the same exponential are equal. -/
theorem eq_of_circle_exp_eq {x y : ℝ} (h : Circle.exp x = Circle.exp y)
    (hxy : |x - y| < 2 * π) : x = y := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have hx : x - y = m * (2 * π) := by linarith
  rw [hx, abs_mul, abs_of_pos Real.two_pi_pos] at hxy
  have h1 : |(m : ℝ)| < 1 := by
    by_contra hcon
    push Not at hcon
    nlinarith [Real.two_pi_pos]
  have h2 : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
  rw [h2] at hm
  simpa using hm

/-- Two angles with the same cosine and the same sine differ by a multiple of `2π`. -/
theorem exists_int_of_cos_eq_of_sin_eq {s t : ℝ} (hc : Real.cos s = Real.cos t)
    (hs : Real.sin s = Real.sin t) : ∃ n : ℤ, s - t = n * (2 * π) := by
  have h : Circle.exp s = Circle.exp t := by
    apply Circle.ext
    rw [Circle.coe_exp, Circle.coe_exp, Complex.exp_mul_I, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      hc, hs]
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  exact ⟨m, by linarith⟩

/-- Of three angles with the same sine two differ by a multiple of `2π`. -/
theorem exists_int_of_sin_eq_of_sin_eq {r s t : ℝ} (h1 : Real.sin r = Real.sin s)
    (h2 : Real.sin s = Real.sin t) :
    (∃ n : ℤ, r - s = n * (2 * π)) ∨ (∃ n : ℤ, s - t = n * (2 * π)) ∨
      ∃ n : ℤ, r - t = n * (2 * π) := by
  obtain ⟨k, hk | hk⟩ := Real.sin_eq_sin_iff.1 h1
  · exact Or.inl ⟨-k, by push_cast; linarith⟩
  obtain ⟨l, hl | hl⟩ := Real.sin_eq_sin_iff.1 h2
  · exact Or.inr (Or.inl ⟨-l, by push_cast; linarith⟩)
  · exact Or.inr (Or.inr ⟨k - l, by push_cast; linarith⟩)

/-- A half-integer multiple of `2π` is not an integer multiple of `2π`. -/
theorem neg_pi_ne_int_mul (n : ℤ) : -π ≠ n * (2 * π) := by
  intro h
  have h1 : (2 * n + 1 : ℝ) * π = 0 := by linarith
  have h2 : (2 * n + 1 : ℝ) = 0 := (mul_eq_zero.1 h1).resolve_right Real.pi_ne_zero
  have h3 : (2 * n + 1 : ℤ) = 0 := by exact_mod_cast h2
  omega

/-! ### Graphs over the first circle factor -/

section Graph

variable {d : ℤ} {f : ℝ → ℝ}

/-- The lift to the plane of the graph of `f` over the `d`-fold cover of the circle. -/
noncomputable def graphLift (d : ℤ) (f : ℝ → ℝ) (θ : ℝ) : ℂ :=
  ((d * θ : ℝ) : ℂ) + ((f θ : ℝ) : ℂ) * I

/-- The real part of the lift of a graph. -/
theorem graphLift_re (d : ℤ) (f : ℝ → ℝ) (θ : ℝ) : (graphLift d f θ).re = d * θ := by
  simp [graphLift]

/-- The imaginary part of the lift of a graph. -/
theorem graphLift_im (d : ℤ) (f : ℝ → ℝ) (θ : ℝ) : (graphLift d f θ).im = f θ := by
  simp [graphLift]

/-- The lift of a graph covers the graph of `f` over the `d`-fold cover of the circle. -/
theorem torusExp_graphLift (d : ℤ) (f : ℝ → ℝ) (θ : ℝ) :
    torusExp (graphLift d f θ) = (Circle.exp (d * θ), Circle.exp (f θ)) := by
  unfold torusExp
  rw [graphLift_re, graphLift_im]

/-- The lift of the graph of a continuously differentiable function is continuously
differentiable. -/
theorem contDiff_graphLift (hf : ContDiff ℝ 1 f) : ContDiff ℝ 1 (graphLift d f) :=
  (ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).add
    ((ofRealCLM.contDiff.comp hf).mul contDiff_const)

/-- The velocity of the lift of a graph. -/
theorem deriv_graphLift (hf : ContDiff ℝ 1 f) (θ : ℝ) :
    deriv (graphLift d f) θ = (d : ℂ) + ((deriv f θ : ℝ) : ℂ) * I := by
  have h1 : HasDerivAt (fun θ : ℝ => ((d * θ : ℝ) : ℂ)) (((d : ℝ) * 1 : ℝ) : ℂ) θ :=
    ((hasDerivAt_id θ).const_mul (d : ℝ)).ofReal_comp
  have h2 : HasDerivAt (fun θ : ℝ => ((f θ : ℝ) : ℂ)) ((deriv f θ : ℝ) : ℂ) θ :=
    (hf.differentiable one_ne_zero θ).hasDerivAt.ofReal_comp
  have h3 := (h1.add (h2.mul_const I)).deriv
  rw [mul_one] at h3
  rw [← ofReal_intCast]
  exact h3

/-- Two parameters of the graph lie over the same point of the torus exactly when `d` times
their difference is a multiple of `2π` and `f` takes the same value at them. -/
theorem torusExp_graphLift_eq_iff (hb : ∀ θ, |f θ| ≤ 1) {s t : ℝ} :
    torusExp (graphLift d f s) = torusExp (graphLift d f t) ↔
      (∃ n : ℤ, d * (s - t) = n * (2 * π)) ∧ f s = f t := by
  rw [torusExp_graphLift, torusExp_graphLift, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h1
    refine ⟨⟨n, by linarith⟩, eq_of_circle_exp_eq h2 ?_⟩
    have h3 := abs_sub (f s) (f t)
    have := hb s
    have := hb t
    have := Real.pi_gt_three
    linarith
  · rintro ⟨⟨n, hn⟩, h2⟩
    exact ⟨Circle.exp_eq_exp.2 ⟨n, by linarith⟩, by rw [h2]⟩

/-- **Graphs over the first circle factor.**  Let `d ≠ 0` be an integer and `f` a `C¹` function
of period `2π` with values in `[-1, 1]`.  Suppose that at two parameters, not congruent modulo
`2π`, at which the curve `θ ↦ (exp (i d θ), exp (i f θ))` passes through the same point, the
derivatives of `f` differ, and that of three parameters with the same image two are congruent.
Then this curve is a loop `c` on the torus of class `(d, 0)`, whose image is a curve diagram,
the crossings of which are the double points; the loop takes distinct parameters to distinct
points except at crossings, and at each crossing it runs along the real axis of a planar chart
in which its image is the cross. -/
theorem exists_loop_graph (hd : d ≠ 0) (hf : ContDiff ℝ 1 f)
    (hper : Function.Periodic f (2 * π)) (hb : ∀ θ, |f θ| ≤ 1)
    (htrans : ∀ s t, (∃ n : ℤ, d * (s - t) = n * (2 * π)) → f s = f t →
      (∀ n : ℤ, s - t ≠ n * (2 * π)) → deriv f s ≠ deriv f t)
    (hdouble : ∀ r s t, (∃ n : ℤ, d * (r - s) = n * (2 * π)) → f r = f s →
      (∃ n : ℤ, d * (s - t) = n * (2 * π)) → f s = f t →
      (∃ n : ℤ, r - s = n * (2 * π)) ∨ (∃ n : ℤ, s - t = n * (2 * π)) ∨
        ∃ n : ℤ, r - t = n * (2 * π)) :
    ∃ c : C(Circle, Circle × Circle),
      (∀ θ, c (Circle.exp θ) = (Circle.exp (d * θ), Circle.exp (f θ))) ∧
      Torus.loopClass c = ![d, 0] ∧
      (∀ θ₀, IsCrossing ∅ (range c) (Circle.exp (d * θ₀), Circle.exp (f θ₀)) ↔
        ∃ θ₁, (∃ n : ℤ, d * (θ₁ - θ₀) = n * (2 * π)) ∧ f θ₁ = f θ₀ ∧
          ∀ n : ℤ, θ₀ - θ₁ ≠ n * (2 * π)) ∧
      IsCurveDiagram ∅ (range c) ∧
      (∀ ζ ζ', c ζ = c ζ' → ζ = ζ' ∨ IsCrossing ∅ (range c) (c ζ)) ∧
      ∀ ζ, IsCrossing ∅ (range c) (c ζ) → ∃ e : OpenPartialHomeomorph (Circle × Circle) ℂ,
        c ζ ∈ e.source ∧ e (c ζ) = 0 ∧ e '' (range c ∩ e.source) = cross ∩ e.target ∧
        ∀ᶠ ξ in 𝓝 ζ, (e (c ξ)).im = 0 ∧ (c ξ = c ζ → ξ = ζ) := by
  obtain ⟨c, hc, hclass, hC, hiff, hinj, hst⟩ := exists_loop_of_lift (γ := graphLift d f)
    (a := d) (b := 0) (contDiff_graphLift hf)
    (fun θ => by rw [graphLift_re, graphLift_re]; ring)
    (fun θ => by rw [graphLift_im, graphLift_im, hper θ]; simp)
    (fun θ h0 => by
      have h1 := congrArg Complex.re h0
      rw [deriv_graphLift hf] at h1
      simp at h1
      exact hd h1)
    (fun s t hst hn => by
      obtain ⟨h1, h2⟩ := (torusExp_graphLift_eq_iff hb).1 hst
      have h3 := htrans s t h1 h2 hn
      rw [deriv_graphLift hf, deriv_graphLift hf]
      have h4 : (((d : ℂ) + ((deriv f s : ℝ) : ℂ) * I) *
          (starRingEnd ℂ) ((d : ℂ) + ((deriv f t : ℝ) : ℂ) * I)).im =
          d * (deriv f s - deriv f t) := by
        simp
        ring
      rw [h4]
      exact mul_ne_zero (by exact_mod_cast hd) (sub_ne_zero.2 h3))
    (fun r s t hrs hst => by
      obtain ⟨h1, h2⟩ := (torusExp_graphLift_eq_iff hb).1 hrs
      obtain ⟨h3, h4⟩ := (torusExp_graphLift_eq_iff hb).1 hst
      exact hdouble r s t h1 h2 h3 h4)
  refine ⟨c, fun θ => by rw [hc, torusExp_graphLift], hclass, fun θ₀ => ?_, hC, hinj, hst⟩
  rw [← torusExp_graphLift, hiff]
  constructor
  · rintro ⟨θ₁, h1, hn⟩
    obtain ⟨h2, h3⟩ := (torusExp_graphLift_eq_iff hb).1 h1
    exact ⟨θ₁, h2, h3, hn⟩
  · rintro ⟨θ₁, h2, h3, hn⟩
    exact ⟨θ₁, (torusExp_graphLift_eq_iff hb).2 ⟨h2, h3⟩, hn⟩

end Graph

/-! ### The sine graphs -/

/-- **The sine graphs.**  For an integer `d ≠ 0` the curve `θ ↦ (exp (i d θ), exp (i sin θ))` is a
loop `c` on the torus of class `(d, 0)`, whose image is a curve diagram traversed once by `c`:
the loop takes distinct parameters to distinct points except at crossings, and at each crossing
it runs along the real axis of a planar chart in which its image is the cross. -/
theorem exists_loop_sine {d : ℤ} (hd : d ≠ 0) :
    ∃ c : C(Circle, Circle × Circle),
      (∀ θ, c (Circle.exp θ) = (Circle.exp (d * θ), Circle.exp (Real.sin θ))) ∧
      Torus.loopClass c = ![d, 0] ∧
      (∀ θ₀, IsCrossing ∅ (range c) (Circle.exp (d * θ₀), Circle.exp (Real.sin θ₀)) ↔
        ∃ θ₁, (∃ n : ℤ, d * (θ₁ - θ₀) = n * (2 * π)) ∧ Real.sin θ₁ = Real.sin θ₀ ∧
          ∀ n : ℤ, θ₀ - θ₁ ≠ n * (2 * π)) ∧
      IsCurveDiagram ∅ (range c) ∧
      (∀ ζ ζ', c ζ = c ζ' → ζ = ζ' ∨ IsCrossing ∅ (range c) (c ζ)) ∧
      ∀ ζ, IsCrossing ∅ (range c) (c ζ) → ∃ e : OpenPartialHomeomorph (Circle × Circle) ℂ,
        c ζ ∈ e.source ∧ e (c ζ) = 0 ∧ e '' (range c ∩ e.source) = cross ∩ e.target ∧
        ∀ᶠ ξ in 𝓝 ζ, (e (c ξ)).im = 0 ∧ (c ξ = c ζ → ξ = ζ) := by
  refine exists_loop_graph hd (Real.contDiff_sin.of_le (mod_cast le_top)) Real.sin_periodic
    Real.abs_sin_le_one (fun s t _ h2 hn h3 => ?_) fun r s t _ h2 _ h4 =>
      exists_int_of_sin_eq_of_sin_eq h2 h4
  rw [Real.deriv_sin] at h3
  obtain ⟨n, h⟩ := exists_int_of_cos_eq_of_sin_eq h3 h2
  exact hn n h

/-- The crossings of the figure eight `θ ↦ (exp (2 i θ), exp (i sin θ))`: a double point of this
curve is the point `(1, 1)`, and `(1, 1)` is a double point. -/
theorem sine_two_meets_iff {θ₀ : ℝ} :
    (∃ θ₁ : ℝ, (∃ n : ℤ, ((2 : ℤ) : ℝ) * (θ₁ - θ₀) = n * (2 * π)) ∧
        Real.sin θ₁ = Real.sin θ₀ ∧ ∀ n : ℤ, θ₀ - θ₁ ≠ n * (2 * π)) ↔
      ∃ k : ℤ, θ₀ = k * π := by
  constructor
  · rintro ⟨θ₁, ⟨n, hn⟩, hs, hne⟩
    have h1 : θ₁ = θ₀ + n * π := by push_cast at hn; linarith
    obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' n
    · exact absurd (show θ₀ - θ₁ = (-k : ℤ) * (2 * π) by rw [h1]; push_cast; ring) (hne (-k))
    · rw [h1, Real.sin_add_int_mul_pi, Odd.neg_one_zpow ⟨k, rfl⟩] at hs
      have h0 : Real.sin θ₀ = 0 := by linarith
      obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 h0
      exact ⟨m, hm.symm⟩
  · rintro ⟨k, rfl⟩
    refine ⟨k * π + π, ⟨1, by push_cast; ring⟩, ?_, fun n hn => neg_pi_ne_int_mul n (by linarith)⟩
    rw [Real.sin_add_pi, Real.sin_int_mul_pi, neg_zero]

/-- **The figure eight on the torus.**  The curve `θ ↦ (exp (2 i θ), exp (i sin θ))` is a loop `c`
on the torus of class `(2, 0)`; its image is a curve diagram traversed once by `c`, with the
single crossing `(1, 1)`. -/
theorem exists_loop_figureEight :
    ∃ c : C(Circle, Circle × Circle),
      (range c = range fun θ : ℝ => (Circle.exp (2 * θ), Circle.exp (Real.sin θ))) ∧
      Torus.loopClass c = ![2, 0] ∧ (∀ x, IsCrossing ∅ (range c) x ↔ x = (1, 1)) ∧
      IsCurveDiagram ∅ (range c) ∧
      (∀ ζ ζ', c ζ = c ζ' → ζ = ζ' ∨ IsCrossing ∅ (range c) (c ζ)) ∧
      ∀ ζ, IsCrossing ∅ (range c) (c ζ) → ∃ e : OpenPartialHomeomorph (Circle × Circle) ℂ,
        c ζ ∈ e.source ∧ e (c ζ) = 0 ∧ e '' (range c ∩ e.source) = cross ∩ e.target ∧
        ∀ᶠ ξ in 𝓝 ζ, (e (c ξ)).im = 0 ∧ (c ξ = c ζ → ξ = ζ) := by
  obtain ⟨c, hc, hclass, hiff, hC, hinj, hst⟩ := exists_loop_sine (d := 2) two_ne_zero
  have hc' : ∀ θ, c (Circle.exp θ) = (Circle.exp (2 * θ), Circle.exp (Real.sin θ)) := fun θ => by
    rw [hc]
    norm_num
  refine ⟨c, ?_, hclass, fun x => ?_, hC, hinj, hst⟩
  · ext x
    constructor
    · rintro ⟨ζ, rfl⟩
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective ζ
      exact ⟨θ, (hc' θ).symm⟩
    · rintro ⟨θ, rfl⟩
      exact ⟨Circle.exp θ, hc' θ⟩
  · constructor
    · intro hx
      obtain ⟨ζ, rfl⟩ := hx.1
      obtain ⟨θ₀, rfl⟩ := Circle.exp_surjective ζ
      rw [hc] at hx
      obtain ⟨k, rfl⟩ := sine_two_meets_iff.1 ((hiff θ₀).1 hx)
      rw [hc', Real.sin_int_mul_pi, Circle.exp_zero,
        show 2 * ((k : ℝ) * π) = k * (2 * π) by ring, Circle.exp_int_mul_two_pi]
    · rintro rfl
      have h := (hiff 0).2 (sine_two_meets_iff.2 ⟨0, by simp⟩)
      simpa using h

/-! ### The wavy loop -/

/-- The derivative of `θ ↦ sin (3 θ)`. -/
theorem deriv_sin_three_mul (θ : ℝ) :
    deriv (fun θ : ℝ => Real.sin (3 * θ)) θ = 3 * Real.cos (3 * θ) := by
  have h : HasDerivAt (fun θ : ℝ => Real.sin (3 * θ)) (Real.cos (3 * θ) * (3 * 1)) θ :=
    (Real.hasDerivAt_sin (3 * θ)).comp θ ((hasDerivAt_id θ).const_mul 3)
  rw [h.deriv]
  ring

/-- **The wavy loop.**  The curve `θ ↦ (exp (2 i θ), exp (i sin (3 θ)))` is a loop `c` on the torus
of class `(2, 0)`; its image is a curve diagram traversed once by `c`, and the points `(1, 1)`
and `(exp (2 π i / 3), 1)` are crossings of it. -/
theorem exists_loop_wavy :
    ∃ c : C(Circle, Circle × Circle),
      (range c = range fun θ : ℝ => (Circle.exp (2 * θ), Circle.exp (Real.sin (3 * θ)))) ∧
      Torus.loopClass c = ![2, 0] ∧ IsCrossing ∅ (range c) (1, 1) ∧
      IsCrossing ∅ (range c) (Circle.exp (2 * π / 3), 1) ∧
      IsCurveDiagram ∅ (range c) ∧
      (∀ ζ ζ', c ζ = c ζ' → ζ = ζ' ∨ IsCrossing ∅ (range c) (c ζ)) ∧
      ∀ ζ, IsCrossing ∅ (range c) (c ζ) → ∃ e : OpenPartialHomeomorph (Circle × Circle) ℂ,
        c ζ ∈ e.source ∧ e (c ζ) = 0 ∧ e '' (range c ∩ e.source) = cross ∩ e.target ∧
        ∀ᶠ ξ in 𝓝 ζ, (e (c ξ)).im = 0 ∧ (c ξ = c ζ → ξ = ζ) := by
  have hcd : ContDiff ℝ 1 fun θ : ℝ => Real.sin (3 * θ) :=
    (Real.contDiff_sin.of_le (mod_cast le_top)).comp (contDiff_const.mul contDiff_id)
  have hper : Function.Periodic (fun θ : ℝ => Real.sin (3 * θ)) (2 * π) := fun θ => by
    show Real.sin (3 * (θ + 2 * π)) = Real.sin (3 * θ)
    rw [show 3 * (θ + 2 * π) = 3 * θ + (3 : ℤ) * (2 * π) by push_cast; ring]
    exact Real.sin_periodic.int_mul 3 _
  -- two parameters with the same first coordinate differ by a multiple of `π`
  have hpi : ∀ s t : ℝ, (∃ n : ℤ, ((2 : ℤ) : ℝ) * (s - t) = n * (2 * π)) →
      ∃ n : ℤ, s = t + n * π := by
    rintro s t ⟨n, hn⟩
    exact ⟨n, by push_cast at hn; linarith⟩
  obtain ⟨c, hc, hclass, hiff, hC, hinj, hst⟩ := exists_loop_graph (d := 2)
    (f := fun θ : ℝ => Real.sin (3 * θ)) two_ne_zero hcd hper
    (fun θ => Real.abs_sin_le_one _)
    (fun s t h1 h2 hn h3 => by
      obtain ⟨n, rfl⟩ := hpi s t h1
      obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' n
      · exact hn k (by push_cast; ring)
      · rw [deriv_sin_three_mul, deriv_sin_three_mul] at h3
        have e : 3 * (t + ((2 * k + 1 : ℤ) : ℝ) * π) =
            3 * t + ((2 * (3 * k + 1) + 1 : ℤ) : ℝ) * π := by
          push_cast
          ring
        rw [e, Real.cos_add_int_mul_pi, Odd.neg_one_zpow ⟨3 * k + 1, rfl⟩] at h3
        rw [e, Real.sin_add_int_mul_pi, Odd.neg_one_zpow ⟨3 * k + 1, rfl⟩] at h2
        have hs : Real.sin (3 * t) = 0 := by linarith
        have hcos : Real.cos (3 * t) = 0 := by linarith
        have := Real.sin_sq_add_cos_sq (3 * t)
        rw [hs, hcos] at this
        norm_num at this)
    (fun r s t h1 _ h3 _ => by
      obtain ⟨n, rfl⟩ := hpi r s h1
      obtain ⟨m, rfl⟩ := hpi s t h3
      obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' n
      · exact Or.inl ⟨k, by push_cast; ring⟩
      obtain ⟨l, rfl | rfl⟩ := Int.even_or_odd' m
      · exact Or.inr (Or.inl ⟨l, by push_cast; ring⟩)
      · exact Or.inr (Or.inr ⟨k + l + 1, by push_cast; ring⟩))
  have hc' : ∀ θ, c (Circle.exp θ) = (Circle.exp (2 * θ), Circle.exp (Real.sin (3 * θ))) :=
    fun θ => by
      rw [hc]
      norm_num
  refine ⟨c, ?_, hclass, ?_, ?_, hC, hinj, hst⟩
  · ext x
    constructor
    · rintro ⟨ζ, rfl⟩
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective ζ
      exact ⟨θ, (hc' θ).symm⟩
    · rintro ⟨θ, rfl⟩
      exact ⟨Circle.exp θ, hc' θ⟩
  · have h := (hiff 0).2 ⟨π, ⟨1, by push_cast; ring⟩, by
      show Real.sin (3 * π) = Real.sin (3 * 0)
      rw [mul_zero, Real.sin_zero, show 3 * π = ((3 : ℤ) : ℝ) * π by push_cast; ring,
        Real.sin_int_mul_pi], fun n hn => neg_pi_ne_int_mul n (by linarith)⟩
    simpa using h
  · have h := (hiff (π / 3)).2 ⟨π / 3 + π, ⟨1, by push_cast; ring⟩, by
      show Real.sin (3 * (π / 3 + π)) = Real.sin (3 * (π / 3))
      rw [show 3 * (π / 3 + π) = ((4 : ℤ) : ℝ) * π by push_cast; ring, Real.sin_int_mul_pi,
        show 3 * (π / 3) = π by ring, Real.sin_pi], fun n hn => neg_pi_ne_int_mul n (by linarith)⟩
    have e1 : ((2 : ℤ) : ℝ) * (π / 3) = 2 * π / 3 := by push_cast; ring
    have e2 : Real.sin (3 * (π / 3)) = 0 := by rw [show 3 * (π / 3) = π by ring, Real.sin_pi]
    rw [e1] at h
    rwa [e2, Circle.exp_zero] at h

/-! ### Straight loops -/

/-- The straight line of slope `(p, q)` in the plane. -/
noncomputable def straightLift (p q : ℤ) (θ : ℝ) : ℂ := ((p * θ : ℝ) : ℂ) + ((q * θ : ℝ) : ℂ) * I

/-- The straight line of slope `(p, q)` covers the loop `ζ ↦ (ζ ^ p, ζ ^ q)`. -/
theorem torusExp_straightLift (p q : ℤ) (θ : ℝ) :
    torusExp (straightLift p q θ) = Torus.powerLoop p q (Circle.exp θ) := by
  unfold torusExp straightLift
  rw [Torus.powerLoop_apply, ← Circle.exp_intCast_mul, ← Circle.exp_intCast_mul]
  simp

/-- **Straight loops.**  For coprime integers `p`, `q` the loop `ζ ↦ (ζ ^ p, ζ ^ q)` on the torus
is injective and its image is a curve diagram without crossings. -/
theorem isCurveDiagram_range_powerLoop {p q : ℤ} (h : Int.gcd p q = 1) :
    IsCurveDiagram ∅ (range (Torus.powerLoop p q)) ∧ Function.Injective (Torus.powerLoop p q) ∧
      ∀ x, ¬ IsCrossing ∅ (range (Torus.powerLoop p q)) x := by
  have hcd : ContDiff ℝ 1 (straightLift p q) :=
    (ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).add
      ((ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const)
  have hderiv : ∀ θ, deriv (straightLift p q) θ = (p : ℂ) + (q : ℂ) * I := fun θ => by
    have h1 : HasDerivAt (fun θ : ℝ => ((p * θ : ℝ) : ℂ)) (((p : ℝ) * 1 : ℝ) : ℂ) θ :=
      ((hasDerivAt_id θ).const_mul (p : ℝ)).ofReal_comp
    have h2 : HasDerivAt (fun θ : ℝ => ((q * θ : ℝ) : ℂ)) (((q : ℝ) * 1 : ℝ) : ℂ) θ :=
      ((hasDerivAt_id θ).const_mul (q : ℝ)).ofReal_comp
    have h3 := (h1.add (h2.mul_const I)).deriv
    rw [mul_one, mul_one] at h3
    rw [← ofReal_intCast, ← ofReal_intCast]
    exact h3
  have hb : (p : ℝ) * Int.gcdA p q + q * Int.gcdB p q = 1 := by
    have := Int.gcd_eq_gcd_ab p q
    rw [h] at this
    exact_mod_cast this.symm
  obtain ⟨c, hc, -, hC, hinj, hX⟩ := exists_loop_of_lift_injective (γ := straightLift p q)
    (a := p) (b := q) hcd
    (fun θ => by simp [straightLift]; ring) (fun θ => by simp [straightLift]; ring)
    (fun θ h0 => by
      rw [hderiv] at h0
      have h1 := congrArg Complex.re h0
      have h2 := congrArg Complex.im h0
      simp at h1 h2
      rw [h1, h2] at hb
      simp at hb)
    (fun s t hst => by
      obtain ⟨n, m, hn, hm⟩ := torusExp_eq_iff.1 hst
      simp [straightLift] at hn hm
      refine ⟨n * Int.gcdA p q + m * Int.gcdB p q, ?_⟩
      push_cast
      have e : s - t = (s - t) * ((p : ℝ) * Int.gcdA p q + q * Int.gcdB p q) := by
        rw [hb, mul_one]
      rw [e]
      linear_combination (Int.gcdA p q : ℝ) * hn + (Int.gcdB p q : ℝ) * hm)
  have hcp : c = Torus.powerLoop p q := by
    ext1 ζ
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective ζ
    rw [hc, torusExp_straightLift]
  rw [hcp] at hC hinj hX
  exact ⟨hC, hinj, hX⟩

/-! ### A small circle -/

/-- **A small circle on the torus.**  The curve `θ ↦ (exp (i cos θ), exp (i sin θ))` is an
injective loop on the torus of class `(0, 0)`, whose image is a curve diagram without
crossings. -/
theorem exists_loop_smallCircle :
    ∃ c : C(Circle, Circle × Circle), Torus.loopClass c = ![0, 0] ∧
      IsCurveDiagram ∅ (range c) ∧ Function.Injective c ∧ ∀ x, ¬ IsCrossing ∅ (range c) x := by
  have hcd : ContDiff ℝ 1 fun θ : ℝ => ((Real.cos θ : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * I :=
    (ofRealCLM.contDiff.comp (Real.contDiff_cos.of_le (mod_cast le_top))).add
      ((ofRealCLM.contDiff.comp (Real.contDiff_sin.of_le (mod_cast le_top))).mul contDiff_const)
  have hderiv : ∀ θ, deriv (fun θ : ℝ => ((Real.cos θ : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * I) θ =
      ((-Real.sin θ : ℝ) : ℂ) + ((Real.cos θ : ℝ) : ℂ) * I := fun θ =>
    ((Real.hasDerivAt_cos θ).ofReal_comp.add
      ((Real.hasDerivAt_sin θ).ofReal_comp.mul_const I)).deriv
  obtain ⟨c, -, hclass, hC, hinj, hX⟩ := exists_loop_of_lift_injective
    (γ := fun θ : ℝ => ((Real.cos θ : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * I) (a := 0) (b := 0) hcd
    (fun θ => by simp) (fun θ => by simp)
    (fun θ h0 => by
      rw [hderiv] at h0
      have h1 : -Real.sin θ = 0 := by
        simpa only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero, zero_re] using congrArg Complex.re h0
      have h2 : Real.cos θ = 0 := by
        simpa only [add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im, mul_one,
          zero_add, add_zero, zero_im] using congrArg Complex.im h0
      have := Real.sin_sq_add_cos_sq θ
      rw [neg_eq_zero.1 h1, h2] at this
      norm_num at this)
    (fun s t hst => by
      unfold torusExp at hst
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, add_im, mul_im, zero_add, Prod.mk.injEq] at hst
      have hpi := Real.pi_gt_three
      have h1 : Real.cos s = Real.cos t := eq_of_circle_exp_eq hst.1 (by
        have := abs_sub (Real.cos s) (Real.cos t)
        have := Real.abs_cos_le_one s
        have := Real.abs_cos_le_one t
        linarith)
      have h2 : Real.sin s = Real.sin t := eq_of_circle_exp_eq hst.2 (by
        have := abs_sub (Real.sin s) (Real.sin t)
        have := Real.abs_sin_le_one s
        have := Real.abs_sin_le_one t
        linarith)
      exact exists_int_of_cos_eq_of_sin_eq h1 h2)
  exact ⟨c, hclass, hC, hinj, hX⟩

/-- The point `exp (2 π i / 3)` of the circle is not `1`. -/
theorem circle_exp_two_pi_div_three_ne_one : Circle.exp (2 * π / 3) ≠ 1 := by
  intro h
  obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h
  have h1 : (3 * n - 1 : ℝ) * π = 0 := by linarith
  have h2 : (3 * n - 1 : ℝ) = 0 := (mul_eq_zero.1 h1).resolve_right Real.pi_ne_zero
  have h3 : (3 * n - 1 : ℤ) = 0 := by exact_mod_cast h2
  omega

end MarkedSurface
