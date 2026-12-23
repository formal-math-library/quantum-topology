/-
Closed curves on the torus given by their lifts to the plane: the image of an immersed loop
whose only multiple points are transverse double points is a curve diagram traversed once by
the loop.
-/
import Canon.Lemmas.MarkedSurface.TorusLoop.Charts
import Canon.Lemmas.Topology.TorusLoop

/-!
# Immersed loops on the torus

The plane covers the torus `Circle × Circle` by `w ↦ (exp (i re w), exp (i im w))`.  A curve `γ`
in the plane with `γ (θ + 2π) = γ θ + 2π (a + b i)` for integers `a`, `b` covers a loop on the
torus of class `(a, b)`.  If `γ` is `C¹` with nowhere vanishing derivative, and on the torus the
loop has only transverse double points, then its image is a curve diagram, the crossings of
which are the double points, and near each crossing the loop runs along an axis of a chart in
which the image is the cross.

* `MarkedSurface.torusExp`: the covering.
* `MarkedSurface.exists_chart_torusExp`: it is a local homeomorphism.
* `MarkedSurface.exists_loop_of_periodic`: a function of period `2π` is a function on the circle.
* `MarkedSurface.exists_loop_of_lift`: the loop covered by `γ`, with its class, its image, its
  crossings and its charts at the crossings.
-/

open Set Filter Topology Complex
open scoped Real

namespace MarkedSurface

/-- The covering of the torus by the plane: `w ↦ (exp (i re w), exp (i im w))`. -/
noncomputable def torusExp (w : ℂ) : Circle × Circle := (Circle.exp w.re, Circle.exp w.im)

/-- The covering of the torus by the plane is continuous. -/
theorem continuous_torusExp : Continuous torusExp := by
  unfold torusExp
  fun_prop

/-- The covering of the torus by the plane is a homomorphism. -/
theorem torusExp_add (w w' : ℂ) : torusExp (w + w') = torusExp w * torusExp w' := by
  ext1
  · simp [torusExp, Circle.exp_add]
  · simp [torusExp, Circle.exp_add]

/-- Two points of the plane lie over the same point of the torus exactly when their coordinates
differ by integer multiples of `2π`. -/
theorem torusExp_eq_iff {w w' : ℂ} : torusExp w = torusExp w' ↔
    ∃ n m : ℤ, w.re = w'.re + n * (2 * π) ∧ w.im = w'.im + m * (2 * π) := by
  unfold torusExp
  rw [Prod.mk.injEq, Circle.exp_eq_exp, Circle.exp_eq_exp]
  constructor
  · rintro ⟨⟨n, hn⟩, m, hm⟩
    exact ⟨n, m, hn, hm⟩
  · rintro ⟨n, m, hn, hm⟩
    exact ⟨⟨n, hn⟩, m, hm⟩

/-- Translating by the difference of two points over the same point of the torus does not
change the point of the torus under a point of the plane. -/
theorem torusExp_add_sub {w w' : ℂ} (h : torusExp w' = torusExp w) (v : ℂ) :
    torusExp (v + (w - w')) = torusExp v := by
  have h1 : torusExp w = torusExp w' * torusExp (w - w') := by
    rw [← torusExp_add, add_sub_cancel]
  have h2 : torusExp (w - w') = 1 := by
    rw [← h] at h1
    exact (mul_eq_left.1 h1.symm)
  rw [torusExp_add, h2, mul_one]

/-- Near each point of the plane the covering of the torus is a partial homeomorphism. -/
theorem exists_chart_torusExp (w₀ : ℂ) :
    ∃ F : OpenPartialHomeomorph ℂ (Circle × Circle), w₀ ∈ F.source ∧
      ∀ w, F w = torusExp w := by
  obtain ⟨e₁, he₁s, he₁⟩ := Circle.isCoveringMap_exp.isLocalHomeomorph w₀.re
  obtain ⟨e₂, he₂s, he₂⟩ := Circle.isCoveringMap_exp.isLocalHomeomorph w₀.im
  refine ⟨Complex.equivRealProdCLM.toHomeomorph.toOpenPartialHomeomorph.trans (e₁.prod e₂),
    ?_, fun w => ?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    refine ⟨mem_univ _, ?_⟩
    change (w₀.re, w₀.im) ∈ e₁.source ×ˢ e₂.source
    exact ⟨he₁s, he₂s⟩
  · change (e₁ w.re, e₂ w.im) = _
    rw [← he₁, ← he₂]
    rfl

/-- A continuous function of period `2π` on the line is a continuous function on the circle. -/
theorem exists_loop_of_periodic {X : Type*} [TopologicalSpace X] {Γ : ℝ → X} (hΓ : Continuous Γ)
    (hper : Function.Periodic Γ (2 * π)) : ∃ c : C(Circle, X), ∀ θ, c (Circle.exp θ) = Γ θ := by
  have hfac : Function.FactorsThrough (⟨Γ, hΓ⟩ : C(ℝ, X)) Circle.exp := by
    intro x y hxy
    obtain ⟨m, rfl⟩ := Circle.exp_eq_exp.1 hxy
    exact hper.int_mul m y
  have hq : IsQuotientMap (Circle.exp : ℝ → Circle) :=
    Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.isQuotientMap
      Circle.exp.continuous Circle.exp_surjective
  exact ⟨hq.lift ⟨Γ, hΓ⟩ hfac, fun θ =>
    congrArg (fun k : C(ℝ, X) => k θ) (hq.lift_comp ⟨Γ, hΓ⟩ hfac)⟩

section Lift

variable {γ : ℝ → ℂ}

/-- A `C¹` curve stays in an open set that contains one of its points for a while. -/
theorem exists_forall_abs_lt_mem (hγ : Continuous γ) {U : Set ℂ} (hU : IsOpen U) {τ : ℝ}
    {v : ℂ} (hτ : γ τ + v ∈ U) : ∃ δ > 0, ∀ t : ℝ, |t| < δ → γ (τ + t) + v ∈ U := by
  have hc : ContinuousAt (fun t : ℝ => γ (τ + t) + v) 0 := by fun_prop
  have h0 : (fun t : ℝ => γ (τ + t) + v) 0 ∈ U := by simpa using hτ
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 (hc.eventually (hU.mem_nhds h0))
  exact ⟨δ, hδ, fun t ht => h (by rwa [Real.dist_eq, sub_zero])⟩

/-- A simple point of a closed curve on the torus is a regular point of its image: let the
`C¹` curve `γ` in the plane cover a closed curve on the torus, have nonzero velocity at the
parameter `θ₀`, and let the closed curve pass through the point under `γ θ₀` at no other
parameter up to multiples of `2π`.  Then near that point the image of the closed curve looks
like the real axis. -/
theorem planarAt_line_range_torusExp (hγ : ContDiff ℝ 1 γ)
    (hper : Function.Periodic (fun θ => torusExp (γ θ)) (2 * π)) {θ₀ : ℝ}
    (himm : deriv γ θ₀ ≠ 0)
    (h : ∀ s, torusExp (γ s) = torusExp (γ θ₀) → ∃ n : ℤ, s - θ₀ = n * (2 * π)) :
    PlanarAt (range fun θ => torusExp (γ θ)) (torusExp (γ θ₀)) {z | z.im = 0} := by
  obtain ⟨F, hF0, hF⟩ := exists_chart_torusExp (γ θ₀)
  obtain ⟨δ₀, hδ₀, hsrc⟩ := exists_forall_abs_lt_mem hγ.continuous F.open_source (τ := θ₀)
    (v := 0) (by simpa using hF0)
  rw [← hF]
  refine planarAt_line_of_strand F hF0 (hasStrictDerivAt_comp_const_add hγ θ₀)
    (by rw [add_zero]) himm (Eventually.of_forall fun t => ?_) fun δ hδ => ?_
  · rw [hF]
    exact mem_range_self _
  · have hΓ : Continuous fun θ => torusExp (γ θ) := continuous_torusExp.comp hγ.continuous
    have hP : ∀ s, torusExp (γ s) = torusExp (γ θ₀) →
        ∃ τ ∈ ({θ₀} : Finset ℝ), ∃ n : ℤ, s - τ = n * (2 * π) :=
      fun s hs => ⟨θ₀, by simp, h s hs⟩
    rw [hF]
    filter_upwards [eventually_exists_near_of_periodic_of_t2 hΓ Real.two_pi_pos hper _ hP hδ]
      with x hx hxK
    obtain ⟨τ, hτ, t, ht, hxt⟩ := hx hxK
    rw [Finset.mem_singleton] at hτ
    subst hτ
    exact ⟨t, ht, by rw [hF]; exact hxt⟩

/-- A double point of a closed curve on the torus is a crossing of its image: let the `C¹` curve
`γ` in the plane cover a closed curve on the torus which passes through the same point at the
parameters `θ₀` and `θ₁`, with independent velocities, and at no other parameter up to multiples
of `2π`.  Then a planar chart at that point carries the image of the closed curve to the cross,
and the closed curve near the parameter `θ₀` into the real axis. -/
theorem exists_chart_cross_range_torusExp (hγ : ContDiff ℝ 1 γ)
    (hper : Function.Periodic (fun θ => torusExp (γ θ)) (2 * π)) {θ₀ θ₁ : ℝ}
    (h1 : torusExp (γ θ₁) = torusExp (γ θ₀))
    (htrans : (deriv γ θ₀ * (starRingEnd ℂ) (deriv γ θ₁)).im ≠ 0)
    (h : ∀ s, torusExp (γ s) = torusExp (γ θ₀) →
      (∃ n : ℤ, s - θ₀ = n * (2 * π)) ∨ ∃ n : ℤ, s - θ₁ = n * (2 * π)) :
    ∃ e : OpenPartialHomeomorph (Circle × Circle) ℂ, torusExp (γ θ₀) ∈ e.source ∧
      e (torusExp (γ θ₀)) = 0 ∧
      e '' ((range fun θ => torusExp (γ θ)) ∩ e.source) = cross ∩ e.target ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), e (torusExp (γ (θ₀ + t))) = t := by
  obtain ⟨F, hF0, hF⟩ := exists_chart_torusExp (γ θ₀)
  have hβ : HasStrictDerivAt (fun t : ℝ => γ (θ₁ + t) + (γ θ₀ - γ θ₁)) (deriv γ θ₁) 0 :=
    (hasStrictDerivAt_comp_const_add hγ θ₁).add_const _
  have hΓ : Continuous fun θ => torusExp (γ θ) := continuous_torusExp.comp hγ.continuous
  have hP : ∀ s, torusExp (γ s) = torusExp (γ θ₀) →
      ∃ τ ∈ ({θ₀, θ₁} : Finset ℝ), ∃ n : ℤ, s - τ = n * (2 * π) := by
    intro s hs
    rcases h s hs with h | h
    · exact ⟨θ₀, by simp, h⟩
    · exact ⟨θ₁, by simp, h⟩
  obtain ⟨e, hpe, hpe0, hKe, hinv, -⟩ := exists_chart_cross_of_strands
    (K := range fun θ => torusExp (γ θ)) F hF0 (hasStrictDerivAt_comp_const_add hγ θ₀) hβ
    (by rw [add_zero]) (by rw [add_zero, add_sub_cancel]) htrans
    (Eventually.of_forall fun t => by rw [hF]; exact mem_range_self _)
    (Eventually.of_forall fun t => by
      rw [hF, torusExp_add_sub h1]
      exact mem_range_self _) fun δ hδ => by
    rw [hF]
    filter_upwards [eventually_exists_near_of_periodic_of_t2 hΓ Real.two_pi_pos hper _ hP hδ]
      with x hx hxK
    obtain ⟨τ, hτ, t, ht, hxt⟩ := hx hxK
    rw [Finset.mem_insert, Finset.mem_singleton] at hτ
    rcases hτ with rfl | rfl
    · exact ⟨t, ht, Or.inl (by rw [hF]; exact hxt)⟩
    · exact ⟨t, ht, Or.inr (by rw [hF, torusExp_add_sub h1]; exact hxt)⟩
  rw [hF] at hpe hpe0
  refine ⟨e, hpe, hpe0, hKe, ?_⟩
  filter_upwards [hinv] with t ht
  rw [← hF, ht]

/-- **Immersed loops on the torus.**  Let `γ` be a `C¹` curve in the plane with nowhere vanishing
derivative and with `γ (θ + 2π) = γ θ + 2π (a + b i)` for integers `a`, `b`, so that `γ` covers a
closed curve on the torus.  Suppose that two parameters with the same image on the torus that do
not differ by a multiple of `2π` have independent velocities, and that of three parameters with
the same image on the torus two differ by a multiple of `2π`.  Then the closed curve is a loop
`c` on the torus of class `(a, b)`, its image is a curve diagram, the crossings of which are the
double points of the loop, the loop takes distinct parameters to distinct points except at
crossings, and at each crossing it runs along the real axis of a planar chart in which its image
is the cross. -/
theorem exists_loop_of_lift (hγ : ContDiff ℝ 1 γ) {a b : ℤ}
    (hre : ∀ θ, (γ (θ + 2 * π)).re = (γ θ).re + a * (2 * π))
    (him : ∀ θ, (γ (θ + 2 * π)).im = (γ θ).im + b * (2 * π))
    (himm : ∀ θ, deriv γ θ ≠ 0)
    (htrans : ∀ s t, torusExp (γ s) = torusExp (γ t) → (∀ n : ℤ, s - t ≠ n * (2 * π)) →
      (deriv γ s * (starRingEnd ℂ) (deriv γ t)).im ≠ 0)
    (hdouble : ∀ r s t, torusExp (γ r) = torusExp (γ s) → torusExp (γ s) = torusExp (γ t) →
      (∃ n : ℤ, r - s = n * (2 * π)) ∨ (∃ n : ℤ, s - t = n * (2 * π)) ∨
        ∃ n : ℤ, r - t = n * (2 * π)) :
    ∃ c : C(Circle, Circle × Circle), (∀ θ, c (Circle.exp θ) = torusExp (γ θ)) ∧
      Torus.loopClass c = ![a, b] ∧ IsCurveDiagram ∅ (range c) ∧
      (∀ θ₀, IsCrossing ∅ (range c) (torusExp (γ θ₀)) ↔
        ∃ θ₁, torusExp (γ θ₁) = torusExp (γ θ₀) ∧ ∀ n : ℤ, θ₀ - θ₁ ≠ n * (2 * π)) ∧
      (∀ ζ ζ', c ζ = c ζ' → ζ = ζ' ∨ IsCrossing ∅ (range c) (c ζ)) ∧
      ∀ ζ, IsCrossing ∅ (range c) (c ζ) → ∃ e : OpenPartialHomeomorph (Circle × Circle) ℂ,
        c ζ ∈ e.source ∧ e (c ζ) = 0 ∧ e '' (range c ∩ e.source) = cross ∩ e.target ∧
        ∀ᶠ ξ in 𝓝 ζ, (e (c ξ)).im = 0 ∧ (c ξ = c ζ → ξ = ζ) := by
  have hΓ : Continuous fun θ => torusExp (γ θ) := continuous_torusExp.comp hγ.continuous
  have hper : Function.Periodic (fun θ => torusExp (γ θ)) (2 * π) := fun θ =>
    torusExp_eq_iff.2 ⟨a, b, hre θ, him θ⟩
  obtain ⟨c, hc⟩ := exists_loop_of_periodic hΓ hper
  have hrange : range c = range fun θ => torusExp (γ θ) := by
    ext x
    constructor
    · rintro ⟨ζ, rfl⟩
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective ζ
      exact ⟨θ, (hc θ).symm⟩
    · rintro ⟨θ, rfl⟩
      exact ⟨Circle.exp θ, hc θ⟩
  -- the local shape at the parameter `θ₀`, in the two cases
  have hcross : ∀ θ₀ θ₁, torusExp (γ θ₁) = torusExp (γ θ₀) → (∀ n : ℤ, θ₀ - θ₁ ≠ n * (2 * π)) →
      ∃ e : OpenPartialHomeomorph (Circle × Circle) ℂ, torusExp (γ θ₀) ∈ e.source ∧
        e (torusExp (γ θ₀)) = 0 ∧ e '' (range c ∩ e.source) = cross ∩ e.target ∧
        ∀ᶠ t in 𝓝 (0 : ℝ), e (torusExp (γ (θ₀ + t))) = t := by
    intro θ₀ θ₁ h1 hn
    rw [hrange]
    refine exists_chart_cross_range_torusExp hγ hper h1 (htrans θ₀ θ₁ h1.symm hn) fun s hs => ?_
    rcases hdouble s θ₀ θ₁ hs h1.symm with h | ⟨n, h⟩ | h
    · exact Or.inl h
    · exact absurd h (hn n)
    · exact Or.inr h
  have hline : ∀ θ₀, (¬ ∃ θ₁, torusExp (γ θ₁) = torusExp (γ θ₀) ∧
      ∀ n : ℤ, θ₀ - θ₁ ≠ n * (2 * π)) →
      PlanarAt (range c) (torusExp (γ θ₀)) {z | z.im = 0} := by
    intro θ₀ h
    rw [hrange]
    refine planarAt_line_range_torusExp hγ hper (himm θ₀) fun s hs => ?_
    by_contra hcon
    refine h ⟨s, hs, fun n hn => hcon ⟨-n, ?_⟩⟩
    rw [Int.cast_neg, neg_mul, ← hn]
    ring
  have hiff : ∀ θ₀, IsCrossing ∅ (range c) (torusExp (γ θ₀)) ↔
      ∃ θ₁, torusExp (γ θ₁) = torusExp (γ θ₀) ∧ ∀ n : ℤ, θ₀ - θ₁ ≠ n * (2 * π) := by
    intro θ₀
    constructor
    · intro hX
      by_contra hcon
      exact (hline θ₀ hcon).not_cross hX.2.2
    · rintro ⟨θ₁, h1, hn⟩
      obtain ⟨e, he, he0, hKe, -⟩ := hcross θ₀ θ₁ h1 hn
      exact ⟨⟨Circle.exp θ₀, hc θ₀⟩, notMem_empty _, e, he, he0, hKe⟩
  refine ⟨c, hc, ?_, ?_, hiff, ?_, ?_⟩
  · -- the class
    have h1 : Circle.degree (ContinuousMap.fst.comp c) = a :=
      Circle.degree_eq_of_lift (F := fun θ => (γ θ).re) (by fun_prop)
        (fun θ => by
          change _ = (c (Circle.exp θ)).1
          rw [hc]
          rfl) (hre 0)
    have h2 : Circle.degree (ContinuousMap.snd.comp c) = b :=
      Circle.degree_eq_of_lift (F := fun θ => (γ θ).im) (by fun_prop)
        (fun θ => by
          change _ = (c (Circle.exp θ)).2
          rw [hc]
          rfl) (him 0)
    unfold Torus.loopClass
    rw [h1, h2]
  · -- the image is a curve diagram
    refine ⟨isCompact_range c.continuous, ?_, fun p _ hp => absurd hp (notMem_empty p),
      by simp⟩
    rintro _ ⟨ζ, rfl⟩ -
    obtain ⟨θ₀, rfl⟩ := Circle.exp_surjective ζ
    rw [hc]
    by_cases h : ∃ θ₁, torusExp (γ θ₁) = torusExp (γ θ₀) ∧ ∀ n : ℤ, θ₀ - θ₁ ≠ n * (2 * π)
    · exact Or.inr ((hiff θ₀).2 h).2.2
    · exact Or.inl (hline θ₀ h)
  · -- distinct parameters, distinct points, except at crossings
    intro ζ ζ' h
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective ζ
    obtain ⟨θ', rfl⟩ := Circle.exp_surjective ζ'
    rw [hc, hc] at h
    by_cases hn : ∃ n : ℤ, θ - θ' = n * (2 * π)
    · obtain ⟨n, hn⟩ := hn
      exact Or.inl (Circle.exp_eq_exp.2 ⟨n, by linarith⟩)
    · refine Or.inr ?_
      rw [hc]
      exact (hiff θ).2 ⟨θ', h.symm, fun n hn' => hn ⟨n, hn'⟩⟩
  · -- the loop runs along an axis at a crossing
    intro ζ hX
    obtain ⟨θ₀, rfl⟩ := Circle.exp_surjective ζ
    rw [hc] at hX ⊢
    obtain ⟨θ₁, h1, hn⟩ := (hiff θ₀).1 hX
    obtain ⟨e, he, he0, hKe, hinv⟩ := hcross θ₀ θ₁ h1 hn
    refine ⟨e, he, he0, hKe, ?_⟩
    have h2 : ∀ᶠ θ in 𝓝 θ₀, (e (c (Circle.exp θ))).im = 0 ∧
        (c (Circle.exp θ) = torusExp (γ θ₀) → Circle.exp θ = Circle.exp θ₀) := by
      have ht : Tendsto (fun θ : ℝ => θ - θ₀) (𝓝 θ₀) (𝓝 0) :=
        (show Continuous fun θ : ℝ => θ - θ₀ by fun_prop).tendsto' θ₀ 0 (sub_self θ₀)
      filter_upwards [ht.eventually hinv] with θ hθ
      rw [hc]
      rw [add_sub_cancel] at hθ
      refine ⟨by rw [hθ, ofReal_im], fun h3 => ?_⟩
      rw [h3, he0] at hθ
      rw [sub_eq_zero.1 (ofReal_eq_zero.1 hθ.symm)]
    have hopen : IsOpenMap (Circle.exp : ℝ → Circle) :=
      Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap
    exact (eventually_map.2 h2).filter_mono (hopen.nhds_le θ₀)

/-- **Embedded loops on the torus.**  Let `γ` be a `C¹` curve in the plane with nowhere vanishing
derivative and with `γ (θ + 2π) = γ θ + 2π (a + b i)` for integers `a`, `b`, such that two
parameters with the same image on the torus differ by a multiple of `2π`.  Then `γ` covers an
injective loop `c` on the torus of class `(a, b)`, whose image is a curve diagram without
crossings. -/
theorem exists_loop_of_lift_injective (hγ : ContDiff ℝ 1 γ) {a b : ℤ}
    (hre : ∀ θ, (γ (θ + 2 * π)).re = (γ θ).re + a * (2 * π))
    (him : ∀ θ, (γ (θ + 2 * π)).im = (γ θ).im + b * (2 * π))
    (himm : ∀ θ, deriv γ θ ≠ 0)
    (hinj : ∀ s t, torusExp (γ s) = torusExp (γ t) → ∃ n : ℤ, s - t = n * (2 * π)) :
    ∃ c : C(Circle, Circle × Circle), (∀ θ, c (Circle.exp θ) = torusExp (γ θ)) ∧
      Torus.loopClass c = ![a, b] ∧ IsCurveDiagram ∅ (range c) ∧ Function.Injective c ∧
      ∀ x, ¬ IsCrossing ∅ (range c) x := by
  obtain ⟨c, hc, hclass, hC, hiff, -, -⟩ := exists_loop_of_lift hγ hre him himm
    (fun s t hst hn => by
      obtain ⟨n, h⟩ := hinj s t hst
      exact absurd h (hn n))
    (fun r s t hrs _ => Or.inl (hinj r s hrs))
  refine ⟨c, hc, hclass, hC, fun ζ ζ' h => ?_, fun x hx => ?_⟩
  · obtain ⟨θ, rfl⟩ := Circle.exp_surjective ζ
    obtain ⟨θ', rfl⟩ := Circle.exp_surjective ζ'
    rw [hc, hc] at h
    obtain ⟨n, hn⟩ := hinj θ θ' h
    exact Circle.exp_eq_exp.2 ⟨n, by linarith⟩
  · obtain ⟨ζ, rfl⟩ := hx.1
    obtain ⟨θ₀, rfl⟩ := Circle.exp_surjective ζ
    rw [hc] at hx
    obtain ⟨θ₁, h1, hn⟩ := (hiff θ₀).1 hx
    obtain ⟨n, h⟩ := hinj θ₀ θ₁ h1.symm
    exact hn n h

end Lift

end MarkedSurface
