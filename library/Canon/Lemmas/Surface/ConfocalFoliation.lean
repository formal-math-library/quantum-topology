/-
The confocal ellipses and hyperbolas as a transverse pair of measured foliations.
-/
import Canon.Surface.MeasuredFoliationPair
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# Confocal ellipses and hyperbolas

The branches of the inverse of the cosine are the natural coordinates of a transverse pair of
measured foliations of the plane with the marked points `1` and `-1`.  The leaves are the ellipses
and the hyperbolas with these foci, and both foci have one prong.
-/

open Set Filter Complex
open scoped Topology

namespace Surface.Confocal

/-- The cosine is a function of the square, with a simple zero of `C - 1` at the origin. -/
theorem exists_cos_sqrt :
    ∃ C : ℂ → ℂ, (∀ t, C (t ^ 2) = cos t) ∧ HasStrictDerivAt C (-1 / 2) 0 := by
  let c : ℕ → ℂ := fun n => (-1) ^ n / (2 * n).factorial
  let p := FormalMultilinearSeries.ofScalars ℂ c
  have hr : (1 : NNReal) ≤ p.radius := p.le_radius_of_bound 1 fun n => by
    rw [FormalMultilinearSeries.ofScalars_norm, NNReal.coe_one, one_pow, mul_one, norm_div,
      norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast]
    exact div_le_one_of_le₀ (Nat.one_le_cast.2 (Nat.factorial_pos _)) (Nat.cast_nonneg _)
  have hp := p.hasFPowerSeriesOnBall (lt_of_lt_of_le (by simp) hr)
  refine ⟨p.sum, fun t => ?_, ?_⟩
  · rw [← (hasSum_cos t).tsum_eq]
    refine tsum_congr fun n => ?_
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, ← pow_mul]
    ring
  · have := hp.hasFPowerSeriesAt.hasStrictDerivAt
    rw [FormalMultilinearSeries.ofScalars_apply_eq] at this
    simpa [c] using this

/-- Functions with the same cosine differ by a sign and a constant near a point where the cosine is
not critical. -/
theorem exists_eq_of_cos {X : Type*} [TopologicalSpace X] {x : X} {f g : X → ℂ}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) (h : ∀ᶠ w in 𝓝 x, cos (f w) = cos (g w))
    (hx : cos (f x) ^ 2 ≠ 1) :
    ∃ (σ : ℤˣ) (c : ℂ), ∀ᶠ w in 𝓝 x, g w = ((σ : ℤ) : ℂ) * f w + c := by
  obtain ⟨σ, c, hc, hv⟩ : ∃ (σ : ℤˣ) (c : ℂ), g x = ((σ : ℤ) : ℂ) * f x + c ∧
      ∀ z, cos (((σ : ℤ) : ℂ) * z + c) = cos z := by
    obtain ⟨k, hk | hk⟩ := cos_eq_cos_iff.1 h.self_of_nhds
    · refine ⟨1, 2 * k * Real.pi, by rw [hk]; push_cast; ring, fun z => ?_⟩
      simpa [mul_comm, mul_left_comm, mul_assoc] using cos_add_int_mul_two_pi z k
    · refine ⟨-1, 2 * k * Real.pi, by rw [hk]; push_cast; ring, fun z => ?_⟩
      simpa [mul_comm, mul_left_comm, mul_assoc] using cos_add_int_mul_two_pi (-z) k
  refine ⟨σ, c, ?_⟩
  have hs : -sin (g x) ≠ 0 := fun h' => hx (by
    rw [h.self_of_nhds, cos_sq', neg_eq_zero.1 h']
    ring)
  have hL := ((hasStrictDerivAt_cos (g x)).hasStrictFDerivAt_equiv hs).eventually_left_inverse
  have hv' : Tendsto (fun w => ((σ : ℤ) : ℂ) * f w + c) (𝓝 x) (𝓝 (g x)) :=
    hc ▸ ((hf.const_mul _).add continuousAt_const).tendsto
  filter_upwards [h, hg.eventually hL, hv'.eventually hL] with w h₁ h₂ h₃
  rw [← h₂, ← h₁, ← hv (f w), h₃]

/-- The plane less the two foci. -/
abbrev Foci : Type := {z : ℂ // z ^ 2 ≠ 1}

theorem isOpenEmbedding_foci : Topology.IsOpenEmbedding (Subtype.val : Foci → ℂ) :=
  (isOpen_ne_fun (by fun_prop) continuous_const).isOpenEmbedding_subtypeVal

theorem eq_of_notMem_foci {q : ℂ} (h : q ∉ range (Subtype.val : Foci → ℂ)) : q = 1 ∨ q = -1 :=
  mul_self_eq_one_iff.1 (by_contra fun h' => h ⟨⟨q, by rwa [sq]⟩, rfl⟩)

/-- The pair of confocal ellipses and hyperbolas: its natural coordinates are the branches of the
inverse of the cosine. -/
def pair : TransverseMeasuredFoliations (Subtype.val : Foci → ℂ) where
  t2Space := inferInstance
  isOpenEmbedding := isOpenEmbedding_foci
  finite_punctures := (Set.toFinite {1, -1}).subset fun _ => eq_of_notMem_foci
  singular := ∅
  charts := {e | ∀ w ∈ e.source, cos (e w) = w}
  finite_singular := finite_empty
  disjoint_singular _ _ := disjoint_empty _
  exists_chart x _ := by
    obtain ⟨t, ht⟩ := cos_surjective (x : ℂ)
    have hs : -sin t ≠ 0 := fun h => x.2 (by
      rw [← ht, cos_sq', neg_eq_zero.1 h]
      ring)
    have hd := (hasStrictDerivAt_cos t).hasStrictFDerivAt_equiv hs
    have : Nonempty Foci := ⟨x⟩
    let c := hd.toOpenPartialHomeomorph cos
    refine ⟨(isOpenEmbedding_foci.toOpenPartialHomeomorph Subtype.val).trans c.symm, fun w hw =>
      c.right_inv hw.2, mem_univ _, ?_⟩
    show (x : ℂ) ∈ c.target
    rw [← ht]
    exact c.map_source hd.mem_toOpenPartialHomeomorph_source
  compatible e he e' he' x hx := by
    refine exists_eq_of_cos (e.continuousAt hx.1) (e'.continuousAt hx.2) ?_ ?_
    · filter_upwards [e.open_source.mem_nhds hx.1, e'.open_source.mem_nhds hx.2] with w h h'
      rw [he w h, he' w h']
    · rw [he x hx.1]
      exact x.2
  prongs q hq := by
    have hq : q = 1 ∨ q = -1 := eq_of_notMem_foci (by simpa using hq)
    have hq2 : q ^ 2 = 1 := by rcases hq with rfl | rfl <;> norm_num
    obtain ⟨d, hd⟩ : ∃ d : ℂ, ∀ z, cos (z + d) = q * cos z := by
      rcases hq with rfl | rfl
      · exact ⟨0, fun z => by simp⟩
      · exact ⟨Real.pi, fun z => by simpa using cos_add_pi z⟩
    have hq0 : q ≠ 0 := fun h => by simp [h] at hq2
    obtain ⟨C, hC, hC'⟩ := exists_cos_sqrt
    have hC₁ := hC'.hasStrictFDerivAt_equiv (by norm_num)
    let c := hC₁.toOpenPartialHomeomorph C
    have h0 : C 0 = 1 := by simpa using hC 0
    have hc0 : (0 : ℂ) ∈ c.source := hC₁.mem_toOpenPartialHomeomorph_source
    have hc1 : c.symm 1 = 0 := by
      rw [← h0]
      exact c.left_inv hc0
    let h := (Homeomorph.mulLeft₀ q hq0).toOpenPartialHomeomorph.trans c.symm
    refine ⟨1, h, le_rfl, by simp, ⟨mem_univ _, ?_⟩, ?_, fun e he x hx hxh => ?_⟩
    · show q * q ∈ c.target
      rw [← sq, hq2, ← h0]
      exact c.map_source hc0
    · show c.symm (q * q) = 0
      rw [← sq, hq2, hc1]
    have hs : ∀ w ∈ h.source, C (c.symm (q * w)) = q * w := fun w hw => c.right_inv hw.2
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (c.symm (q * x)) two_pos
    have hu0 : (2 : ℕ) * u ^ (2 - 1) ≠ 0 := fun h' => x.2 (by
      have hu' : u = 0 := by simpa using h'
      have h1 := hs x hxh
      rw [← hu, hu', zero_pow two_ne_zero, h0] at h1
      calc (x : ℂ) ^ 2 = (q * x) ^ 2 := by rw [mul_pow, hq2, one_mul]
        _ = 1 := by rw [← h1, one_pow])
    obtain ⟨r, hr, hr'⟩ : ∃ r : ℂ → ℂ, ContinuousAt r (c.symm (q * x)) ∧
        ∀ᶠ z in 𝓝 (c.symm (q * x)), r z ^ 2 = z := by
      have hd := (hasStrictDerivAt_pow 2 u).hasStrictFDerivAt_equiv hu0
      exact hu ▸ ⟨_, hd.localInverse_continuousAt, hd.eventually_right_inverse⟩
    have hx' : ContinuousAt (fun w : Foci => c.symm (q * w)) x :=
      ContinuousAt.comp (f := fun w : Foci => q * (w : ℂ)) (c.continuousAt_symm hxh.2) (by fun_prop)
    have hcos : ∀ᶠ w : Foci in 𝓝 x, cos (r (c.symm (q * w))) = q * w := by
      filter_upwards [hx'.eventually hr', continuous_subtype_val.continuousAt.eventually
        (h.open_source.mem_nhds hxh)] with w hw hw'
      rw [← hC, hw, hs w hw']
    have hcos' : ∀ᶠ w : Foci in 𝓝 x, cos (r (c.symm (q * w))) = cos (e w + d) := by
      filter_upwards [hcos, e.open_source.mem_nhds hx] with w hw hw'
      rw [hw, hd, he w hw']
    obtain ⟨σ, a, ha⟩ := exists_eq_of_cos
      (ContinuousAt.comp (f := fun w : Foci => c.symm (q * w)) hr hx')
      ((e.continuousAt hx).add continuousAt_const) hcos' (by
        rw [Function.comp_apply, hcos.self_of_nhds, mul_pow, hq2, one_mul]
        exact x.2)
    refine ⟨a - d, ?_⟩
    filter_upwards [ha, hx'.eventually hr'] with w hw hw'
    have hσ : ((σ : ℤ) : ℂ) ^ 2 = 1 := by rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
    have : e w - (a - d) = ((σ : ℤ) : ℂ) * r (c.symm (q * w)) := by
      change e w + d = ((σ : ℤ) : ℂ) * r (c.symm (q * w)) + a at hw
      linear_combination hw
    rw [this, mul_pow, hσ, one_mul, hw', pow_one]
    rfl

/-- The distances of `cos t` from the foci have the sum `2 cosh (im t)` and the difference
`2 cos (re t)`. -/
theorem norm_cos_foci (t : ℂ) : ‖cos t - 1‖ + ‖cos t + 1‖ = 2 * Real.cosh t.im ∧
    ‖cos t + 1‖ - ‖cos t - 1‖ = 2 * Real.cos t.re := by
  obtain ⟨a, b, rfl⟩ : ∃ a b : ℝ, t = 2 * (a + b * I) := ⟨t.re / 2, t.im / 2, by
    apply Complex.ext <;> simp <;> ring⟩
  have h₁ : cos (2 * (a + b * I)) - 1 = -2 * sin (a + b * I) ^ 2 := by
    rw [cos_two_mul, cos_sq']
    ring
  have h₂ : cos (2 * (a + b * I)) + 1 = 2 * cos (a + b * I) ^ 2 := by
    rw [cos_two_mul]
    ring
  have hs : ‖sin (a + b * I)‖ ^ 2 =
      (Real.sin a * Real.cosh b) ^ 2 + (Real.cos a * Real.sinh b) ^ 2 := by
    rw [sin_add_mul_I, Complex.sq_norm, normSq_apply]
    simp [← ofReal_sin, ← ofReal_cos, ← ofReal_sinh, ← ofReal_cosh]
    ring
  have hc : ‖cos (a + b * I)‖ ^ 2 =
      (Real.cos a * Real.cosh b) ^ 2 + (Real.sin a * Real.sinh b) ^ 2 := by
    rw [cos_add_mul_I, Complex.sq_norm, normSq_apply]
    simp [← ofReal_sin, ← ofReal_cos, ← ofReal_sinh, ← ofReal_cosh]
    ring
  have hi : (2 * (a + b * I)).im = 2 * b := by simp
  have hr : (2 * (a + b * I)).re = 2 * a := by simp
  rw [h₁, h₂, norm_mul, norm_mul, norm_neg, norm_pow, norm_pow, hs, hc, hi, hr, Real.cosh_two_mul,
    Real.cos_two_mul, Complex.norm_ofNat]
  have h₃ := Real.sin_sq_add_cos_sq a
  have h₄ := Real.cosh_sq b
  constructor
  · linear_combination (2 * Real.cosh b ^ 2 + 2 * Real.sinh b ^ 2) * h₃
  · linear_combination (2 * Real.cos a ^ 2 - 2 * Real.sin a ^ 2) * h₄ - 2 * h₃

end Surface.Confocal
