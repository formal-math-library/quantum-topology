import Canon.RepresentationTheory.Compact.GroupAlgebra
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.UrysohnsLemma

/-!
# Convolution of continuous functions on a compact group

Lemmas on `ContinuousMap.groupConvolution`: the pushforward formula, commutativity on a
commutative group, the convolution of multiplicative characters, the convolution of point
masses on a finite discrete group, and the absence of a unit on an infinite group.
-/

noncomputable section

namespace ContinuousMap

open MeasureTheory Measure Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- The convolution of `f₁` and `f₂` is the pushforward of `f₁ ⊗ f₂` under the multiplication
of the group, read with densities: integrating a test function `φ` against `f₁ * f₂` is
integrating `φ (g * h)` against `f₁ g * f₂ h`. -/
theorem integral_mul_groupConvolution [SecondCountableTopology G] (μ : Measure G)
    [μ.IsHaarMeasure] (φ f₁ f₂ : C(G, ℂ)) :
    ∫ x, φ x * groupConvolution μ f₁ f₂ x ∂μ =
      ∫ g, ∫ h, φ (g * h) * (f₁ g * f₂ h) ∂μ ∂μ := by
  have := isMulRightInvariant_of_isHaarMeasure μ
  simp only [groupConvolution_apply]
  simp_rw [← integral_const_mul]
  have hc : Continuous (Function.uncurry fun x g : G => φ x * (f₁ (x * g⁻¹) * f₂ g)) :=
    show Continuous fun p : G × G => φ p.1 * (f₁ (p.1 * p.2⁻¹) * f₂ p.2) by fun_prop
  rw [integral_integral_swap (integrable_of_continuous_of_compactSpace _ hc)]
  have hc' : Continuous (Function.uncurry fun g h : G => φ (g * h) * (f₁ g * f₂ h)) :=
    show Continuous fun p : G × G => φ (p.1 * p.2) * (f₁ p.1 * f₂ p.2) by fun_prop
  rw [integral_integral_swap (integrable_of_continuous_of_compactSpace _ hc')]
  congr 1
  funext h
  rw [← integral_mul_right_eq_self (fun x => φ x * (f₁ (x * h⁻¹) * f₂ h)) h]
  simp [mul_assoc]

/-- On a commutative compact group convolution is commutative. -/
theorem groupConvolution_comm {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsHaarMeasure] (f₁ f₂ : C(G, ℂ)) :
    groupConvolution μ f₁ f₂ = groupConvolution μ f₂ f₁ := by
  ext x
  rw [← integral_mul_inv_mul_eq_groupConvolution μ f₂ f₁ x, groupConvolution_apply]
  congr 1
  funext g
  rw [mul_comm x g⁻¹, mul_comm]

omit [CompactSpace G] in
/-- The integral of a multiplicative function `θ : G →* ℂ` against a left invariant measure
vanishes as soon as `θ` is not identically `1`. -/
theorem integral_monoidHom_eq_zero (μ : Measure G) [μ.IsMulLeftInvariant] (θ : G →* ℂ) {a : G}
    (ha : θ a ≠ 1) : ∫ g, θ g ∂μ = 0 := by
  have h : ∫ g, θ g ∂μ = θ a * ∫ g, θ g ∂μ := by
    rw [← integral_const_mul]
    conv_lhs => rw [← integral_mul_left_eq_self (fun g => θ g) a]
    simp
  have h' : (1 - θ a) * ∫ g, θ g ∂μ = 0 := by
    rw [sub_mul, one_mul, ← h, sub_self]
  rcases mul_eq_zero.1 h' with h0 | h0
  · exact absurd (sub_eq_zero.1 h0).symm ha
  · exact h0

/-- The convolution of two continuous multiplicative characters: `χ * ψ` is `χ` times the
integral of `χ⁻¹ ψ`. -/
theorem groupConvolution_monoidHom (μ : Measure G) [IsFiniteMeasure μ] (χ ψ : G →* ℂ)
    (hχ : Continuous χ) (hψ : Continuous ψ) :
    groupConvolution μ ⟨χ, hχ⟩ ⟨ψ, hψ⟩ = (∫ g, χ g⁻¹ * ψ g ∂μ) • (⟨χ, hχ⟩ : C(G, ℂ)) := by
  ext x
  simp only [groupConvolution_apply, ContinuousMap.coe_mk, ContinuousMap.smul_apply,
    smul_eq_mul, map_mul, mul_assoc]
  rw [integral_const_mul, mul_comm]

/-- Two distinct continuous multiplicative characters of a compact group have convolution
`0`. -/
theorem groupConvolution_monoidHom_of_ne (μ : Measure G) [μ.IsHaarMeasure] (χ ψ : G →* ℂ)
    (hχ : Continuous χ) (hψ : Continuous ψ) {a : G} (ha : χ a ≠ ψ a) :
    groupConvolution μ ⟨χ, hχ⟩ ⟨ψ, hψ⟩ = 0 := by
  have hinv : ∀ g, χ g⁻¹ * χ g = 1 := fun g => by rw [← map_mul, inv_mul_cancel, map_one]
  let θ : G →* ℂ :=
    { toFun := fun g => χ g⁻¹ * ψ g
      map_one' := by simp
      map_mul' := fun g h => by
        simp only [mul_inv_rev, map_mul]
        ring }
  have hθ : θ a ≠ 1 := by
    intro h
    apply ha
    have h1 : χ a * (χ a⁻¹ * ψ a) = χ a := by
      rw [show χ a⁻¹ * ψ a = θ a from rfl, h, mul_one]
    rw [← h1, ← mul_assoc, mul_comm (χ a), hinv, one_mul]
  rw [groupConvolution_monoidHom, show (∫ g, χ g⁻¹ * ψ g ∂μ) = ∫ g, θ g ∂μ from rfl,
    integral_monoidHom_eq_zero μ θ hθ, zero_smul]

/-- The convolution of a continuous multiplicative character with itself is the character
times the total mass. -/
theorem groupConvolution_monoidHom_self (μ : Measure G) [IsFiniteMeasure μ] (χ : G →* ℂ)
    (hχ : Continuous χ) :
    groupConvolution μ ⟨χ, hχ⟩ ⟨χ, hχ⟩ = (μ.real Set.univ : ℂ) • (⟨χ, hχ⟩ : C(G, ℂ)) := by
  have hinv : ∀ g, χ g⁻¹ * χ g = 1 := fun g => by rw [← map_mul, inv_mul_cancel, map_one]
  rw [groupConvolution_monoidHom]
  simp_rw [hinv]
  rw [integral_const, Complex.real_smul, mul_one]

/-- On an infinite compact Hausdorff second countable group no continuous function is a left
unit for convolution: a unit would be a density of the point mass at `1`, and points have
measure zero. -/
theorem not_exists_groupConvolution_left_unit [T2Space G] [SecondCountableTopology G]
    [Infinite G] (μ : Measure G) [μ.IsHaarMeasure] :
    ¬ ∃ e : C(G, ℂ), ∀ f : C(G, ℂ), groupConvolution μ e f = f := by
  rintro ⟨e, he⟩
  have hne : (𝓝[≠] (1 : G)).NeBot := by
    rw [Filter.neBot_iff]
    intro h
    have hopen : IsOpen ({1} : Set G) := (isOpen_singleton_iff_punctured_nhds 1).2 h
    have := discreteTopology_of_isOpen_singleton_one hopen
    have : Finite G := finite_of_compact_of_discrete
    exact not_finite G
  have hzero : μ {1} = 0 := measure_singleton 1
  have hpos : (0 : ENNReal) < ENNReal.ofReal (1 / (‖e‖ + 1)) := by
    rw [ENNReal.ofReal_pos]
    positivity
  obtain ⟨U, hU, hUo, hμU⟩ := Set.exists_isOpen_lt_of_lt ({1} : Set G) _ (hzero ▸ hpos)
  obtain ⟨f, hf0, hf1, hf01⟩ := exists_continuous_zero_one_of_isClosed hUo.isClosed_compl
    (isClosed_singleton (x := (1 : G)))
    (Set.disjoint_singleton_right.2 fun h => h (hU rfl))
  let fc : C(G, ℂ) := ⟨fun x => (f x : ℂ), by fun_prop⟩
  have h1 : groupConvolution μ e fc 1 = 1 := by
    rw [he fc]
    show ((f 1 : ℝ) : ℂ) = 1
    rw [hf1 rfl]
    simp
  have hbound : ‖groupConvolution μ e fc 1‖ ≤ ‖e‖ * μ.real U := by
    rw [groupConvolution_apply]
    have hle : ∀ g : G, ‖e (1 * g⁻¹) * fc g‖ ≤ U.indicator (fun _ => ‖e‖) g := by
      intro g
      by_cases hg : g ∈ U
      · rw [Set.indicator_of_mem hg, norm_mul]
        have h2 : ‖fc g‖ ≤ 1 := by
          show ‖((f g : ℝ) : ℂ)‖ ≤ 1
          rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
          exact ⟨by linarith [(hf01 g).1], (hf01 g).2⟩
        calc ‖e (1 * g⁻¹)‖ * ‖fc g‖ ≤ ‖e‖ * 1 :=
              mul_le_mul (e.norm_coe_le_norm _) h2 (norm_nonneg _) (norm_nonneg _)
          _ = ‖e‖ := mul_one _
      · rw [Set.indicator_of_notMem hg]
        have h2 : fc g = 0 := by
          show ((f g : ℝ) : ℂ) = 0
          rw [hf0 hg]
          simp
        rw [h2, mul_zero, norm_zero]
    have hint : Integrable (U.indicator fun _ : G => ‖e‖) μ :=
      (integrable_const _).indicator hUo.measurableSet
    refine (norm_integral_le_of_norm_le hint (Filter.Eventually.of_forall hle)).trans ?_
    rw [integral_indicator_const _ hUo.measurableSet, smul_eq_mul, mul_comm]
  have hlt : μ.real U < 1 / (‖e‖ + 1) := by
    rw [measureReal_def]
    exact (ENNReal.toReal_lt_of_lt_ofReal hμU)
  have hfin : ‖e‖ * μ.real U < 1 := by
    have h3 : ‖e‖ * μ.real U ≤ ‖e‖ * (1 / (‖e‖ + 1)) :=
      mul_le_mul_of_nonneg_left hlt.le (norm_nonneg _)
    have h4 : ‖e‖ * (1 / (‖e‖ + 1)) < 1 := by
      rw [mul_one_div, div_lt_one (by positivity)]
      linarith
    linarith
  rw [h1, norm_one] at hbound
  linarith

section Finite

variable [Finite G] [DiscreteTopology G]

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- The counting measure of a finite discrete group is a Haar measure. -/
theorem isHaarMeasure_count : (Measure.count : Measure G).IsHaarMeasure where
  lt_top_of_isCompact _ _ := measure_lt_top _ _
  open_pos _ _ hU := Measure.count_ne_zero_iff.2 hU

/-- The convolution of the point masses at `a` and at `b` of a finite discrete group is the
point mass at `a * b`, times the measure of a point. -/
theorem groupConvolution_single_single [DecidableEq G] (μ : Measure G) [μ.IsHaarMeasure]
    (a b : G) :
    groupConvolution μ (equivFnOfDiscrete.symm (Pi.single a 1))
        (equivFnOfDiscrete.symm (Pi.single b 1)) =
      (μ.real {1} : ℂ) • equivFnOfDiscrete.symm (Pi.single (a * b) 1) := by
  cases nonempty_fintype G
  ext x
  have hint : Integrable (fun g : G => (equivFnOfDiscrete.symm (Pi.single a 1) : C(G, ℂ))
      (x * g⁻¹) * (equivFnOfDiscrete.symm (Pi.single b 1) : C(G, ℂ)) g) μ :=
    integrable_of_continuous_of_compactSpace μ (by fun_prop)
  rw [groupConvolution_apply, integral_fintype hint,
    Finset.sum_eq_single b (fun g _ hg => by simp [equivFnOfDiscrete, Pi.single_apply, hg])
      (by simp)]
  have hb : μ.real {b} = μ.real {1} := by
    rw [measureReal_def, measureReal_def, haar_singleton]
  by_cases hx : x = a * b
  · subst hx
    simp [equivFnOfDiscrete, hb]
  · have hx' : ¬ x * b⁻¹ = a := fun h => hx (by rw [← h, inv_mul_cancel_right])
    simp [equivFnOfDiscrete, hx, hx']

/-- Convolution with the point mass at `a` on the left translates the function: the value at
`x` is the value at `a⁻¹ * x`, times the measure of a point. -/
theorem groupConvolution_single_left [DecidableEq G] (μ : Measure G) [μ.IsHaarMeasure] (a : G)
    (f : C(G, ℂ)) (x : G) :
    groupConvolution μ (equivFnOfDiscrete.symm (Pi.single a 1)) f x =
      (μ.real {1} : ℂ) * f (a⁻¹ * x) := by
  cases nonempty_fintype G
  have hint : Integrable (fun g : G => (equivFnOfDiscrete.symm (Pi.single a 1) : C(G, ℂ))
      (x * g⁻¹) * f g) μ :=
    integrable_of_continuous_of_compactSpace μ (by fun_prop)
  have hne : ∀ g : G, g ≠ a⁻¹ * x → x * g⁻¹ ≠ a := fun g hg h =>
    hg (by rw [← h, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one])
  rw [groupConvolution_apply, integral_fintype hint,
    Finset.sum_eq_single (a⁻¹ * x)
      (fun g _ hg => by simp [equivFnOfDiscrete, hne g hg]) (by simp)]
  have hb : μ.real {a⁻¹ * x} = μ.real {1} := by
    rw [measureReal_def, measureReal_def, haar_singleton]
  simp [equivFnOfDiscrete, hb]

/-- Convolution with the point mass at `b` on the right translates the function: the value at
`x` is the value at `x * b⁻¹`, times the measure of a point. -/
theorem groupConvolution_single_right [DecidableEq G] (μ : Measure G) [μ.IsHaarMeasure] (b : G)
    (f : C(G, ℂ)) (x : G) :
    groupConvolution μ f (equivFnOfDiscrete.symm (Pi.single b 1)) x =
      (μ.real {1} : ℂ) * f (x * b⁻¹) := by
  cases nonempty_fintype G
  have hint : Integrable (fun g : G => f (x * g⁻¹) *
      (equivFnOfDiscrete.symm (Pi.single b 1) : C(G, ℂ)) g) μ :=
    integrable_of_continuous_of_compactSpace μ (by fun_prop)
  rw [groupConvolution_apply, integral_fintype hint,
    Finset.sum_eq_single b (fun g _ hg => by simp [equivFnOfDiscrete, hg])
      (by simp)]
  have hb : μ.real {b} = μ.real {1} := by
    rw [measureReal_def, measureReal_def, haar_singleton]
  simp [equivFnOfDiscrete, hb]

end Finite

end ContinuousMap

end
