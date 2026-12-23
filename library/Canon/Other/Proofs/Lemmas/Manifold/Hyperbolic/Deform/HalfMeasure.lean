import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.Forms

/-!
# The invariant measure in coordinates

The measure `dx dy dt / t³` on the upper half-space, as a measure on the coordinate space, and the
ways integrability and square integrability for it compare with those for Lebesgue measure.

## Main results

* `Canon.halfMeasure`
* `Canon.integral_halfMeasure`
* `Canon.EquivariantForm.integrable_of_memLp_halfMeasure`
-/

noncomputable section

open Set Topology MeasureTheory
open scoped ContDiff

namespace Canon

open EquivariantForm

/-- The measure `dx dy dt / t³` on the upper half-space, in coordinates. -/
def halfMeasure : Measure Space :=
  (volume.restrict upperHalf).withDensity fun v => ENNReal.ofReal (v 2 ^ 3)⁻¹

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The upper half-space is open. -/
theorem isOpen_upperHalf : IsOpen upperHalf :=
  isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous

/-- Almost every point lies in the upper half-space. -/
theorem EquivariantForm.ae_mem_upperHalf : ∀ᵐ v ∂halfMeasure, v ∈ upperHalf :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem isOpen_upperHalf.measurableSet)

/-- A product with a function that is continuous on the upper half-space and supported there. -/
theorem continuous_of_tsupport_subset_upperHalf {E : Type*} [NormedAddCommGroup E]
    {f : Space → E} (hf : ContinuousOn f upperHalf)
    (hs : tsupport f ⊆ upperHalf) : Continuous f :=
  continuous_of_tsupport fun _ hv => hf.continuousAt (isOpen_upperHalf.mem_nhds (hs hv))

/-- A function smooth on the upper half-space and supported there is smooth. -/
theorem contDiff_of_tsupport_subset_upperHalf {n : WithTop ℕ∞} {f : Space → E}
    (hf : ContDiffOn ℝ n f upperHalf) (hs : tsupport f ⊆ upperHalf) : ContDiff ℝ n f :=
  contDiff_iff_contDiffAt.2 fun v => by
    by_cases hv : v ∈ tsupport f
    · exact hf.contDiffAt (isOpen_upperHalf.mem_nhds (hs hv))
    · exact (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.1 hv)

/-- An integral for `halfMeasure` is one for Lebesgue measure with weight `t⁻³`. -/
theorem integral_halfMeasure {h : Space → E} (hh : ∀ v ∉ upperHalf, h v = 0) :
    ∫ v, h v ∂halfMeasure = ∫ v, (v 2 ^ 3)⁻¹ • h v := by
  have hm : Measurable fun v : Space => ENNReal.ofReal (v 2 ^ 3)⁻¹ := by fun_prop
  rw [halfMeasure, integral_withDensity_eq_integral_toReal_smul hm
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  rw [setIntegral_congr_fun isOpen_upperHalf.measurableSet fun v hv => by
      rw [ENNReal.toReal_ofReal (inv_nonneg.2 (pow_nonneg (le_of_lt hv) 3))],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => by rw [hh v hv, smul_zero]]

/-- Integrability for the invariant measure is integrability of the product with its density. -/
theorem integrable_halfMeasure_iff {f : Space → E} :
    Integrable f halfMeasure ↔ IntegrableOn (fun v => (v 2 ^ 3)⁻¹ • f v) upperHalf := by
  rw [halfMeasure, integrable_withDensity_iff_integrable_smul' (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integrable_congr ?_
  filter_upwards [ae_restrict_mem isOpen_upperHalf.measurableSet] with v (hv : 0 < v 2)
  rw [ENNReal.toReal_ofReal (by positivity)]

/-- A continuous function with compact support in the upper half-space is integrable. -/
theorem integrable_halfMeasure {h : Space → E} (hh : ContinuousOn h upperHalf)
    (hs : tsupport h ⊆ upperHalf) (hc : HasCompactSupport h) : Integrable h halfMeasure :=
  integrable_halfMeasure_iff.2 ((continuous_of_tsupport_subset_upperHalf
    ((((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousOn.pow 3).inv₀
      fun v hv => pow_ne_zero _ (ne_of_gt hv)).smul hh)
    ((closure_mono (Function.support_smul_subset_right _ _)).trans hs)
    ).integrable_of_hasCompactSupport hc.smul_left).integrableOn

namespace EquivariantForm

/-- On the upper half-space Lebesgue measure is absolutely continuous for `dx dy dt / t³`. -/
theorem restrict_absolutelyContinuous_halfMeasure :
    (volume : Measure Space).restrict upperHalf ≪ halfMeasure := by
  refine withDensity_absolutelyContinuous' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem isOpen_upperHalf.measurableSet] with w hw
  simp [pow_pos (show 0 < w 2 from hw)]

variable {K : Set Space} {f : Space → E}

/-- A compact part of the upper half-space has finite measure. -/
theorem halfMeasure_lt_top_of_isCompact (hK : IsCompact K) (hKU : K ⊆ upperHalf) :
    halfMeasure K < ⊤ := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (f := fun v : Space ↦ (v 2 ^ 3)⁻¹)
    ((by fun_prop : Continuous fun v : Space ↦ v 2 ^ 3).continuousOn.inv₀
      fun v hv ↦ pow_ne_zero _ (ne_of_gt (hKU hv)))
  rw [halfMeasure, withDensity_apply _ hK.measurableSet,
    Measure.restrict_restrict hK.measurableSet, inter_eq_left.2 hKU]
  refine lt_of_le_of_lt (setLIntegral_mono measurable_const fun v hv ↦
    ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hB v hv))) ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top

omit [NormedSpace ℝ E] in
/-- On a compact part of the upper half-space square integrability does not see the density. -/
theorem memLp_volume_of_memLp_halfMeasure (hK : IsCompact K) (hKU : K ⊆ upperHalf)
    (hf : MemLp f 2 halfMeasure) (hf0 : ∀ y ∉ K, f y = 0) : MemLp f 2 volume := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (f := fun v : Space ↦ v 2) (by fun_prop)
  have hρ : Measurable fun v : Space ↦ ENNReal.ofReal (v 2 ^ 3)⁻¹ := by fun_prop
  have hle : volume.restrict K ≤ ENNReal.ofReal (M ^ 3) • halfMeasure := by
    refine Measure.le_iff.2 fun s hs ↦ ?_
    rw [Measure.smul_apply, halfMeasure, withDensity_apply _ hs, Measure.restrict_restrict hs,
      Measure.restrict_apply hs, smul_eq_mul, ← lintegral_const_mul _ hρ, ← setLIntegral_one]
    refine (setLIntegral_mono (hρ.const_mul _) fun v hv ↦ ?_).trans
      (lintegral_mono_set (inter_subset_inter_right s hKU))
    have hv0 : 0 < v 2 := hKU hv.2
    have hvM : v 2 ≤ M := (le_abs_self _).trans (hM v hv.2)
    have hM0 : 0 ≤ M := hv0.le.trans hvM
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← div_eq_mul_inv, one_le_div (by positivity)]
    exact pow_le_pow_left₀ hv0.le hvM 3
  have h := (memLp_indicator_iff_restrict hK.measurableSet).2
    (hf.of_measure_le_smul ENNReal.ofReal_ne_top hle)
  rwa [indicator_eq_self.2 fun y hy ↦ by_contra fun h ↦ hy (hf0 y h)] at h

omit [NormedSpace ℝ E] in
/-- A square integrable function that vanishes off a compact part of the upper half-space is
integrable for Lebesgue measure. -/
theorem integrable_of_memLp_halfMeasure (hK : IsCompact K) (hKU : K ⊆ upperHalf)
    (hf : MemLp f 2 halfMeasure) (hf0 : ∀ y ∉ K, f y = 0) : Integrable f := by
  have : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  exact IntegrableOn.integrable_of_forall_notMem_eq_zero
    (((memLp_volume_of_memLp_halfMeasure hK hKU hf hf0).restrict K).integrable one_le_two) hf0

end EquivariantForm

end Canon

end
