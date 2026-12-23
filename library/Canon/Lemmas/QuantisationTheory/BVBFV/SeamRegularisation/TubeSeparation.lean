/-
Scaled averages next to a submersive point are taken over separated values.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.TubeAverage

/-!
# Values separated almost everywhere next to a submersive point

Let `f` map `N`-space to `k`-space with surjective derivative at a point, where `k` is at least two.
For points near it and small widths, almost no pair of vectors in the unit ball moves two points to
one value, since a finite average of an inverse power of the distance to every nearby value leaves
no mass to the value itself.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.exists_separatedPairAverage`
-/

open Set Filter Function MeasureTheory Metric
open scoped Topology ENNReal NNReal

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

variable {k N : ℕ}

/-- **Finite averages of an inverse power of the distance to each value leave no mass to a
value.** -/
theorem measure_preimage_eq_zero_of_lintegral_inv_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    [MeasurableSpace E] [MeasurableSingletonClass E] {G : α → E} (hG : Measurable G) {m : ℕ}
    (hm : m ≠ 0) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hb : ∀ c, ∫⁻ x, ENNReal.ofReal ((‖G x - c‖ ^ m)⁻¹) ∂μ ≤ M) (c : E) :
    μ (G ⁻¹' {c}) = 0 := by
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  have key : ∀ η : ℝ, 0 < η → μ (G ⁻¹' {c}) ≤ M * ENNReal.ofReal (η ^ m) := fun η hη => by
    have h1 : ENNReal.ofReal ((η ^ m)⁻¹) * μ (G ⁻¹' {c}) ≤ M := by
      refine le_trans ?_ (hb (c + η • e))
      rw [← setLIntegral_const]
      refine (lintegral_mono_ae ?_).trans (setLIntegral_le_lintegral _ _)
      filter_upwards [ae_restrict_mem (hG (measurableSet_singleton c))] with x hx
      rw [show G x = c from hx, sub_add_cancel_left, norm_neg, norm_smul, he, mul_one,
        Real.norm_of_nonneg hη.le]
    have h2 : ENNReal.ofReal (η ^ m) * ENNReal.ofReal ((η ^ m)⁻¹) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (pow_ne_zero m hη.ne'),
        ENNReal.ofReal_one]
    calc μ (G ⁻¹' {c})
        = ENNReal.ofReal (η ^ m) * (ENNReal.ofReal ((η ^ m)⁻¹) * μ (G ⁻¹' {c})) := by
          rw [← mul_assoc, h2, one_mul]
      _ ≤ ENNReal.ofReal (η ^ m) * M := mul_le_mul' le_rfl h1
      _ = _ := mul_comm _ _
  have hlim : Tendsto (fun n : ℕ => M * ENNReal.ofReal ((1 / ((n : ℝ) + 1)) ^ m)) atTop (𝓝 0) := by
    rw [← mul_zero M]
    refine ENNReal.Tendsto.const_mul ?_ (Or.inr hM)
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow m
    rw [zero_pow hm] at this
    simpa using ENNReal.tendsto_ofReal this
  exact nonpos_iff_eq_zero.1 (ge_of_tendsto' hlim fun n => key _ (by positivity))

/-- **Near a submersive point two moved points are almost nowhere one value, and the averages of
the inverse power of their distance are at most that of the width.** -/
theorem exists_separatedPairAverage (hk : 2 ≤ k)
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin k)}
    {f' : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin k)} {a : EuclideanSpace ℝ (Fin N)}
    (hf : HasStrictFDerivAt f f' a) (hfm : Measurable f) (hsurj : Surjective f') :
    ∃ W ∈ 𝓝 a, ∃ w₀ > (0 : ℝ), ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ W ×ˢ W, ∀ w ∈ Ioc 0 w₀,
      IntegrableOn (fun ξ => (‖f (y.1 + w • ξ.1) - f (y.2 + w • ξ.2)‖ ^ (k - 1))⁻¹)
          (ball (0 : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) 1)
          ((volume : Measure (EuclideanSpace ℝ (Fin N))).prod volume) ∧
      ∫ ξ in ball (0 : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) 1,
          (‖f (y.1 + w • ξ.1) - f (y.2 + w • ξ.2)‖ ^ (k - 1))⁻¹
            ∂((volume : Measure (EuclideanSpace ℝ (Fin N))).prod volume) ≤
        C * (w ^ (k - 1))⁻¹ ∧
      ∀ᵐ ξ ∂((volume : Measure (EuclideanSpace ℝ (Fin N))).prod volume).restrict
          (ball (0 : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) 1),
        f (y.1 + w • ξ.1) ≠ f (y.2 + w • ξ.2) := by
  obtain ⟨W₁, hW₁, w₁, hw₁, C₁, hC₁, hle₁⟩ := exists_scaledAverage_inv_le hf hfm hsurj
  obtain ⟨W₂, hW₂, w₂, hw₂, C₂, hC₂, hle₂⟩ := exists_scaledPairAverage_inv_le hf hfm hsurj
  refine ⟨W₁ ∩ W₂, inter_mem hW₁ hW₂, min w₁ w₂, lt_min hw₁ hw₂, C₂.toReal,
    ENNReal.toReal_nonneg, fun y hy w hw => ?_⟩
  set F : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ :=
    fun ξ => (‖f (y.1 + w • ξ.1) - f (y.2 + w • ξ.2)‖ ^ (k - 1))⁻¹
  have hFm : Measurable F :=
    (((hfm.comp (by fun_prop)).sub (hfm.comp (by fun_prop))).norm.pow_const _).inv
  have hF0 : ∀ ξ, 0 ≤ F ξ := fun ξ => by positivity
  have hfin := hle₂ y ⟨hy.1.2, hy.2.2⟩ w ⟨hw.1, hw.2.trans (min_le_right _ _)⟩
  refine ⟨⟨hFm.aestronglyMeasurable, ?_⟩, ?_, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hF0)]
    exact hfin.trans_lt (ENNReal.mul_lt_top hC₂.lt_top ENNReal.ofReal_lt_top)
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hF0) hFm.aestronglyMeasurable]
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top hC₂ ENNReal.ofReal_ne_top) hfin).trans_eq ?_
    have := hw.1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hsingle : ∀ c, (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 1))
      ((fun ξ => f (y.1 + w • ξ)) ⁻¹' {c}) = 0 :=
    measure_preimage_eq_zero_of_lintegral_inv_le (hfm.comp (by fun_prop)) (m := k - 1) (by omega)
      (ENNReal.mul_ne_top hC₁ ENNReal.ofReal_ne_top)
      fun c => hle₁ y.1 hy.1.1 w ⟨hw.1, hw.2.trans (min_le_left _ _)⟩ c
  rw [show (0 : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) = (0, 0) from rfl,
    ← ball_prod_same, ← Measure.prod_restrict, ae_iff]
  simp only [ne_eq, not_not]
  have hmeas : MeasurableSet {ξ : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) |
      f (y.1 + w • ξ.1) = f (y.2 + w • ξ.2)} :=
    measurableSet_eq_fun (hfm.comp (by fun_prop)) (hfm.comp (by fun_prop))
  rw [Measure.prod_apply_symm hmeas]
  exact lintegral_eq_zero_of_ae_eq_zero
    (Eventually.of_forall fun η => hsingle (f (y.2 + w • η)))

end QuantisationTheory.BVBFV.SeamRegularisation

end
