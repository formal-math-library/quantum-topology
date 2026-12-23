import Canon.MeasureTheory.VectorMeasure.FiberIntegral

open MeasureTheory

namespace MeasureTheory

variable {M N P : Type*} [MeasurableSpace M] [MeasurableSpace N] [MeasurableSpace P]

/-- The pairing formula on indicator test functions: `⟨∫_f u, 1_s⟩ = ∫_{f⁻¹ s} u dμ`. -/
theorem fiberIntegral_apply {f : M → N} (hf : Measurable f) (μ : Measure M) (u : M →₁[μ] ℝ)
    {s : Set N} (hs : MeasurableSet s) :
    fiberIntegral f μ u s = ∫ x in f ⁻¹' s, u x ∂μ := by
  rw [fiberIntegral, VectorMeasure.map_apply _ hf hs,
    withDensityᵥ_apply (L1.integrable_coeFn u) (hf hs)]

/-- Integration along the fibres is functorial: `∫_{g ∘ f} u = g_* (∫_f u)`. -/
theorem fiberIntegral_comp {f : M → N} {g : N → P} (hf : Measurable f) (hg : Measurable g)
    (μ : Measure M) (u : M →₁[μ] ℝ) :
    fiberIntegral (g ∘ f) μ u = (fiberIntegral f μ u).map g := by
  ext s hs
  rw [fiberIntegral_apply (hg.comp hf) _ _ hs, VectorMeasure.map_apply _ hg hs,
    fiberIntegral_apply hf _ _ (hg hs), Set.preimage_comp]

/-- Integrating the constant density `1` along `Prod.fst : Fin 2 × Fin 2 → Fin 2` (counting
measure) gives mass `2` at `0`, the two points of the fibre over `0`. -/
theorem fiberIntegral_fst_fin_two :
    fiberIntegral (Prod.fst : Fin 2 × Fin 2 → Fin 2) Measure.count
      ((Integrable.of_finite (f := fun _ ↦ (1 : ℝ))).toL1 _) {0} = 2 := by
  rw [fiberIntegral_apply measurable_fst _ _ (MeasurableSet.singleton 0),
    setIntegral_congr_ae MeasurableSet.of_discrete
      ((Integrable.coeFn_toL1 _).mono fun x hx _ ↦ hx), setIntegral_const]
  have : (Prod.fst ⁻¹' {(0 : Fin 2)} : Set (Fin 2 × Fin 2)) =
      ↑({(0, 0), (0, 1)} : Finset (Fin 2 × Fin 2)) := by
    ext ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> simp only [Set.mem_preimage, Set.mem_singleton_iff,
      Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Prod.mk.injEq] <;> decide
  rw [this, Measure.real, Measure.count_apply_finset, smul_eq_mul, mul_one]
  rfl

end MeasureTheory
