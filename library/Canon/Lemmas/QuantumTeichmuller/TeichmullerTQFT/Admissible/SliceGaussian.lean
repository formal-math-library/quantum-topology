/-
Gaussians are integrable against slice measures, and a slice of fewer forms from one of more.
-/
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.SliceMeasure
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Gaussians on slices

A slice measure integrates every Gaussian of the coordinates.  If one of the forms is left out,
the slice measure of the others is the given one times Lebesgue measure of the value of that form.

## Main results

* `QuantumTeichmuller.IsSliceMeasure.integrable_exp_neg`
* `QuantumTeichmuller.IsSliceMeasure.exists_forget`
-/

noncomputable section

open MeasureTheory Measure

namespace QuantumTeichmuller

variable {ι κ κ' : Type*} [Fintype ι] [Fintype κ] [Fintype κ']

/-- A slice measure integrates the Gaussians of the coordinates. -/
theorem IsSliceMeasure.integrable_exp_neg {f : (ι → ℝ) →ₗ[ℝ] κ → ℝ} {μ : Measure (ι → ℝ)}
    (hμ : IsSliceMeasure f μ) (hf : Function.Surjective f) {c : ℝ} (hc : 0 < c) :
    Integrable (fun x => Real.exp (-c * ∑ i, x i ^ 2)) μ := by
  have := hμ.sfinite
  obtain ⟨s, hs⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hf)
  have hv : Integrable (fun x : ι → ℝ => Real.exp (-(c / 2) * ∑ i, x i ^ 2)) volume := by
    have h := Integrable.fintype_prod (ι := ι) (𝕜 := ℝ) (μ := fun _ => (volume : Measure ℝ))
      (f := fun _ u => Real.exp (-(c / 2) * u ^ 2)) fun _ => integrable_exp_neg_mul_sq (half_pos hc)
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Finset.mul_sum, Real.exp_sum]
  have h1 := (hμ.measurePreserving s hs).integrable_comp_of_integrable hv
  obtain ⟨w, hw⟩ := h1.prod_left_ae.exists
  refine (hw.const_mul (Real.exp (c * ∑ i, s w i ^ 2))).mono'
    (by fun_prop : Continuous fun x : ι → ℝ => Real.exp (-c * ∑ i, x i ^ 2)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Function.comp_apply, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h2 : ∑ i, (x + s w) i ^ 2 ≤ 2 * ∑ i, x i ^ 2 + 2 * ∑ i, s w i ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Pi.add_apply]
    nlinarith [sq_nonneg (x i - s w i)]
  nlinarith

/-- Adding one value to given ones preserves Lebesgue measure. -/
theorem measurePreserving_appendValue (e : κ' ⊕ Fin 1 ≃ κ) :
    MeasurePreserving (fun p : ℝ × (κ' → ℝ) => fun k => Sum.elim p.2 (fun _ => p.1) (e.symm k))
      (volume.prod volume) volume := by
  have h1 : MeasurePreserving
      (fun p : ℝ × (κ' → ℝ) => (p.2, (MeasurableEquiv.funUnique (Fin 1) ℝ).symm p.1))
      (volume.prod volume) ((volume : Measure (κ' → ℝ)).prod (volume : Measure (Fin 1 → ℝ))) :=
    ((MeasurePreserving.id volume).prod (volume_preserving_funUnique (Fin 1) ℝ).symm).comp
      measurePreserving_swap
  have h2 : MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi fun _ : κ' ⊕ Fin 1 => ℝ).symm
      ((volume : Measure (κ' → ℝ)).prod (volume : Measure (Fin 1 → ℝ))) volume :=
    volume_measurePreserving_sumPiEquivProdPi_symm fun _ : κ' ⊕ Fin 1 => ℝ
  have h3 := volume_measurePreserving_piCongrLeft (fun _ : κ => ℝ) e
  convert h3.comp (h2.comp h1) using 1
  funext p k
  obtain ⟨k, rfl⟩ := e.surjective k
  rw [Function.comp_apply, MeasurableEquiv.piCongrLeft_apply_apply, Equiv.symm_apply_apply]
  rcases k with k | k <;> rfl

/-- **Leaving out a form.**  If `f` has one form more than `f'`, the slice measure of `f'` is that
of `f` times Lebesgue measure of the value of this form. -/
theorem IsSliceMeasure.exists_forget {f : (ι → ℝ) →ₗ[ℝ] κ → ℝ} {μ : Measure (ι → ℝ)}
    (hμ : IsSliceMeasure f μ) (hf : Function.Surjective f) {f' : (ι → ℝ) →ₗ[ℝ] κ' → ℝ}
    (e : κ' ⊕ Fin 1 ≃ κ) (he : ∀ x k, f' x k = f x (e (.inl k))) :
    ∃ v : ι → ℝ, f' v = 0 ∧ f v (e (.inr 0)) = 1 ∧
      IsSliceMeasure f' ((μ.prod (volume : Measure ℝ)).map fun p => p.1 + p.2 • v) := by
  have := hμ.sfinite
  obtain ⟨s, hs⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hf)
  have hsa : ∀ w, f (s w) = w := LinearMap.congr_fun hs
  let L : (ℝ × (κ' → ℝ)) →ₗ[ℝ] κ → ℝ :=
    { toFun := fun p k => Sum.elim p.2 (fun _ => p.1) (e.symm k)
      map_add' := fun p q => by
        funext k
        rcases h : e.symm k with k | k <;> simp [h]
      map_smul' := fun c p => by
        funext k
        rcases h : e.symm k with k | k <;> simp [h] }
  have hL : ∀ r w k, L (r, w) (e k) = Sum.elim w (fun _ => r) k := fun r w k => by
    change Sum.elim w (fun _ => r) (e.symm (e k)) = _
    rw [Equiv.symm_apply_apply]
  set v : ι → ℝ := s (L (1, 0)) with hv
  let s' : (κ' → ℝ) →ₗ[ℝ] ι → ℝ := s ∘ₗ L ∘ₗ LinearMap.inr ℝ ℝ (κ' → ℝ)
  have hv0 : f' v = 0 := by
    funext k
    rw [he, hv, hsa, hL]
    rfl
  have hs' : f' ∘ₗ s' = LinearMap.id := LinearMap.ext fun w => funext fun k => by
    change f' (s (L (0, w))) k = w k
    rw [he, hsa, hL]
    rfl
  have hq : Measurable fun p : (ι → ℝ) × ℝ => p.1 + p.2 • v := by fun_prop
  refine ⟨v, hv0, by rw [hv, hsa, hL]; rfl, IsSliceMeasure.of_section ?_ hs' ?_⟩
  · refine (ae_map_iff hq.aemeasurable (measurableSet_eq_fun
      f'.continuous_of_finiteDimensional.measurable measurable_const)).2 ?_
    filter_upwards [quasiMeasurePreserving_fst.ae hμ.ae_eq_zero] with p hp
    rw [map_add, map_smul, hv0, smul_zero, add_zero]
    funext k
    rw [he, hp]
    rfl
  · have hm : Measurable fun p : (ι → ℝ) × (κ' → ℝ) => p.1 + s' p.2 :=
      measurable_fst.add (s'.continuous_of_finiteDimensional.measurable.comp measurable_snd)
    have h1 : MeasurePreserving (Prod.map (fun p : (ι → ℝ) × ℝ => p.1 + p.2 • v) id)
        ((μ.prod volume).prod (volume : Measure (κ' → ℝ)))
        (((μ.prod volume).map fun p => p.1 + p.2 • v).prod volume) :=
      MeasurePreserving.prod ⟨hq, rfl⟩ (MeasurePreserving.id volume)
    have h2 := (hμ.measurePreserving s hs).comp (((MeasurePreserving.id μ).prod
      (measurePreserving_appendValue e)).comp
        (measurePreserving_prodAssoc μ (volume : Measure ℝ) (volume : Measure (κ' → ℝ))))
    refine ⟨hm, ?_⟩
    rw [← h1.map_eq, Measure.map_map hm h1.measurable, ← h2.map_eq]
    congr 1
    funext p
    obtain ⟨⟨o, r⟩, w⟩ := p
    change o + r • s (L (1, 0)) + s (L (0, w)) = o + s (L (r, w))
    rw [add_assoc, ← map_smul, ← map_smul, ← map_add, ← map_add]
    simp

end QuantumTeichmuller

end
