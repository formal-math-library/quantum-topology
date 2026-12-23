import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Group.LIntegral

/-!
# Averages over a period of a lattice

A measure invariant under the translations of a lattice integrates the average of a function over a
period to the mass of a period times the integral of the function, for any translation-invariant
measure to integrate by.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddLeftInvariant] [SFinite ν]

/-- A measure invariant under a lattice integrates the averages of a function over
the translates of a period to the mass of a period times the integral of the function. -/
theorem lintegral_setLIntegral_add {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E)
    {μ : Measure E} (hμ : ∀ i, μ.map (b i + ·) = μ) {k : E → ℝ≥0∞} (hk : Measurable k) :
    ∫⁻ z, (∫⁻ u in ZSpan.fundamentalDomain b, k (z + u) ∂ν) ∂μ =
      μ (ZSpan.fundamentalDomain b) * ∫⁻ v, k v ∂ν := by
  set L := Submodule.span ℤ (Set.range b)
  set Q := ZSpan.fundamentalDomain b
  have hinv : ∀ v ∈ L, μ.map (v + ·) = μ := by
    intro v hv
    rw [← Submodule.mem_toAddSubgroup, Submodule.span_int_eq_addSubgroupClosure] at hv
    induction hv using AddSubgroup.closure_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hμ i
    | zero => simp [Measure.map_id']
    | add x y _ _ hx hy =>
      conv_rhs => rw [← hx, ← hy]
      rw [Measure.map_map (measurable_const_add x) (measurable_const_add y)]
      simp only [Function.comp_def, add_assoc]
    | neg x _ hx =>
      conv_lhs => rw [← hx]
      rw [Measure.map_map (measurable_const_add _) (measurable_const_add x)]
      simp [Function.comp_def, Measure.map_id']
  have : VAddInvariantMeasure L E μ := ⟨fun c s hs => by
    conv_rhs => rw [← hinv c c.2]
    rw [Measure.map_apply (measurable_const_add _) hs]
    rfl⟩
  have : VAddInvariantMeasure L E ν := ⟨fun c s _ => by
    show ν ((fun x => (c : E) + x) ⁻¹' s) = ν s
    rw [measure_preimage_add]⟩
  have hm : ∀ c : E, Measurable fun z => ∫⁻ u in Q, k (c + z + u) ∂ν := fun c =>
    Measurable.lintegral_prod_right' (f := fun p : E × E => k (c + p.1 + p.2)) (by fun_prop)
  refine ((ZSpan.isAddFundamentalDomain b μ).lintegral_eq_tsum''
    fun z => ∫⁻ u in Q, k (z + u) ∂ν).trans ?_
  show ∑' c : L, ∫⁻ z in Q, (∫⁻ u in Q, k (c + z + u) ∂ν) ∂μ = _
  rw [← lintegral_tsum fun c : L => (hm c).aemeasurable]
  have h : ∀ z : E, ∑' c : L, ∫⁻ u in Q, k (c + z + u) ∂ν = ∫⁻ v, k v ∂ν := fun z => by
    rw [← lintegral_add_left_eq_self (μ := ν) k z,
      (ZSpan.isAddFundamentalDomain b ν).lintegral_eq_tsum'' (fun v => k (z + v))]
    refine tsum_congr fun c => lintegral_congr fun u => ?_
    congr 1
    show (c : E) + z + u = z + ((c : E) + u)
    abel
  simp only [h, setLIntegral_const, mul_comm]

end Canon

end
