/-
Functions in L² which separate two measure-preserving maps.
-/
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Telling measure-preserving maps apart on L²

If two measure-preserving maps carry no common point into a set of finite non-zero measure, then
the indicator of the set has different pull-backs along them.
-/

open MeasureTheory

namespace MeasureTheory

/-- Two measure-preserving maps that carry no common point into a set of finite non-zero measure
pull some function of `L²` back to different functions. -/
theorem exists_Lp_comp_not_ae_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {M N : α → β} (hM : MeasurePreserving M μ ν)
    (hN : MeasurePreserving N μ ν) {B : Set β} (hB : MeasurableSet B) (h0 : ν B ≠ 0)
    (ht : ν B ≠ ⊤) (h : ∀ a, M a ∈ B → N a ∉ B) :
    ∃ f : Lp ℂ 2 ν, ¬ (fun a => f (M a)) =ᵐ[μ] fun a => f (N a) := by
  refine ⟨indicatorConstLp 2 hB ht (1 : ℂ), fun he => h0 ?_⟩
  have hf : (indicatorConstLp 2 hB ht (1 : ℂ) : β → ℂ) =ᵐ[ν] B.indicator fun _ => (1 : ℂ) :=
    indicatorConstLp_coeFn
  have hne : ∀ᵐ a ∂μ, a ∉ M ⁻¹' B := by
    filter_upwards [he, hM.quasiMeasurePreserving.ae_eq_comp hf,
      hN.quasiMeasurePreserving.ae_eq_comp hf] with a h1 h2 h3 ha
    simp only [Function.comp_apply] at h2 h3
    rw [h2, h3, Set.indicator_of_mem (Set.mem_preimage.1 ha),
      Set.indicator_of_notMem (h a ha)] at h1
    exact one_ne_zero h1
  rw [← hM.measure_preimage hB.nullMeasurableSet]
  exact measure_eq_zero_iff_ae_notMem.2 hne

/-- A box of unit side in `ℝ^ι` has measure one. -/
theorem volume_Icc_add_one {ι : Type*} [Fintype ι] (lo : ι → ℝ) :
    volume (Set.Icc lo fun i => lo i + 1) = 1 := by
  simp [Real.volume_Icc_pi]

end MeasureTheory
