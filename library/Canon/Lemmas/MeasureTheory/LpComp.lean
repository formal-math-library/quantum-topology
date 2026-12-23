/-
Composition of functions in Lebesgue spaces with maps.
-/
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Composition in Lebesgue spaces

Composition with a measurable map is a continuous linear map of Lebesgue spaces if the map carries
the first measure to one which is at most a multiple of the second.

## Main definitions

* `MeasureTheory.IncreasesAtMost f μ ν C`: such maps, with the factor `C`.
* `MeasureTheory.IncreasesAtMost.compLp`, `MeasureTheory.IncreasesAtMost.compPair`: composition for
  functions and for pairs of square integrable functions.
-/

open scoped ENNReal NNReal

noncomputable section

namespace MeasureTheory

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
  {f : α → β} {C : ℝ≥0} {p : ℝ≥0∞}

/-- The measurable map `f` carries the measure `μ` to one which is at most `C` times `ν`. -/
structure IncreasesAtMost (f : α → β) (μ : Measure α) (ν : Measure β) (C : ℝ≥0) : Prop where
  measurable : Measurable f
  map_le : μ.map f ≤ (C : ℝ≥0∞) • ν

namespace IncreasesAtMost

variable (h : IncreasesAtMost f μ ν C)
include h

theorem quasiMeasurePreserving : Measure.QuasiMeasurePreserving f μ ν :=
  ⟨h.measurable, Measure.absolutelyContinuous_of_le_smul h.map_le⟩

variable {V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W]

private theorem eLpNorm_comp_le (g : Lp V p ν) :
    eLpNorm (g.1.compQuasiMeasurePreserving f h.quasiMeasurePreserving) p μ ≤
      (C : ℝ≥0∞) ^ (1 / p).toReal * eLpNorm g p ν := by
  rw [eLpNorm_congr_ae (g.1.coeFn_compQuasiMeasurePreserving h.quasiMeasurePreserving),
    ← eLpNorm_map_measure ((Lp.aestronglyMeasurable g).mono_ac h.quasiMeasurePreserving.2)
      h.measurable.aemeasurable]
  exact eLpNorm_le_of_measure_le_smul h.map_le

variable [NormedSpace ℝ V] [NormedSpace ℝ W] [Fact (1 ≤ p)]

variable (V) in
/-- **Composition of functions in a Lebesgue space** with the map. -/
def compLp : Lp V p ν →L[ℝ] Lp V p μ :=
  have hC : (C : ℝ≥0∞) ^ (1 / p).toReal ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.coe_ne_top
  LinearMap.mkContinuous
    { toFun g := ⟨g.1.compQuasiMeasurePreserving f h.quasiMeasurePreserving,
        Lp.mem_Lp_iff_eLpNorm_lt_top.2 ((h.eLpNorm_comp_le g).trans_lt
          (ENNReal.mul_lt_top hC.lt_top (Lp.eLpNorm_lt_top g)))⟩
      map_add' := by rintro ⟨⟨_⟩, _⟩ ⟨⟨_⟩, _⟩; rfl
      map_smul' c g := by rcases g with ⟨⟨_⟩, _⟩; rfl }
    ((C : ℝ≥0∞) ^ (1 / p).toReal).toReal fun g => by
      rw [Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top hC (Lp.eLpNorm_ne_top g)) (h.eLpNorm_comp_le g)

theorem coeFn_compLp (g : Lp V p ν) : h.compLp V g =ᵐ[μ] g ∘ f :=
  g.1.coeFn_compQuasiMeasurePreserving h.quasiMeasurePreserving

/-- Composition with two maps, one after the other. -/
theorem coeFn_compLp_compLp {γ : Type*} [MeasurableSpace γ] {ρ : Measure γ} {f' : β → γ} {C' : ℝ≥0}
    (h' : IncreasesAtMost f' ν ρ C') (g : Lp V p ρ) :
    h.compLp V (h'.compLp V g) =ᵐ[μ] fun x => g (f' (f x)) :=
  (h.coeFn_compLp _).trans (h.quasiMeasurePreserving.ae_eq_comp (h'.coeFn_compLp g))

variable (V W) in
/-- Composition of pairs of square integrable functions with the map. -/
def compPair : WithLp 2 (Lp V 2 ν × Lp W 2 ν) →L[ℝ] WithLp 2 (Lp V 2 μ × Lp W 2 μ) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap ∘L
    ((h.compLp V ∘L WithLp.fstL 2 ℝ _ _).prod (h.compLp W ∘L WithLp.sndL 2 ℝ _ _))

end IncreasesAtMost

end MeasureTheory
