/-
A function on the flat torus that is not square integrable, and the range of the pointwise
linearised Seiberg-Witten operator of the flat three-torus.
-/
import Canon.Lemmas.SeibergWitten.TorusLinearization
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Classes of functions on the flat torus that are not square integrable

On the flat torus `ℝᵈ / ℤᵈ`, `d ≥ 1`, the inverse of the representative in `[0, 1)` of the
first coordinate is not square integrable for the Haar measure.  So the pointwise linearised
Seiberg-Witten operator of the flat three-torus at constant values of the configuration, which
maps square integrable jets to square integrable triples, does not reach every class of
triples of functions.

* `Manifold.FlatTorus.exists_not_memLp_two_haar`: a function that is not square integrable.
* `SeibergWitten.exists_forall_not_ae_eq_torusSymbolCLM`: a triple of functions that is equal
  almost everywhere to the image of no square integrable jet.
-/

open scoped Manifold ContDiff
open Set Quaternion Manifold MeasureTheory

noncomputable section

namespace Manifold

namespace FlatTorus

/-- On the circle `ℝ / ℤ` the inverse of the representative in `[0, 1)` is not integrable for
the Haar measure of mass one. -/
theorem not_integrable_inv_equivIco :
    ¬ Integrable (fun θ : UnitAddCircle => ((AddCircle.equivIco 1 0 θ : ℝ))⁻¹)
      AddCircle.haarAddCircle := by
  intro h
  have hmeas : Measurable (fun θ : UnitAddCircle => ((AddCircle.equivIco 1 0 θ : ℝ))⁻¹) :=
    (measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 0).measurable).inv
  rw [← map_coe_restrict_Ico,
    integrable_map_measure hmeas.aestronglyMeasurable AddCircle.measurable_mk'.aemeasurable] at h
  have h2 : IntegrableOn (fun s : ℝ => s⁻¹) (Ico 0 1) := by
    refine (integrable_congr ?_).mp h
    refine (ae_restrict_iff' measurableSet_Ico).mpr (ae_of_all _ fun s hs => ?_)
    have hs' : s ∈ Ico (0 : ℝ) (0 + 1) := by rwa [zero_add]
    show ((AddCircle.equivIco 1 0 (s : UnitAddCircle) : ℝ))⁻¹ = s⁻¹
    rw [AddCircle.equivIco_coe_eq hs']
  have h3 : IntervalIntegrable (fun s : ℝ => s⁻¹) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact (h2.mono_set Ioo_subset_Ico_self).congr_set_ae Ioo_ae_eq_Ioc.symm
  rw [intervalIntegrable_inv_iff] at h3
  rcases h3 with h3 | h3
  · exact zero_ne_one h3
  · exact h3 (left_mem_uIcc)

/-- On the flat torus of positive dimension not every function is square integrable: the
inverse of the representative in `[0, 1)` of the first coordinate is not. -/
theorem exists_not_memLp_two_haar (d : ℕ) :
    ∃ f : FlatTorus (d + 1) → ℝ, ¬ MemLp f 2 (haar (d + 1)) := by
  refine ⟨fun q => ((AddCircle.equivIco 1 0 (q 0) : ℝ))⁻¹, fun h => ?_⟩
  have hmeas : Measurable (fun θ : UnitAddCircle => ((AddCircle.equivIco 1 0 θ : ℝ))⁻¹) :=
    (measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 0).measurable).inv
  have h1 : Integrable (fun q : FlatTorus (d + 1) => ((AddCircle.equivIco 1 0 (q 0) : ℝ))⁻¹)
      (haar (d + 1)) := h.integrable one_le_two
  have hmp : MeasurePreserving (Function.eval (0 : Fin (d + 1)))
      (Measure.pi fun _ : Fin (d + 1) => (AddCircle.haarAddCircle : Measure UnitAddCircle))
      AddCircle.haarAddCircle :=
    measurePreserving_eval (fun _ : Fin (d + 1) =>
      (AddCircle.haarAddCircle : Measure UnitAddCircle)) 0
  exact not_integrable_inv_equivIco ((hmp.integrable_comp hmeas.aestronglyMeasurable).mp h1)

end FlatTorus

end Manifold

namespace SeibergWitten

open Manifold.FlatTorus

/-- On the flat three-torus the pointwise linearised operator at constant values `ψ` and
`A₀ + i a` does not reach every class of functions from square integrable jets: some triple of
functions is equal almost everywhere to the image of no square integrable jet. -/
theorem exists_forall_not_ae_eq_torusSymbolCLM (ψ : ℍ[ℝ]) (a : Fin 3 → ℝ) :
    ∃ F : FlatTorus 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ,
      ∀ J : Lp ((ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) 2
        (frameVolume (torusFrame (d := 3))),
        ¬ (fun q => torusSymbolCLM ψ a (J q)) =ᵐ[frameVolume (torusFrame (d := 3))] F := by
  obtain ⟨f, hf⟩ := exists_not_memLp_two_haar 2
  refine ⟨fun q => (0, 0, f q), fun J h => hf ?_⟩
  have h1 : MemLp (fun q => torusSymbolCLM ψ a (J q)) 2 (frameVolume (torusFrame (d := 3))) :=
    (torusSymbolCLM ψ a).comp_memLp' (Lp.memLp J)
  have h2 : MemLp (fun q : FlatTorus 3 => ((0 : ℍ[ℝ]), (0 : Fin 3 → ℝ), f q)) 2
      (frameVolume (torusFrame (d := 3))) := (memLp_congr_ae h).mp h1
  have h3 := ((ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ℝ).comp
    (ContinuousLinearMap.snd ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ))).comp_memLp' h2
  rw [frameVolume_torusFrame_eq_haar] at h3
  exact h3

end SeibergWitten
