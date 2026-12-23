/-
Linear coordinates on the parameters of the model curves.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Model.Curve
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The family of model curves over `ℂ^m`

The parameters of the model curves form a space of dimension `paramDim`, given linear coordinates.
In them the model curves are a family over all of `ℂ^m`, constant outside their domain, and the
hyperplanes are those on which a node is not smoothed.  The test points of the chart are
`CoverDiscs.testSet F (3 / 2)`.

## Main definitions

* `CoverDiscs.paramDim`, `CoverDiscs.paramEquiv`, `CoverDiscs.familyParam`,
  `CoverDiscs.curveFamily`.
* `CoverDiscs.smoothing`.
-/

open Set Metric Filter Topology Function

noncomputable section

namespace StableMappingClass.Moduli.CoverDiscs

variable {g n : ℕ} {C : StableNodalCurve g n} (F : CoverDiscs C)

/-- The number of parameters. -/
def paramDim : ℕ :=
  Module.finrank ℂ (Param F.crit C.nodes n)

/-- The coordinates of the parameters. -/
def paramEquiv : (Fin F.paramDim → ℂ) ≃L[ℂ] Param F.crit C.nodes n :=
  (Module.finBasis ℂ (Param F.crit C.nodes n)).equivFunL.symm

/-- The parameter of a point of `ℂ^m`, zero where there is no model curve. -/
def familyParam (a : Fin F.paramDim → ℂ) : Param F.crit C.nodes n :=
  if ‖F.paramEquiv a‖ < 1 / 8 then F.paramEquiv a else 0

/-- The parameter of a point is small enough for a model curve. -/
theorem norm_familyParam_lt (a : Fin F.paramDim → ℂ) : ‖F.familyParam a‖ < 1 / 8 := by
  rw [familyParam]
  split_ifs with h
  · exact h
  · norm_num

/-- Where the parameter is small the parameter of a point is it. -/
theorem familyParam_eq {a : Fin F.paramDim → ℂ} (h : ‖F.paramEquiv a‖ < 1 / 8) :
    F.familyParam a = F.paramEquiv a :=
  if_pos h

/-- Near the origin it is the parameter, eventually. -/
theorem eventually_familyParam :
    ∀ᶠ a in 𝓝 (0 : Fin F.paramDim → ℂ), F.familyParam a = F.paramEquiv a := by
  have h : ContinuousAt (fun a => ‖F.paramEquiv a‖) 0 := by fun_prop
  filter_upwards [h.eventually_lt continuousAt_const
    (show ‖F.paramEquiv 0‖ < (1 / 8 : ℝ) by simp)] with a ha
  exact F.familyParam_eq ha

/-- The model curves over `ℂ^m`. -/
def curveFamily (hN : ∃ f P r, F.Normalises f P r)
    (a : Fin F.paramDim → ℂ) : StableNodalCurve g n :=
  F.curve (F.familyParam a) hN (F.norm_familyParam_lt a)

/-- The smoothing parameter of a node, as a functional. -/
def smoothing (k : Fin C.nodes) : (Fin F.paramDim → ℂ) →L[ℂ] ℂ :=
  ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp ((ContinuousLinearMap.proj k).comp
    ((ContinuousLinearMap.fst ℂ (Fin C.nodes → ℂ × ℂ) (Fin n → ℂ)).comp
      (ContinuousLinearMap.snd ℂ (Fin F.crit → ℂ) _)))).comp
    (F.paramEquiv : (Fin F.paramDim → ℂ) →L[ℂ] Param F.crit C.nodes n)

/-- The smoothing functional reads the smoothing parameter of the node. -/
@[simp]
theorem smoothing_apply (k : Fin C.nodes) (a : Fin F.paramDim → ℂ) :
    F.smoothing k a = ((F.paramEquiv a).2.1 k).2 :=
  rfl

/-- A smoothing functional is not zero. -/
theorem smoothing_ne_zero (k : Fin C.nodes) : F.smoothing k ≠ 0 := fun h => by
  have := DFunLike.congr_fun h (F.paramEquiv.symm (0, fun _ => (0, 1), 0))
  simp at this

end StableMappingClass.Moduli.CoverDiscs
