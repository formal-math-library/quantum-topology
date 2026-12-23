import Canon.Lemmas.Port.Analysis.SmoothFlow
import Canon.Lemmas.Port.Knot.Move
import Mathlib.Analysis.ODE.Gronwall

/-!
# Isotopies from vector fields, and conjugated isotopies

A smooth field of compact support flows space by an ambient isotopy that fixes the zeros of the
field and keeps the zero sets of functions whose derivative along the field they bound. An isotopy
of a model is carried to the image of the model by conjugation.
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff NNReal

namespace Port

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

namespace AmbientIsotopy

/-- `ψ` flows space along the field `V`. -/
def FlowsAlong (ψ : AmbientIsotopy) (V : E3 → E3) : Prop :=
  ∀ x t, HasDerivAt (fun u => ψ.toFun u x) (V (ψ.toFun t x)) t

/-- A smooth field of compact support has a flow. -/
theorem exists_flowsAlong {V : E3 → E3} (hV : ContDiff ℝ ∞ V) (hV' : HasCompactSupport V) :
    ∃ ψ : AmbientIsotopy, ψ.FlowsAlong V ∧ ∀ t x, ψ.invFun t x = ψ.toFun (-t) x := by
  obtain ⟨B, hB⟩ := hV'.exists_bound_of_continuous hV.continuous
  obtain ⟨K, hK⟩ := (hV.of_le (by simp) : ContDiff ℝ 1 V).lipschitzWith_of_hasCompactSupport
    hV' one_ne_zero
  obtain ⟨Φ, hΦs, hΦ0, hΦa, hΦ⟩ :=
    exists_smoothFlow hK (L := ⟨B, (norm_nonneg _).trans (hB 0)⟩) (fun x => hB x) hV
  exact ⟨.ofFlow Φ hΦs hΦ0 fun s t x => (hΦa s t x).symm, hΦ, fun _ _ => rfl⟩

variable {ψ : AmbientIsotopy} {V : E3 → E3}

/-- The flow fixes the zeros of the field. -/
lemma FlowsAlong.toFun_eq_self (hψ : ψ.FlowsAlong V) (hV : ContDiff ℝ ∞ V)
    (hV' : HasCompactSupport V) {x : E3} (hx : V x = 0) (t : ℝ) : ψ.toFun t x = x := by
  obtain ⟨K, hK⟩ := (hV.of_le (by simp) : ContDiff ℝ 1 V).lipschitzWith_of_hasCompactSupport
    hV' one_ne_zero
  exact congrFun (integralCurve_unique hK (δ := fun _ => x) (hψ x)
    (fun u => by simpa [hx] using hasDerivAt_const u x) (t₀ := 0) (ψ.map_zero x)) t

end AmbientIsotopy

end Port
