/-
Gauge transforms of rigid solutions for moving one-forms.
-/
import Canon.Lemmas.MonopoleFloer.Stable.LinesBetween
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.BrokenLimits
import Canon.Lemmas.SeibergWitten.VortexSurface.ReversedLine
import Canon.Lemmas.SeibergWitten.VortexSurface.RigidLine

/-!
# Gauge transforms of rigid solutions

A gauge transformation carries rigid solutions for moving one-forms to rigid solutions.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.IsRigidLine.gaugeField`
-/

open MonopoleFloer Set

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {w : ℝ → D.Slice → Fin 3 → ℝ} {S : ℝ} {m : ℕ} {b : Fin m → ℝ → ℝ}
  {η : Fin m → D.Slice → Fin 3 → ℝ} {x y : MonopoleFloer.Field D.Slice}
  {z : ℝ → MonopoleFloer.Field D.Slice}

/-- Gauge transforms of rigid solutions are rigid solutions. -/
protected theorem IsRigidLine.gaugeField (h : D.IsRigidLine w S b η x y z) {γ : D.Slice → ℂ}
    (hγ : γ ∈ gaugeGroup D.Slice) : D.IsRigidLine w S b η
      (MonopoleFloer.gaugeField D.isLocalFrameOn D.field γ x)
      (MonopoleFloer.gaugeField D.isLocalFrameOn D.field γ y)
      fun t => MonopoleFloer.gaugeField D.isLocalFrameOn D.field γ (z t) := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hn := SeibergWitten.contMDiff_direction D.isLocalFrameOn D.field hu hu0
  have hs := isSmoothField_slice h.isMovingLine.smooth
  have hx := h.isNondegenerate_left.1.smooth
  have hy := h.isNondegenerate_right.1.smooth
  have h1 := IsFlowOn.gaugeField (I := univ)
    ⟨h.isMovingLine.smooth, fun t _ => h.isMovingLine.flow t⟩ hu hu0 hγ
      fun t _ x _ => Prod.ext rfl (funext fun y => by simp [turnField, SeibergWitten.spinorSMul])
  have h2 := h.tendsto_atTop.gaugeField hn hγ hs hy
  exact { h with
    isNondegenerate_left := IsNondegenerate.gaugeField (D := D.perturb (h.isTame (-S)))
      h.isNondegenerate_left hγ
    isNondegenerate_right := IsNondegenerate.gaugeField (D := D.perturb (h.isTame S))
      h.isNondegenerate_right hγ
    isMovingLine := ⟨h1.1, fun t => h1.2 t trivial,
      h.isMovingLine.tendsto_atBot.gaugeField hn hγ hs hx, _, const_mem_gaugeGroup norm_one,
      (gaugeField_one (he := D.isLocalFrameOn) (u := D.field) _).symm ▸ h2⟩
    tendsto_atTop := h2
    flow_eq := (flow_gaugeField_gaugeField (D := D.perturb (h.isTame 0)) hγ hx hy).trans h.flow_eq
    isRigidWith := h.isRigidWith.gaugeField hu hu0 hγ fun _ _ _ => rfl }

end FurtherProofs.MonopoleKnot.SliceDatum
