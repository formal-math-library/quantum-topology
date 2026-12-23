/-
The terms of order zero along trajectories of the blow-up.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.ConvergingTrajectories
import Canon.Lemmas.MonopoleFloer.Signs.PointOperators

/-!
# Operators over the cylinder along trajectories

The terms of order zero of the points of a trajectory of the blow-up are a bounded path, and they
tend to those of its ends.  So the linearised equation along the trajectory is one of the operators
over the cylinder whose limits are the operators of the ends.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_forall_isPointTerm`: the path of terms.
* `FurtherProofs.MonopoleKnot.SliceDatum.tendsto_of_forall_isPointTerm`: its limits.
* `FurtherProofs.MonopoleKnot.SliceDatum.line_mem_lines_of_forall_isPointTerm`: the operator.
-/

open scoped Manifold ContDiff BoundedContinuousFunction Topology
open Set Filter Module Manifold MonopoleFloer UniformSpace
open FarTopology.InstantonClosed (FrameFields)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

attribute [local instance] normedSections innerSections

variable {D : SliceDatum}
  {a b : MonopoleFloer.CriticalClass D.isLocalFrameOn D.field D.perturbation}
  {γ : ℝ → BlownUp D.Slice} (hγ : IsTrajectory D.isLocalFrameOn D.field D.perturbation a b γ)
  {x y : D.Point} (h₀ : TendsToPoint D.frame atBot γ x.1) (h₁ : TendsToPoint D.frame atTop γ y.1)

include hγ h₀ h₁

/-- The terms along a trajectory and their limits. -/
private theorem exists_isPointTerm_tendsto : ∃ β : ℝ →ᵇ D.ZeroTerm,
    (∀ t, D.IsPointTerm (γ t) (β t)) ∧ Tendsto β atBot (𝓝 (D.pointTerm x.1)) ∧
      Tendsto β atTop (𝓝 (D.pointTerm y.1)) := by
  have hn := SeibergWitten.contMDiff_direction D.isLocalFrameOn _ D.contMDiff_field D.field_ne_zero
  obtain ⟨K, N, k, B, h⟩ := exists_areSwitchedTerms_of_isTrajectory D.contMDiff_field
    D.field_ne_zero D.isTame (solvableOperator_of_isLocalFrameOn D.contMDiff_field D.field_ne_zero
      hn) hγ x.2 y.2 h₀ h₁
  have h2 : Continuous fun t : EReal => termCongr D.sectionEquiv (B (⊤, t)) := by fun_prop
  let β : ℝ →ᵇ D.ZeroTerm := (BoundedContinuousFunction.mkOfCompact ⟨_, h2⟩).compContinuous
    ⟨((↑) : ℝ → EReal), continuous_coe_real_ereal⟩
  refine ⟨β, fun t => h.isPointTerm t, ?_, ?_⟩
  · rw [(isPointTerm_pointTerm x).eq (h.isPointTerm ⊥)]
    exact (h2.tendsto _).comp EReal.tendsto_coe_atBot
  · rw [(isPointTerm_pointTerm y).eq (h.isPointTerm ⊤)]
    exact (h2.tendsto _).comp EReal.tendsto_coe_atTop

/-- **The terms of order zero along a trajectory** are a bounded path. -/
theorem exists_forall_isPointTerm : ∃ β : ℝ →ᵇ D.ZeroTerm, ∀ t, D.IsPointTerm (γ t) (β t) :=
  (exists_isPointTerm_tendsto hγ h₀ h₁).imp fun _ h => h.1

variable {β : ℝ →ᵇ D.ZeroTerm} (hβ : ∀ t, D.IsPointTerm (γ t) (β t))

include hβ

/-- **The terms along a trajectory converge** to those of its ends. -/
theorem tendsto_of_forall_isPointTerm :
    Tendsto β atBot (𝓝 (D.pointTerm x.1)) ∧ Tendsto β atTop (𝓝 (D.pointTerm y.1)) := by
  obtain ⟨β', hβ', h⟩ := exists_isPointTerm_tendsto hγ h₀ h₁
  obtain rfl : β' = β := BoundedContinuousFunction.ext fun t => (hβ' t).eq (hβ t)
  exact h

/-- **The linearised equation along a trajectory** is an operator over the cylinder whose limits are
the operators of the ends. -/
theorem line_mem_lines_of_forall_isPointTerm :
    D.line β ∈ D.lines (-1) (by norm_num) (D.pointTerm y.1) (D.pointTerm x.1) := by
  obtain ⟨h2, h3⟩ := tendsto_of_forall_isPointTerm hγ h₀ h₁ hβ
  have h4 : Tendsto (fun t : ℝ => (-1 : ℝ) * t) atBot atTop :=
    tendsto_neg_atBot_atTop.congr fun t => (neg_one_mul t).symm
  have h5 : Tendsto (fun t : ℝ => (-1 : ℝ) * t) atTop atBot :=
    tendsto_neg_atTop_atBot.congr fun t => (neg_one_mul t).symm
  exact ⟨β, h3.comp h4, h2.comp h5, rfl⟩

end FurtherProofs.MonopoleKnot.SliceDatum
