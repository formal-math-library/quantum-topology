/-
The change of the Chern-Simons-Dirac functional along trajectories only depends on their classes.
-/
import Canon.Lemmas.Supplements.Monopole.PathClasses.Class
import Canon.Lemmas.Supplements.Monopole.PathClasses.Periods
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Classes
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.MixedTerm
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Flow
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.FunctionalLimit

/-!
# The functional along homotopy classes of trajectories

Gauge transformations change the perturbed Chern-Simons-Dirac functional by multiples of `2 π²`.  So
modulo `2 π²` it is a function on the space of configurations modulo gauge, and trajectories in the
same homotopy class have the same change of the functional.

## Main result

* `Supplements.Monopole.functional_sub_eq`: **the change of the functional**.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter MonopoleFloer FurtherProofs.MonopoleKnot

noncomputable section

namespace Supplements.Monopole

attribute [local instance] configurationTopology

variable {D : SliceDatum}

/-- The functional at the pair below a configuration. -/
private def value (c : {c // IsConfiguration D.frame c}) : ℝ :=
  D.functional c.1.blowDown

/-- The functional depends continuously on the configuration. -/
private theorem continuous_value : Continuous (value (D := D)) := by
  refine ⟨fun V hV c₀ hc₀ γ h => ?_⟩
  have h1 := tendsToField_blowDown D.isLocalFrameOn (fun t => (γ t).2.1) c₀.2.1 h
  have h2 : Tendsto (fun t => value (γ t)) atTop (𝓝 (value c₀)) :=
    tendsto_of_seq_tendsto fun s hs => D.tendsto_functional
      (fun n => isSmoothField_blowDown (γ (s n)).2.1) (isSmoothField_blowDown c₀.2.1) fun k =>
        ((tendsToField_iff D.isLocalFrameOn (fun t => isSmoothField_blowDown (γ t).2.1)
          (isSmoothField_blowDown c₀.2.1)).1 h1 k).comp hs
  exact h2.eventually (hV.mem_nhds hc₀)

/-- Modulo `2 π²` the functional is a function on the space of configurations. -/
private theorem exists_continuousMap :
    ∃ θ : C(OrbitSpace D.isLocalFrameOn D.field_ne_zero, AddCircle (2 * Real.pi ^ 2)),
      ∀ c, θ (Quotient.mk _ c) = value c := by
  have h (c c' : {c // IsConfiguration D.frame c})
      (h : AreGaugeEquivalent D.isLocalFrameOn D.field c.1 c'.1) :
      (value c : AddCircle (2 * Real.pi ^ 2)) = value c' := by
    obtain ⟨g, hg, h⟩ := h
    have h1 := SliceDatum.flow_gaugeField hg (isSmoothField_blowDown c.2.1)
    rw [← blowDown_gauge, ← h, eq_sub_iff_add_eq, mul_comm, ← zsmul_eq_mul] at h1
    simp [value, ← h1, AddCircle.coe_period]
  exact ⟨⟨Quotient.lift _ h, Continuous.quotient_lift
    ((AddCircle.isCoveringMap_coe _).continuous.comp continuous_value) h⟩, fun _ => rfl⟩

variable {a b : CriticalClass D.isLocalFrameOn D.field D.perturbation} {γ γ' : ℝ → BlownUp D.Slice}
  {hγ : IsTrajectory D.isLocalFrameOn D.field D.perturbation a b γ}
  {hγ' : IsTrajectory D.isLocalFrameOn D.field D.perturbation a b γ'}

/-- **Trajectories in one class** have the same change of the functional. -/
theorem functional_sub_eq (h : trajectoryClass D.field_ne_zero hγ = trajectoryClass _ hγ')
    {c₀ c₁ c₀' c₁' : BlownUp D.Slice} (hc₀ : a.IsRepresentedBy _ _ _ c₀)
    (hc₁ : b.IsRepresentedBy _ _ _ c₁) (hc₀' : a.IsRepresentedBy _ _ _ c₀')
    (hc₁' : b.IsRepresentedBy _ _ _ c₁') (h₀ : TendsToPoint D.frame atBot γ c₀)
    (h₁ : TendsToPoint D.frame atTop γ c₁) (h₀' : TendsToPoint D.frame atBot γ' c₀')
    (h₁' : TendsToPoint D.frame atTop γ' c₁') :
    D.functional c₁.blowDown - D.functional c₀.blowDown =
      D.functional c₁'.blowDown - D.functional c₀'.blowDown := by
  obtain ⟨θ, hθ⟩ := exists_continuousMap (D := D)
  have hl {γ : ℝ → {c // IsConfiguration D.frame c}} {l : Filter ℝ} [l.IsCountablyGenerated]
      (c : {c // IsConfiguration D.frame c}) (h : TendsToPoint D.frame l (fun t => (γ t).1) c.1) :
      Tendsto (fun t => value (γ t)) l (𝓝 (value c)) :=
    (continuous_value.tendsto c).comp (tendsto_of_tendsToPoint (γ := γ) (c := c) h)
  have hs {γ : ℝ → {c // IsConfiguration D.frame c}}
      (hγ : IsSmoothTangentPath (coordinates fun t => (γ t).1)) :
      Continuous fun t => value (γ t) :=
    continuous_value.comp (continuous_of_isSmoothTangentPath D.isLocalFrameOn hγ)
  exact sub_eq_sub_of_homotopic_linePath θ (Path.Homotopic.Quotient.eq.1 h)
    (hs (γ := fun t => ⟨γ t, hγ.2.1 t⟩) hγ.1) (hl ⟨c₀, hc₀.1.1⟩ h₀) (hl ⟨c₁, hc₁.1.1⟩ h₁)
    (hs (γ := fun t => ⟨γ' t, hγ'.2.1 t⟩) hγ'.1) (hl ⟨c₀', hc₀'.1.1⟩ h₀')
    (hl ⟨c₁', hc₁'.1.1⟩ h₁') (fun r => (hθ _).symm) fun r => (hθ _).symm

end Supplements.Monopole
