/-
Gauge transforms of trajectories of the blow-up, their borders and their signs.
-/
import Canon.Lemmas.MonopoleFloer.Signs.TrajectoryTerms

/-!
# Signs of gauge transforms of trajectories

Gauge transformations of a slice carry the borders which orient a trajectory of the blow-up to such
borders of its transform, and the sign stays the same.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.HasLineSign.gauge`: **signs**.
* `FurtherProofs.MonopoleKnot.SliceDatum.isRigidBorder_gauge`,
  `FurtherProofs.MonopoleKnot.SliceDatum.isCompleted_gauge`: borders.
-/

open scoped Manifold ContDiff
open Filter MeasureTheory MonopoleFloer
open SingularInstanton (Border)
open SeibergWitten (spinorSMul spinorSMul_add spinorSMul_smul)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

attribute [local instance] normedSections innerSections

variable {D : SliceDatum}
  {a b : MonopoleFloer.CriticalClass D.isLocalFrameOn D.field D.perturbation}
  {γ : ℝ → BlownUp D.Slice} {β : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)}

section Signs

variable (hγ : IsTrajectory D.isLocalFrameOn D.field D.perturbation a b γ)
  {x y : D.Point} (h₀ : TendsToPoint D.frame atBot γ x.1) (h₁ : TendsToPoint D.frame atTop γ y.1)

include hγ h₀ h₁

/-- **The signs of trajectories** are those of their gauge transforms. -/
theorem HasLineSign.gauge {ρ : D.PointLabel → D.PointLabel →
      BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
    (hρ : D.IsPointLine ρ) (g : D.turns) {s : ℤ}
    (h : D.HasLineSign (ρ (.inl y) (.inl x)) γ β s) :
    D.HasLineSign (ρ (.inl (g • y)) (.inl (g • x)))
      (fun t => (γ t).gauge (e := D.frame) D.isLocalFrameOn D.field fun y => (g.1 y : ℂ))
      (β.transport (gaugePath (e := D.frame) D.isLocalFrameOn D.field fun y => (g.1 y : ℂ))
        (gaugePath (e := D.frame) D.isLocalFrameOn D.field fun y => (g.1 y : ℂ)⁻¹)) s := by
  have hn := SeibergWitten.contMDiff_direction D.isLocalFrameOn _ D.contMDiff_field D.field_ne_zero
  obtain ⟨c, hc, hs⟩ := h
  obtain ⟨c', hc'⟩ := exists_forall_isPointTerm (x := g • x) (y := g • y)
    (hγ.gauge D.contMDiff_field D.field_ne_zero D.isTame (coe_mem_gaugeGroup g))
    (h₀.gauge hn (coe_mem_gaugeGroup g) (fun t => (hγ.2.1 t).1) x.2.1.1)
    (h₁.gauge hn (coe_mem_gaugeGroup g) (fun t => (hγ.2.1 t).1) y.2.1.1)
  refine ⟨c', hc', hasSign_gaugePath g (hρ.isKept g (.inl y) (.inl x))
    (fun t => (hc t).carriesTerm g (hγ.2.1 t) (hc' t))
    (line_mem_lines_of_forall_isPointTerm hγ h₀ h₁ hc) (isCarried_gaugePath g inf_le_left
      (fun g v hv => ?_) (fun _ _ => rfl) isSquareSpace_decayingPaths contDiff_const) hs⟩
  exact ⟨gaugePath_mem_slowPaths hn D.field_ne_zero (coe_mem_gaugeGroup g) hv.1,
    gaugePath_mem_slowPaths hn D.field_ne_zero (coe_mem_gaugeGroup g) hv.2⟩

end Signs

/-- **Gauge transformations carry borders of rigid trajectories** to such borders. -/
theorem isRigidBorder_gauge (hγ : IsTrajectory D.isLocalFrameOn D.field D.perturbation a b γ)
    (g : D.turns) (hβ : IsRigidBorder D.isLocalFrameOn D.field D.perturbation γ β) :
    IsRigidBorder D.isLocalFrameOn D.field D.perturbation
      (fun t => (γ t).gauge (e := D.frame) D.isLocalFrameOn D.field fun y => (g.1 y : ℂ))
      (β.transport (gaugePath (e := D.frame) D.isLocalFrameOn D.field fun y => (g.1 y : ℂ))
        (gaugePath (e := D.frame) D.isLocalFrameOn D.field fun y => (g.1 y : ℂ)⁻¹)) := by
  have hn := SeibergWitten.contMDiff_direction D.isLocalFrameOn _ D.contMDiff_field D.field_ne_zero
  have hg := coe_mem_gaugeGroup g
  obtain ⟨φ, h1, h2⟩ := exists_linearEquiv_gaugePath (e := D.frame) (he := D.isLocalFrameOn)
    D.field_ne_zero hg
  refine ⟨isFraming_gaugePath_of_iff hn D.field_ne_zero hg (fun v w => ?_) hβ.1, hβ.2.1,
    fun i => ?_⟩
  · rw [pathOperator_gauge D.contMDiff_field D.field_ne_zero D.isTame hg hγ.2.1 _
      v.2.1 v.2.2.1, ← h1]
    exact φ.injective.eq_iff
  · have h3 : velocity (fun t => (γ t).gauge (e := D.frame) D.isLocalFrameOn D.field
        fun y => (g.1 y : ℂ)) = φ (velocity γ) := by
      rw [h1]
      funext t
      simp only [velocity, tangentTimeDeriv_gauge D.field_ne_zero hg]
      refine Prod.ext rfl (Prod.ext rfl (funext fun y => ?_))
      simp only [gaugePath, velocity, turnTangent, spinorSMul_add, spinorSMul_smul]
      rfl
    have h4 := hβ.2.2 i
    rw [← φ.symm_apply_apply (velocity γ), h2] at h4
    rw [h3]
    exact h4

/-- **Gauge transformations carry completed borders** to such borders. -/
theorem isCompleted_gauge (g : D.turns) (hβ : IsCompleted γ β) :
    IsCompleted (fun t => (γ t).gauge (e := D.frame) D.isLocalFrameOn D.field fun y => (g.1 y : ℂ))
      (β.transport (gaugePath (e := D.frame) D.isLocalFrameOn D.field fun y => (g.1 y : ℂ))
        (gaugePath (e := D.frame) D.isLocalFrameOn D.field fun y => (g.1 y : ℂ)⁻¹)) := by
  refine ⟨hβ.1, fun j => ?_⟩
  obtain ⟨χ, h1, h2, h3, h4, h5⟩ := hβ.2 j
  refine ⟨χ, h1, h2, h3, h4, (congrArg (gaugePath (e := D.frame) D.isLocalFrameOn D.field
    fun y => (g.1 y : ℂ)) h5).trans (funext fun t => ?_)⟩
  exact Prod.ext rfl (Prod.ext rfl (funext fun y => spinorSMul_smul _ _ _ _))

end FurtherProofs.MonopoleKnot.SliceDatum
