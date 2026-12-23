/-
The vector field of monopole Floer theory on the blow-up is the gradient, extended to the boundary.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.HessianSpectrum

/-!
# The gradient on the blow-up

Off the boundary the blow-up lies over the irreducible configurations.  There the gradient of the
perturbed Chern-Simons-Dirac functional has one lift, and the lift extends continuously to the
boundary.

## Main results

* `MonopoleFloer.forall_eq_blownGradient_iff`
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Filter Manifold MeasureTheory FurtherProofs.MonopoleKnot

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)

include hu hu0 hq

/-- `MonopoleFloer.blownGradient` is tangent to the blow-up. -/
theorem isTangent_blownGradient {c : BlownUp Y} (hc : IsConfiguration e c) :
    IsTangent e c (blownGradient he u q c) := by
  refine ⟨isSmoothField_slice (isSmoothFamily_blownGradient hu hu0 hq
    (isSmoothFamily_const (P := ℝ) hc.1) (r := fun _ => c.radius) contDiff_const).1 0, ?_⟩
  rw [integral_spinor_blownGradient hu hu0 hq hc.1]
  simp [hc.2.2]

/-- `MonopoleFloer.blownGradient` **is the gradient, pulled back and extended to the boundary.**  At
the blown-up configurations a map `V` to the variations is this vector field exactly if, off the
boundary, it is tangent to the blow-up and lies over the gradient of the perturbed functional, and
on the boundary it is the limit of its values at the same form and spinor. -/
theorem forall_eq_blownGradient_iff {V : BlownUp Y → Tangent Y} :
    (∀ c, IsConfiguration e c → V c = blownGradient he u q c) ↔
      (∀ c, IsConfiguration e c → 0 < c.radius →
        IsTangent e c (V c) ∧ pushTangent c (V c) = gradient he u q c.blowDown) ∧
      ∀ c, IsConfiguration e c → c.radius = 0 →
        Tendsto (fun r : ℝ => V ⟨c.form, r, c.spinor⟩) (𝓝[>] 0) (𝓝 (V c)) := by
  have hlim {c : BlownUp Y} (hc : IsConfiguration e c) (hr : c.radius = 0) :
      Tendsto (fun r : ℝ => blownGradient he u q ⟨c.form, r, c.spinor⟩) (𝓝[>] 0)
        (𝓝 (blownGradient he u q c)) := by
    obtain ⟨h, h'⟩ := isSmoothFamily_blownGradient hu hu0 hq (isSmoothFamily_const (P := ℝ) hc.1)
      (r := id) contDiff_id
    have hcont : Continuous fun r : ℝ => blownGradient he u q ⟨c.form, r, c.spinor⟩ :=
      (continuous_pi fun y => (contDiff_of_isSmoothFamily h y).1.continuous).prodMk
        (h'.continuous.prodMk
          (continuous_pi fun y => (contDiff_of_isSmoothFamily h y).2.continuous))
    have h0 : (⟨c.form, 0, c.spinor⟩ : BlownUp Y) = c := BlownUp.ext rfl hr.symm rfl
    have := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [h0] at this
  have hpos {c : BlownUp Y} (hc : IsConfiguration e c) {r : ℝ} (hr : 0 < r) :
      IsConfiguration e ⟨c.form, r, c.spinor⟩ := ⟨hc.1, hr.le, hc.2.2⟩
  constructor
  · refine fun h => ⟨fun c hc hr => ?_, fun c hc hr => ?_⟩
    · rw [h c hc]
      exact ⟨isTangent_blownGradient hu hu0 hq hc, pushTangent_blownGradient hr.ne' hc.1.2⟩
    · rw [h c hc]
      refine (hlim hc hr).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact (h _ (hpos hc hr)).symm
  · rintro ⟨h1, h2⟩
    have h3 {c : BlownUp Y} (hc : IsConfiguration e c) (hr : 0 < c.radius) :
        V c = blownGradient he u q c := by
      obtain ⟨ht, hp⟩ := h1 c hc hr
      have ht' := isTangent_blownGradient hu hu0 hq hc
      rw [← liftTangent_pushTangent he hc hr.ne' ht.1.2.continuous ht.2, hp,
        ← pushTangent_blownGradient hr.ne' hc.1.2,
        liftTangent_pushTangent he hc hr.ne' ht'.1.2.continuous ht'.2]
    intro c hc
    obtain hr | hr := hc.2.1.lt_or_eq
    · exact h3 hc hr
    · refine tendsto_nhds_unique (h2 c hc hr.symm) ((hlim hc hr.symm).congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact (h3 (hpos hc hr) hr).symm

end MonopoleFloer
