/-
The Ricci tensor of a neck along its axis.
-/
import Canon.Lemmas.Riemannian.Elliptisation.Necks.Closeness
import Canon.Lemmas.Riemannian.Elliptisation.Necks.Pullback
import Canon.Lemmas.Riemannian.Elliptisation.Necks.Transition
import Canon.Lemmas.Riemannian.Global.ChartFormula
import Canon.Lemmas.Riemannian.Surgery.Existence.CanonicalNeighbourhood
import Canon.Lemmas.Riemannian.Surgery.Necks.ScalarCurvature

/-!
# The Ricci tensor of a neck along its axis

The round cylinder has Ricci curvature zero along its line, so on a neck of small quality some
direction at every point of the neck has Ricci curvature a small multiple of the scale. This
separates necks from points with Ricci curvature bounded below by a multiple of the scale.

* `Riemannian.Surgery.exists_ricciTensor_lt_of_isNeck`: the statement.
* `Riemannian.Surgery.exists_ricciTensor_lt_of_isNeckCentre`: at a neck centre, against the scalar
  curvature there.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Bundle Set
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

noncomputable section

set_option maxSynthPendingDepth 5

namespace Riemannian.Surgery

open Coord (Space)

universe u

/-- **A neck is nearly flat along its axis.** For `c > 0`, on a neck of small quality and scale
`Q` every point has a direction in which the Ricci curvature is less than `c Q`. -/
theorem exists_ricciTensor_lt_of_isNeck {c : ℝ} (hc : 0 < c) :
    ∃ ε₀ > 0, ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace (Space 3) M]
      [IsManifold (𝓡 3) ∞ M]
      {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)}
      {ε Q : ℝ} {φ : Space 3 → M}, IsNeck g ε Q φ → ε ≤ ε₀ → ∀ z ∈ shell 3 ε⁻¹,
        ∃ v : TangentSpace (𝓡 3) (φ z), ricciTensor g (φ z) v v < c * Q * g.inner (φ z) v v := by
  obtain ⟨ε₁, hε₁, hric⟩ := Neck.exists_ricci_close (show 0 < c / 4 by positivity)
  refine ⟨min ε₁ (1 / 2), by positivity, fun {M} _ _ _ {g ε Q φ} h hε z hz => ?_⟩
  have hε1 : ε ≤ ε₁ := hε.trans (min_le_left _ _)
  have hε2 : ε ≤ 1 / 2 := hε.trans (min_le_right _ _)
  have hnear := h.isNearCylinder hε2
  have hQ := h.scale_pos
  have hz0 : z ≠ 0 := ne_zero_of_mem_shell hz
  have hzn : (0 : ℝ) < ‖z‖ ^ 2 := by positivity
  have h1 := hric _ _ (hnear.mono hε1) z hz z
  have hcyl : ricci cylinder z z z = 0 := by
    rw [Neck.ricci_cylinder hz0, real_inner_self_eq_norm_sq]
    field_simp
    ring
  have hcz : cylinder z z z = 2 := by
    rw [cylinder_apply, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hzn.ne']
  rw [hcyl, sub_zero, hcz] at h1
  -- the rescaled pullback has the Ricci tensor of the metric
  have hm : IsMetricOn (pullback g φ) (shell 3 ε⁻¹) :=
    ⟨isOpen_shell 3 _, fun w hw => (h.contDiffAt_pullback hw).contDiffWithinAt,
      fun y u v => g.symm (φ y) _ _,
      fun y hy u hu => pos_of_mul_pos_right (show 0 < Q * pullback g φ y u u by
        simpa using (h.isMetricOn (by linarith)).pos y hy u hu) hQ.le⟩
  obtain ⟨hτ, hp⟩ := h.pullsBackNear_chart hz (chart_mem_atlas _ (φ z)) (mem_chart_source _ _)
  set e := chartAt (Space 3) (φ z)
  have hs : φ z ∈ e.source := mem_chart_source _ _
  have hpb := ricci_pullback hm (isMetricOn_chartMetric g (chart_mem_atlas _ (φ z))) hz
    (show (e ∘ φ) z ∈ e.target from e.map_source hs) (hτ.of_le (WithTop.coe_le_coe.2 le_top)) hp
    z z
  let v : TangentSpace (𝓡 3) (φ z) := mfderiv (𝓡 3) (𝓡 3) φ z z
  have hd : fderiv ℝ (e ∘ φ) z z = mfderiv (𝓡 3) (𝓡 3) e (φ z) v := by
    rw [← mfderiv_eq_fderiv, mfderiv_comp z
      (mdifferentiableAt_atlas (chart_mem_atlas _ (φ z)) hs)
      ((h.contMDiffOn.contMDiffAt ((isOpen_shell 3 _).mem_nhds hz)).mdifferentiableAt (by simp))]
    rfl
  rw [hd] at hpb
  refine ⟨v, ?_⟩
  rw [ricciTensor_eq_ricci g (chart_mem_atlas _ (φ z)) hs]
  refine lt_of_eq_of_lt hpb ?_
  rw [Neck.ricci_smul hm hQ hz] at h1
  -- the axial vector has squared length about `2 / Q`
  have h2 := h.abs_sub_cylinder_le hz z z
  rw [real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hzn.ne', mul_assoc, ← sq,
    div_mul_cancel₀ _ hzn.ne'] at h2
  have hgv : g.inner (φ z) v v = pullback g φ z z z := rfl
  rw [hgv, mul_assoc]
  have h3 := (abs_le.1 h1).2
  nlinarith [(abs_le.1 h2).1, h.quality_pos]

/-- **Neck centres are nearly flat in some direction.** For `c > 0`, at the centre of a neck of
small quality some direction has Ricci curvature less than `c R`. -/
theorem exists_ricciTensor_lt_of_isNeckCentre {c : ℝ} (hc : 0 < c) :
    ∃ ε₀ > 0, ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace (Space 3) M]
      [IsManifold (𝓡 3) ∞ M]
      {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)}
      {ε : ℝ} {y : M}, IsNeckCentre g ε y → ε ≤ ε₀ →
        ∃ v : TangentSpace (𝓡 3) y, ricciTensor g y v v < c * Global.scal g y * g.inner y v v := by
  obtain ⟨ε₁, hε₁, hric⟩ := exists_ricciTensor_lt_of_isNeck.{u} (half_pos hc)
  obtain ⟨ε₂, hε₂, hscal⟩ := exists_scal_near_neck.{u} (show (0 : ℝ) < 1 / 2 by norm_num)
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun {M} _ _ _ {g ε y} hy hε => ?_⟩
  obtain ⟨Q, φ, hφ, z, hz, rfl⟩ := hy
  have hzs := mem_shell_of_norm_eq_one (inv_pos.2 hφ.quality_pos) hz
  obtain ⟨v, hv⟩ := hric hφ (hε.trans (min_le_left _ _)) z hzs
  have hQ : Q ≤ 2 * Global.scal g (φ z) := by
    linarith [(abs_le.1 (hscal g hφ (hε.trans (min_le_right _ _)) z hzs)).1]
  refine ⟨v, hv.trans_le (mul_le_mul_of_nonneg_right ?_ ?_)⟩
  · calc c / 2 * Q ≤ c / 2 * (2 * Global.scal g (φ z)) := by gcongr
      _ = c * Global.scal g (φ z) := by ring
  · rcases eq_or_ne v 0 with rfl | hv0
    · simp
    · exact (g.pos (φ z) v hv0).le

end Riemannian.Surgery
