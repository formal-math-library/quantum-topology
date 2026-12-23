/-
The gradient of the scalar curvature at the centre of a neck.
-/
import Canon.Lemmas.Riemannian.Surgery.Existence.CanonicalNeighbourhood
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SurfaceCompact.Continuity
import Canon.Lemmas.Riemannian.Surgery.Necks.DerivativeBound

/-!
# The gradient of the scalar curvature at the centre of a neck

The scalar curvature of the cylinder is constant and its gradient converges along metrics that
converge with all derivatives. So at the centres of good necks `|∇R|²` is small against `R³`.

* `Riemannian.Surgery.exists_gradInner_scal_le`: the bound.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter Metric

noncomputable section

set_option maxSynthPendingDepth 5

namespace Riemannian.Surgery

open Coord (Space)

/-- Near the cylinder in the norms of necks the gradient of the scalar curvature is small. -/
theorem exists_gradInner_scal_near_cylinder {η : ℝ} (hη : 0 < η) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ G : Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ,
      IsMetricOn G (shell 3 ε⁻¹) →
      (∀ j : ℕ, (j : ℝ) ≤ ε⁻¹ → ∀ x ∈ shell 3 ε⁻¹,
        ‖x‖ ^ (2 + j) * ‖iteratedFDeriv ℝ j (fun z => G z - cylinder z) x‖ ≤ ε) →
      ∀ u ∈ sphere (0 : Space 3) 1, Coord.gradInner G (Coord.scal G) (Coord.scal G) u < η := by
  obtain ⟨ε₀, hε₀, h⟩ := exists_forall_abs_sub_lt_near_cylinder
    (q := fun G => Coord.gradInner G (Coord.scal G) (Coord.scal G))
    (fun G y hy hG hC h => Coord.tendstoNear_gradInner hC hy h
      (Coord.tendstoNear_scal h hG hC hy) (Coord.tendstoNear_scal h hG hC hy)) hη
  refine ⟨ε₀, hε₀, fun ε hε hle G hG hc u hu => ?_⟩
  have h0 : u ≠ 0 := ne_zero_of_mem_unit_sphere ⟨u, hu⟩
  have he : Coord.scal cylinder =ᶠ[𝓝 u] fun _ => 1 := by
    filter_upwards [isOpen_ne.mem_nhds h0] with z hz using scal_cylinder hz
  have := (abs_lt.1 (h ε hε hle G hG hc u hu)).2
  simpa [Coord.gradInner, Coord.pd_congr he, Coord.pd_const] using this

/-- **The gradient of the scalar curvature at the centre of a neck.** For each `η > 0`, at the
centres of necks of small enough quality `|∇R|² ≤ η R³`. -/
theorem exists_gradInner_scal_le {η : ℝ} (hη : 0 < η) :
    ∃ ε₀ > 0, ∀ {M : Type*} [TopologicalSpace M] [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M]
      (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x))
      {ε : ℝ} {x : M}, ε ≤ ε₀ → IsNeckCentre g ε x →
        Global.gradInner g (Global.scal g) (Global.scal g) x ≤ η * Global.scal g x ^ 3 := by
  obtain ⟨r, hr, hnear⟩ := exists_gradInner_scal_near_cylinder (show 0 < η / 8 by positivity)
  obtain ⟨ε₁, hε₁, hscal⟩ := exists_scal_near_neck (show (0 : ℝ) < 1 / 2 by norm_num)
  refine ⟨min (min r (1 / 3)) ε₁, by positivity, ?_⟩
  rintro M _ _ _ g ε x hε ⟨Q, φ, hφ, u, hu, rfl⟩
  have hεr : ε ≤ r := (hε.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hε3 : ε ≤ 1 / 3 := (hε.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hε2 : ε < 2 := by linarith
  have hus : u ∈ shell 3 ε⁻¹ := mem_shell_of_norm_eq_one (inv_pos.2 hφ.quality_pos) hu
  have hQ := hφ.scale_pos
  have hG := hφ.isMetricOn hε2
  have hkey := hnear ε hφ.quality_pos hεr _ hG hφ.close u (mem_sphere_zero_iff_norm.2 hu)
  -- the gradient on the manifold
  set e := chartAt (Space 3) (φ u)
  obtain ⟨hτ, hp⟩ := hφ.pullsBackNear_chart hus (chart_mem_atlas _ (φ u)) (mem_chart_source _ _)
  have he : e ∈ atlas (Space 3) M := chart_mem_atlas _ (φ u)
  have hes : φ u ∈ e.source := mem_chart_source _ _
  have hR : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (Global.scal g) := Global.contMDiff_scal g
  have hR1 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) 1 (Global.scal g) (φ u) :=
    (hR _).of_le (WithTop.coe_le_coe.2 le_top)
  have hm : IsMetricOn (pullback g φ) (shell 3 ε⁻¹) :=
    ⟨isOpen_shell 3 _, fun z hz => (hφ.contDiffAt_pullback hz).contDiffWithinAt,
      fun y v w => g.symm (φ y) _ _,
      fun y hy v hv => pos_of_mul_pos_right (show 0 < Q * pullback g φ y v v by
        simpa using hG.pos y hy v hv) hQ.le⟩
  have hevR : Coord.scal (fun z => Q • pullback g φ z) =ᶠ[𝓝 u]
      fun z => Q⁻¹ * ((Global.scal g ∘ e.symm) ∘ (e ∘ φ)) z := by
    have hc : ContinuousAt φ u :=
      (hφ.contMDiffOn.continuousOn u hus).continuousAt ((isOpen_shell 3 _).mem_nhds hus)
    filter_upwards [(isOpen_shell 3 ε⁻¹).mem_nhds hus,
      hc.preimage_mem_nhds (e.open_source.mem_nhds hes)] with z hz hzs
    rw [scal_pullback_eq hφ hε2 hz, Function.comp_apply, Function.comp_apply, Function.comp_apply,
      e.left_inv hzs]
  have hdR : DifferentiableAt ℝ (Global.scal g ∘ e.symm) ((e ∘ φ) u) :=
    (Global.contDiffAt_comp_symm (WithTop.coe_le_coe.2 le_top) he hes hR1).differentiableAt one_ne_zero
  have hgrad : Coord.gradInner (pullback g φ) ((Global.scal g ∘ e.symm) ∘ (e ∘ φ))
      ((Global.scal g ∘ e.symm) ∘ (e ∘ φ)) u =
      Global.gradInner g (Global.scal g) (Global.scal g) (φ u) := by
    rw [Global.gradInner_eq g he hes hR1 hR1]
    exact Coord.gradInner_pullback hm hus (hτ.differentiableAt (by simp)) hp hdR hdR
      EventuallyEq.rfl EventuallyEq.rfl
  have hscale : Coord.gradInner (fun z => Q • pullback g φ z)
      (Coord.scal fun z => Q • pullback g φ z) (Coord.scal fun z => Q • pullback g φ z) u =
      Q⁻¹ ^ 3 * Global.gradInner g (Global.scal g) (Global.scal g) (φ u) := by
    rw [Coord.gradInner_smul hQ hm hus, ← hgrad]
    simp only [Coord.gradInner, Coord.pd_congr hevR, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hd : DifferentiableAt ℝ ((Global.scal g ∘ e.symm) ∘ (e ∘ φ)) u :=
      hdR.comp u (hτ.differentiableAt (by simp))
    rw [Coord.pd, Coord.pd, fderiv_const_mul hd]
    simp only [smul_apply, smul_eq_mul, Coord.pd]
    ring
  rw [hscale, inv_pow, inv_mul_lt_iff₀ (by positivity)] at hkey
  have hQR : Q / 2 ≤ Global.scal g (φ u) := by
    have := (abs_le.1 (hscal g hφ (hε.trans (min_le_right _ _)) u hus)).1
    linarith
  calc Global.gradInner g (Global.scal g) (Global.scal g) (φ u) ≤ Q ^ 3 * (η / 8) := hkey.le
    _ = η * (Q / 2) ^ 3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hQR 3) hη.le

end Riemannian.Surgery

end
