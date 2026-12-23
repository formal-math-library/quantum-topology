/-
Local isometries of the round sphere are restrictions of orthogonal maps.
-/
import Canon.Lemmas.Riemannian.Elliptisation.Spherical.LocalImmersion
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Local isometries of the round sphere

* `Riemannian.SphereGeometry.sphereMap O`: the map of the unit sphere given by an orthogonal map.
* `Riemannian.SphereGeometry.exists_eventually_eq_linearIsometryEquiv`: a local isometry of the
  sphere is near each point the restriction of an orthogonal map.
* `Riemannian.SphereGeometry.eq_of_eqOn_isOpen`: an orthogonal map is determined by its values on
  a nonempty open subset of the sphere.
-/

open Set Metric Filter Function
open scoped Manifold ContDiff RealInnerProductSpace Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.SphereGeometry

variable {n : ℕ}

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The derivative of the inclusion of the unit sphere, as a linear map between Euclidean
spaces. -/
def inclusionDeriv (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) : (EuclideanSpace ℝ (Fin n)) →L[ℝ] (EuclideanSpace ℝ (Fin (n + 1))) :=
  mfderiv (𝓡 n) 𝓘(ℝ, (EuclideanSpace ℝ (Fin (n + 1)))) ((↑) : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) → (EuclideanSpace ℝ (Fin (n + 1)))) z

/-- The derivative of the inclusion of the sphere is injective. -/
theorem inclusionDeriv_injective (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) : Injective (inclusionDeriv z) :=
  injective_mvfderiv_subtypeVal_sphere z

/-- The map of the unit sphere given by an orthogonal map. -/
def sphereMap (O : (EuclideanSpace ℝ (Fin (n + 1))) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin (n + 1)))) (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  ⟨O z, mem_sphere_zero_iff_norm.2 (by rw [O.norm_map, mem_sphere_zero_iff_norm.1 z.2])⟩

/-- The value of the map of the sphere given by an orthogonal map. -/
@[simp]
theorem coe_sphereMap (O : (EuclideanSpace ℝ (Fin (n + 1))) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin (n + 1)))) (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) : (sphereMap O z : EuclideanSpace ℝ (Fin (n + 1))) = O z :=
  rfl

/-- The map of the sphere given by an orthogonal map preserves the chordal distance. -/
theorem dist_sphereMap (O : (EuclideanSpace ℝ (Fin (n + 1))) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin (n + 1)))) (z z' : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    dist (sphereMap O z) (sphereMap O z') = dist z z' :=
  O.dist_map z z'

/-- The map of the sphere given by an orthogonal map is smooth. -/
theorem contMDiff_sphereMap (O : (EuclideanSpace ℝ (Fin (n + 1))) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin (n + 1)))) :
    ContMDiff (𝓡 n) (𝓡 n) ∞ (sphereMap O) :=
  ((O.toContinuousLinearEquiv : (EuclideanSpace ℝ (Fin (n + 1))) →L[ℝ] (EuclideanSpace ℝ (Fin (n + 1)))).contMDiff.comp
    contMDiff_coe_sphere).codRestrict_sphere _

/-- The derivative of the map of the sphere given by an orthogonal map. -/
theorem inclusionDeriv_mfderiv_sphereMap (O : (EuclideanSpace ℝ (Fin (n + 1))) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin (n + 1)))) (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (v : EuclideanSpace ℝ (Fin n)) :
    inclusionDeriv (sphereMap O z) (mfderiv (𝓡 n) (𝓡 n) (sphereMap O) z v) =
      O (inclusionDeriv z v) := by
  let L : (EuclideanSpace ℝ (Fin (n + 1))) →L[ℝ] (EuclideanSpace ℝ (Fin (n + 1))) := O.toContinuousLinearEquiv
  have h1 := mfderiv_comp_apply z
    (contMDiff_coe_sphere.mdifferentiableAt (n := ∞) (by simp) (x := sphereMap O z))
    ((contMDiff_sphereMap O).mdifferentiableAt (by simp)) v
  have h2 := mfderiv_comp_apply z L.differentiableAt.mdifferentiableAt
    (contMDiff_coe_sphere.mdifferentiableAt (n := ∞) (by simp) (x := z)) v
  have h3 : (((↑) : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) → (EuclideanSpace ℝ (Fin (n + 1)))) ∘ sphereMap O) = L ∘ ((↑) : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) → (EuclideanSpace ℝ (Fin (n + 1)))) := rfl
  rw [h3] at h1
  refine h1.symm.trans (h2.trans ?_)
  rw [mfderiv_eq_fderiv, L.fderiv]
  rfl

/-- Two orthogonal maps that agree on a nonempty open subset of the sphere are equal. -/
theorem eq_of_eqOn_isOpen {O O' : (EuclideanSpace ℝ (Fin (n + 1))) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin (n + 1)))} {U : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)} (hU : IsOpen U) {z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hz : z ∈ U) (h : ∀ y ∈ U, sphereMap O y = sphereMap O' y) : O = O' := by
  obtain ⟨V, hV, hVU⟩ := isOpen_induced_iff.1 hU
  have hzV : ((z : EuclideanSpace ℝ (Fin (n + 1)))) ∈ V := by rw [← hVU] at hz; exact hz
  have hz1 : ‖(z : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := mem_sphere_zero_iff_norm.1 z.2
  have hev : ∀ᶠ w in 𝓝 (z : EuclideanSpace ℝ (Fin (n + 1))), w ≠ 0 ∧ ‖w‖⁻¹ • w ∈ V := by
    refine Filter.Eventually.and (isOpen_ne.mem_nhds fun h0 => ?_) ?_
    · rw [h0, norm_zero] at hz1
      exact one_ne_zero hz1.symm
    · have hc : ContinuousAt (fun w : (EuclideanSpace ℝ (Fin (n + 1))) => ‖w‖⁻¹ • w) z :=
        ((continuous_norm.continuousAt).inv₀ (by rw [hz1]; exact one_ne_zero)).smul continuousAt_id
      refine hc.preimage_mem_nhds (hV.mem_nhds ?_)
      rwa [hz1, inv_one, one_smul]
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hag : ∀ w : (EuclideanSpace ℝ (Fin (n + 1))), dist w z < r → O w = O' w := fun w hw => by
    obtain ⟨h0, hwV⟩ := hball hw
    have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 h0
    let y : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := ⟨‖w‖⁻¹ • w, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]⟩
    have hy : y ∈ U := by rw [← hVU]; exact hwV
    have := congrArg Subtype.val (h y hy)
    simp only [coe_sphereMap, y, map_smul] at this
    exact smul_right_injective _ (inv_ne_zero hn) this
  refine LinearIsometryEquiv.ext fun u => ?_
  by_cases hu : u = 0
  · simp [hu]
  have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
  set t := r / (2 * ‖u‖) with ht
  have htpos : 0 < t := by positivity
  have h1 := hag ((z : EuclideanSpace ℝ (Fin (n + 1))) + t • u) (by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos htpos, ht]
    have : r / (2 * ‖u‖) * ‖u‖ = r / 2 := by field_simp
    linarith)
  rw [map_add, map_add, map_smul, map_smul, hag z (by simpa using hr)] at h1
  exact smul_right_injective _ htpos.ne' (add_left_cancel h1)

/-- **A local isometry of the sphere is locally orthogonal.** A map of the sphere that near a
point is smooth and preserves the inner products of tangent vectors is near that point the
restriction of an orthogonal map. -/
theorem exists_eventually_eq_linearIsometryEquiv {h : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) → (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)} {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hh : ∀ᶠ z in 𝓝 x, ContMDiffAt (𝓡 n) (𝓡 n) ∞ h z ∧ ∀ v w : (EuclideanSpace ℝ (Fin n)),
      ⟪inclusionDeriv (h z) (mfderiv (𝓡 n) (𝓡 n) h z v),
        inclusionDeriv (h z) (mfderiv (𝓡 n) (𝓡 n) h z w)⟫ =
      ⟪inclusionDeriv z v, inclusionDeriv z w⟫) :
    ∃ O : (EuclideanSpace ℝ (Fin (n + 1))) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin (n + 1))), ∀ᶠ z in 𝓝 x, h z = sphereMap O z := by
  set e := chartAt (EuclideanSpace ℝ (Fin n)) x with he_def
  have he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := chart_mem_atlas (EuclideanSpace ℝ (Fin n)) x
  have hxs : x ∈ e.source := mem_chart_source (EuclideanSpace ℝ (Fin n)) x
  set F₂ : (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin (n + 1))) := fun y => (e.symm y : EuclideanSpace ℝ (Fin (n + 1))) with hF₂
  set F₁ : (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin (n + 1))) := fun y => (h (e.symm y) : EuclideanSpace ℝ (Fin (n + 1))) with hF₁
  have hes : ∀ y ∈ e.target, ContMDiffAt 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))) (𝓡 n) ∞ e.symm y := fun y hy =>
    (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)).contMDiffAt
      (e.open_target.mem_nhds hy)
  have hF₂s : ∀ y ∈ e.target, ContDiffAt ℝ ∞ F₂ y := fun y hy =>
    contMDiffAt_iff_contDiffAt.1 ((contMDiff_coe_sphere (m := ∞) _).comp y (hes y hy))
  have hd₂ : ∀ y ∈ e.target, ∀ u, fderiv ℝ F₂ y u =
      inclusionDeriv (e.symm y) (mfderiv 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))) (𝓡 n) e.symm y u) := fun y hy u => by
    have := mfderiv_comp_apply y (contMDiff_coe_sphere.mdifferentiableAt (n := ∞) (by simp)
      (x := e.symm y)) ((hes y hy).mdifferentiableAt (by simp)) u
    rw [mfderiv_eq_fderiv] at this
    exact this
  let IP : (EuclideanSpace ℝ (Fin (n + 1))) →L[ℝ] (EuclideanSpace ℝ (Fin (n + 1))) →L[ℝ] ℝ := innerSL ℝ
  set g : (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin n)) →L[ℝ] (EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ :=
    fun y => IP.bilinearComp (fderiv ℝ F₂ y) (fderiv ℝ F₂ y) with hg
  have hgv : ∀ y u v, g y u v = ⟪fderiv ℝ F₂ y u, fderiv ℝ F₂ y v⟫ := fun _ _ _ => rfl
  have hM : IsMetricOn g e.target := by
    refine ⟨e.open_target, contDiffOn_clm_apply.2 fun u => contDiffOn_clm_apply.2 fun v => ?_,
      fun y u v => by rw [hgv, hgv, real_inner_comm], fun y hy u hu => ?_⟩
    · simp only [hgv]
      intro y hy
      have h1 := ((hF₂s y hy).fderiv_right (m := ∞) (by simp))
      exact ((h1.clm_apply contDiffAt_const).inner ℝ
        (h1.clm_apply contDiffAt_const)).contDiffWithinAt
    · rw [hgv, real_inner_self_eq_norm_sq]
      refine pow_pos (norm_pos_iff.2 ?_) 2
      rw [hd₂ y hy]
      intro h0
      have h1 := inclusionDeriv_injective (e.symm y) (h0.trans (map_zero _).symm)
      let A : (EuclideanSpace ℝ (Fin n)) →L[ℝ] (EuclideanSpace ℝ (Fin n)) := mfderiv 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))) (𝓡 n) e.symm y
      let B : (EuclideanSpace ℝ (Fin n)) →L[ℝ] (EuclideanSpace ℝ (Fin n)) := mfderiv (𝓡 n) 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))) e (e.symm y)
      have hBA : B.comp A = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) :=
        (mdifferentiable_of_mem_atlas (I := 𝓡 n) he).comp_symm_deriv hy
      have h2 : B (A u) = u := congrArg (fun L : (EuclideanSpace ℝ (Fin n)) →L[ℝ] (EuclideanSpace ℝ (Fin n)) => L u) hBA
      exact hu (h2.symm.trans ((congrArg B h1).trans (map_zero B)))
  have hev : ∀ᶠ y in 𝓝 (e x), y ∈ e.target ∧ ContMDiffAt (𝓡 n) (𝓡 n) ∞ h (e.symm y) ∧
      ∀ v w : (EuclideanSpace ℝ (Fin n)), ⟪inclusionDeriv (h (e.symm y)) (mfderiv (𝓡 n) (𝓡 n) h (e.symm y) v),
          inclusionDeriv (h (e.symm y)) (mfderiv (𝓡 n) (𝓡 n) h (e.symm y) w)⟫ =
        ⟪inclusionDeriv (e.symm y) v, inclusionDeriv (e.symm y) w⟫ := by
    have hc : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
      have := (e.symm.continuousAt (x := e x) (e.map_source hxs)).tendsto
      rwa [e.left_inv hxs] at this
    filter_upwards [e.open_target.mem_nhds (e.map_source hxs), hc.eventually hh] with y hy hy'
    exact ⟨hy, hy'⟩
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hsub : closedBall (e x) (R / 2) ⊆ e.target := fun y hy =>
    (hball (lt_of_le_of_lt hy (by linarith))).1
  have hlt : ∀ y ∈ ball (e x) (R / 2), dist y (e x) < R := fun y hy =>
    lt_trans hy (by linarith)
  have hI₂ : IsUnitImmersionOn g F₂ (ball (e x) (R / 2)) :=
    ⟨fun y hy => (hF₂s y (hball (hlt y hy)).1).contDiffWithinAt,
      fun y _ => ⟨mem_sphere_zero_iff_norm.1 (e.symm y).2, fun u v => (hgv y u v).symm⟩⟩
  have hI₁ : IsUnitImmersionOn g F₁ (ball (e x) (R / 2)) := by
    refine ⟨fun y hy => ?_,
      fun y hy => ⟨mem_sphere_zero_iff_norm.1 (h (e.symm y)).2, fun u v => ?_⟩⟩
    · obtain ⟨ht, hs, -⟩ := hball (hlt y hy)
      exact (contMDiffAt_iff_contDiffAt.1 ((contMDiff_coe_sphere (m := ∞) _).comp y
        (hs.comp y (hes y ht)))).contDiffWithinAt
    · obtain ⟨ht, hs, hi⟩ := hball (hlt y hy)
      have hd₁ : ∀ u, fderiv ℝ F₁ y u = inclusionDeriv (h (e.symm y))
          (mfderiv (𝓡 n) (𝓡 n) h (e.symm y) (mfderiv 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))) (𝓡 n) e.symm y u)) := fun u => by
        have h1 := mfderiv_comp_apply y (contMDiff_coe_sphere.mdifferentiableAt (n := ∞) (by simp)
          (x := h (e.symm y))) ((hs.comp y (hes y ht)).mdifferentiableAt (by simp)) u
        rw [mfderiv_comp y (hs.mdifferentiableAt (by simp))
          ((hes y ht).mdifferentiableAt (by simp))] at h1
        rw [mfderiv_eq_fderiv] at h1
        exact h1
      rw [hd₁, hd₁, hgv, hd₂ y ht, hd₂ y ht]
      exact hi _ _
  obtain ⟨O, hO⟩ := hI₂.exists_linearIsometryEquiv (W := (EuclideanSpace ℝ (Fin (n + 1)))) (by simp) (by linarith) hM hsub hI₁
  refine ⟨O, ?_⟩
  filter_upwards [e.open_source.mem_nhds hxs,
    (e.continuousAt hxs).preimage_mem_nhds (ball_mem_nhds _ (by linarith : 0 < R / 2))]
    with z hz hz'
  refine Subtype.ext ?_
  have := hO (e z) hz'
  simpa [hF₁, hF₂, e.left_inv hz] using this

end Riemannian.SphereGeometry
