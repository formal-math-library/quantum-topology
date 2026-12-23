import Canon.Lemmas.Manifold.FlatCylinderRoughMetric

/-!
# The warped metric of the cylinder over the circle

The cylinder `ℝ / ℤ × [0, 1]` carries the smooth Riemannian metric `(1 + t)² g + dt²`, where
`g` is the flat metric of the circle and `t` the height. It restricts to `g` on the end `t = 0`
and to `4 g` on the end `t = 1`.
-/

open Set Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Manifold.FlatTorus

open Bundle

/-- The factor `(1 + t)²` of the warped metric is a smooth function on the cylinder. -/
theorem contMDiff_warpFactor :
    ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ) ∞
      (fun y : FlatTorus 1 × Icc (0 : ℝ) 1 => (1 + (y.2 : ℝ)) ^ 2) :=
  (contMDiff_const.add (contMDiff_subtypeVal_Icc.comp contMDiff_snd)).pow 2

/-- The form `ρ ⟪v₁, w₁⟫ + ⟪v₂, w₂⟫` is an affine function of `ρ`. -/
theorem roughCylinderForm_eq_add_smul (ρ : ℝ) :
    roughCylinderForm ρ =
      roughCylinderForm 0 + ρ • (roughCylinderForm 1 - roughCylinderForm 0) := by
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  simp only [add_apply, smul_apply, sub_apply, roughCylinderForm_apply, smul_eq_mul]
  ring

/-- The form `ρ ⟪v₁, w₁⟫ + ⟪v₂, w₂⟫` is smooth along a smooth factor `ρ`. -/
theorem contMDiff_roughCylinderForm_comp {ρ : FlatTorus 1 × Icc (0 : ℝ) 1 → ℝ}
    (hρ : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ) ∞ ρ) :
    ContMDiff ((𝓡 1).prod (𝓡∂ 1))
      𝓘(ℝ, (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
        (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ) ∞
      (fun y => roughCylinderForm (ρ y)) := by
  have h1 : ContMDiff ((𝓡 1).prod (𝓡∂ 1))
      𝓘(ℝ, (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
        (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ) ∞
      (fun _ : FlatTorus 1 × Icc (0 : ℝ) 1 => roughCylinderForm 0) := contMDiff_const
  have h2 : ContMDiff ((𝓡 1).prod (𝓡∂ 1))
      𝓘(ℝ, (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
        (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ) ∞
      (fun y : FlatTorus 1 × Icc (0 : ℝ) 1 =>
        ρ y • (roughCylinderForm 1 - roughCylinderForm 0)) := hρ.smul contMDiff_const
  exact (h1.add h2).congr fun y => roughCylinderForm_eq_add_smul (ρ y)

set_option backward.isDefEq.respectTransparency false in
/-- The warped Riemannian metric `(1 + t)² g + dt²` of the cylinder over the circle: on the
tangent space at a point of height `t`, which is `ℝ × ℝ`, it is the form
`(1 + t)² ⟪v₁, w₁⟫ + ⟪v₂, w₂⟫`. -/
def warpedCylinderMetric : ContMDiffRiemannianMetric ((𝓡 1).prod (𝓡∂ 1)) ∞
    (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
    (fun x : FlatTorus 1 × Icc (0 : ℝ) 1 => TangentSpace ((𝓡 1).prod (𝓡∂ 1)) x) where
  inner x := roughCylinderForm ((1 + (x.2 : ℝ)) ^ 2)
  symm x v w := roughCylinderForm_symm _ v w
  pos x v hv := roughCylinderForm_pos (pow_pos (by linarith [x.2.2.1]) 2) v hv
  isVonNBounded x := isVonNBounded_setOf_posDef_lt_one (roughCylinderForm ((1 + (x.2 : ℝ)) ^ 2))
    (roughCylinderForm_pos (pow_pos (by linarith [x.2.2.1]) 2))
  contMDiff := by
    intro x
    rw [contMDiffAt_section]
    refine (contMDiff_roughCylinderForm_comp contMDiff_warpFactor).contMDiffAt.congr_of_eventuallyEq
      ?_
    filter_upwards [(chartAt (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1))
      x).open_source.mem_nhds (mem_chart_source _ x)] with y hy
    refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
    simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
      ContinuousLinearMap.comp_apply]
    have hb : y ∈ (trivializationAt
        (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
        (fun x : FlatTorus 1 × Icc (0 : ℝ) 1 => TangentSpace ((𝓡 1).prod (𝓡∂ 1)) x →L[ℝ] ℝ)
        x).baseSet := by
      simp only [hom_trivializationAt_baseSet, TangentBundle.trivializationAt_baseSet]
      exact ⟨hy, mem_univ y⟩
    rw [Trivialization.continuousLinearMapAt_apply, Trivialization.coe_linearMapAt_of_mem _ hb]
    simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
      ContinuousLinearMap.comp_apply]
    rw [TangentBundle.symmL_trivializationAt_eq_core hy]
    have hy' : y.1 ∈ (chartAt (EuclideanSpace ℝ (Fin 1)) x.1).source ∧
        y.2 ∈ (chartAt (EuclideanHalfSpace 1) x.2).source := hy
    have hA : (tangentBundleCore ((𝓡 1).prod (𝓡∂ 1)) (FlatTorus 1 × Icc (0 : ℝ) 1)).coordChange
        (achart (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1)) x)
        (achart (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1)) y) y =
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))).prodMap
          (tangentCoordChange (𝓡∂ 1) x.2 y.2 y.2) := by
      have h := tangentCoordChange_prod (I := 𝓡 1) (J := 𝓡∂ 1) (p := x) (q := y) (z := y)
        ⟨by rw [extChartAt_source]; exact hy'.1, mem_extChartAt_source y.1⟩
        ⟨by rw [extChartAt_source]; exact hy'.2, mem_extChartAt_source y.2⟩
      rw [tangentCoordChange_eq_id (by rw [extChartAt_source]; exact hy'.1)
        (mem_extChartAt_source y.1)] at h
      exact h
    rw [hA]
    have ht : ∀ r : ℝ, (Trivialization.continuousLinearMapAt ℝ
        (trivializationAt ℝ (fun _ : FlatTorus 1 × Icc (0 : ℝ) 1 => ℝ) x) y) r = r :=
      fun r => by simp
    rw [ht]
    exact roughCylinderForm_prodMap ((1 + (y.2 : ℝ)) ^ 2) (inner_tangentCoordChange_Icc hy'.2)
      v w

/-- The warped metric of the cylinder over the circle is `(1 + t)² ⟪v₁, w₁⟫ + ⟪v₂, w₂⟫` on the
tangent space at a point of height `t`. -/
theorem warpedCylinderMetric_inner (x : FlatTorus 1 × Icc (0 : ℝ) 1)
    (v w : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    warpedCylinderMetric.inner x v w =
      (1 + (x.2 : ℝ)) ^ 2 * inner ℝ v.1 w.1 + inner ℝ v.2 w.2 :=
  roughCylinderForm_apply ((1 + (x.2 : ℝ)) ^ 2) v w

end Manifold.FlatTorus
