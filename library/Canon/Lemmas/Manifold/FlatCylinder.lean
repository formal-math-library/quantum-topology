import Canon.Geometry.Manifold.Bordism.CobordismCategory.Construction.Units
import Canon.Lemmas.Manifold.BilinearFormSection
import Canon.Lemmas.Manifold.TorusFrame
import Canon.Manifold.Orientation.Interval
import Canon.Manifold.Orientation.Prod

/-!
# The flat torus as a closed oriented manifold and the cylinder over it

The flat torus `ℝᵈ / ℤᵈ` with the orientation of the standard basis is a closed oriented
manifold `Manifold.FlatTorus.closedOriented d`, and the product `FlatTorus d × [0, 1]` with
the product orientation is a cobordism `Manifold.FlatTorus.cylinder d` from it to itself. The
cylinder carries the flat Riemannian metrics `Manifold.FlatTorus.cylinderMetric d τ`, the
products `g + τ² dt²` of the flat metric of the torus with the metric of a segment of length
`τ`.
-/

open Set Topology Module Manifold ClosedOrientedManifold Fact.Manifold Bundle
open scoped Manifold ContDiff

noncomputable section

namespace Manifold.FlatTorus

variable (d : ℕ)

/-- The standard orientation of the flat torus: the standard basis of `ℝᵈ` is a positive basis of
every tangent space. The constant coordinate vector fields are a continuous frame for it. -/
def tangentOrientation : TangentOrientation (𝓡 d) (FlatTorus d) d where
  toFun _ := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.orientation
  exists_frame _ := ⟨univ, Filter.univ_mem,
    fun i q => Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin d)) q (torusFrame i q),
    fun i => (contMDiff_torusFrame i).continuous.continuousOn, true, fun _ _ =>
      ⟨(EuclideanSpace.basisFun (Fin d) ℝ).toBasis, fun i => ⟨rfl,
        show (EuclideanSpace.basisFun (Fin d) ℝ).toBasis i = EuclideanSpace.single i (1 : ℝ) by
          simp⟩, iff_of_true rfl rfl⟩⟩

/-- The flat torus of dimension `d` with its standard orientation, a closed oriented manifold. -/
def closedOriented : ClosedOrientedManifold.{0} d where
  carrier := FlatTorus d
  orientation := tangentOrientation d

/-- The cylinder `FlatTorus d × [0, 1]` as a cobordism from the flat torus to itself: the
incoming end is the torus at height `0`, the outgoing end the torus at height `1`. -/
def cylinder : Cobordism (closedOriented d) (closedOriented d) :=
  BordismConstruction.cyl_cyl (closedOriented d) (BordismConstruction.cylOr_orient _)
    (BordismConstruction.cylOr_hi _) (BordismConstruction.cylOr_ho _)

/-- The bilinear form `⟪v₁, w₁⟫ + τ² ⟪v₂, w₂⟫` on `ℝᵈ × ℝ`. -/
def cylinderForm (τ : ℝ) :
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ :=
  (innerForm d).bilinearComp (ContinuousLinearMap.fst ℝ _ _) (ContinuousLinearMap.fst ℝ _ _) +
    τ ^ 2 • (innerForm 1).bilinearComp (ContinuousLinearMap.snd ℝ _ _)
      (ContinuousLinearMap.snd ℝ _ _)

/-- The value of the form `⟪v₁, w₁⟫ + τ² ⟪v₂, w₂⟫`. -/
theorem cylinderForm_apply (τ : ℝ)
    (v w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1)) :
    cylinderForm d τ v w = inner ℝ v.1 w.1 + τ ^ 2 * inner ℝ v.2 w.2 := by
  simp [cylinderForm, innerForm_apply]

/-- Along the interval `[0, 1]`, a change of the preferred charts preserves the Euclidean inner
product of tangent vectors: it is `± 1`. -/
theorem inner_tangentCoordChange_Icc {s₀ s : Icc (0 : ℝ) 1}
    (hs : s ∈ (chartAt (EuclideanHalfSpace 1) s₀).source) (u u' : EuclideanSpace ℝ (Fin 1)) :
    inner ℝ (tangentCoordChange (𝓡∂ 1) s₀ s s u) (tangentCoordChange (𝓡∂ 1) s₀ s s u') =
      inner ℝ u u' := by
  have hs' : s ∈ (extChartAt (𝓡∂ 1) s₀).source := by
    rw [extChartAt_source]
    exact hs
  by_cases hc : chartAt (EuclideanHalfSpace 1) s₀ = chartAt (EuclideanHalfSpace 1) s
  · have h : tangentCoordChange (𝓡∂ 1) s₀ s s = tangentCoordChange (𝓡∂ 1) s s s := by
      simp only [tangentCoordChange_def, extChartAt, hc]
    rw [h, tangentCoordChange_self (mem_extChartAt_source s),
      tangentCoordChange_self (mem_extChartAt_source s)]
  · have h₀ : (1 : ℝ) ≤ s₀ := by
      by_contra h₀
      have h₀' : (s₀ : ℝ) < 1 := not_le.1 h₀
      rw [Icc_chartedSpaceChartAt_of_le_top h₀'] at hs
      exact hc (by rw [Icc_chartedSpaceChartAt_of_le_top h₀', Icc_chartedSpaceChartAt_of_le_top hs])
    have h1 : (s : ℝ) < 1 := by
      by_contra h1
      exact hc (by rw [Icc_chartedSpaceChartAt_of_top_le h₀,
        Icc_chartedSpaceChartAt_of_top_le (not_lt.1 h1)])
    have h0 : (0 : ℝ) < s := by
      rw [Icc_chartedSpaceChartAt_of_top_le h₀] at hs
      exact hs
    have key : ∀ w : EuclideanSpace ℝ (Fin 1), tangentCoordChange (𝓡∂ 1) s₀ s s w = -w := by
      intro w
      have h := tangentCoordChange_comp (I := 𝓡∂ 1) (w := s₀) (x := s) (y := s₀) (z := s) (v := w)
        ⟨⟨hs', mem_extChartAt_source s⟩, hs'⟩
      rw [tangentCoordChange_Icc_of_lt_of_top 0 1 h1 h0 h₀, tangentCoordChange_self hs'] at h
      exact neg_eq_iff_eq_neg.1 h
    rw [key u, key u', inner_neg_neg]

/-- The form `⟪v₁, w₁⟫ + τ² ⟪v₂, w₂⟫` is symmetric. -/
theorem cylinderForm_symm (τ : ℝ)
    (v w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1)) :
    cylinderForm d τ v w = cylinderForm d τ w v := by
  rw [cylinderForm_apply, cylinderForm_apply, real_inner_comm, real_inner_comm w.2]

/-- The form `⟪v₁, w₁⟫ + τ² ⟪v₂, w₂⟫` is positive definite when `τ ≠ 0`. -/
theorem cylinderForm_pos {τ : ℝ} (hτ : τ ≠ 0)
    (v : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1)) (hv : v ≠ 0) :
    0 < cylinderForm d τ v v := by
  rw [cylinderForm_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have h : v.1 ≠ 0 ∨ v.2 ≠ 0 := by
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    exact hv (Prod.ext hcon.1 hcon.2)
  rcases h with h | h
  · have := norm_pos_iff.2 h
    positivity
  · have := norm_pos_iff.2 h
    positivity

/-- The form `⟪v₁, w₁⟫ + τ² ⟪v₂, w₂⟫` is preserved by a map that is the identity on the first
factor and preserves the inner product of the second. -/
theorem cylinderForm_prodMap (τ : ℝ)
    {A : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)}
    (hA : ∀ u u', inner ℝ (A u) (A u') = inner ℝ u u')
    (v w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1)) :
    cylinderForm d τ ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).prodMap A v)
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).prodMap A w) =
      cylinderForm d τ v w := by
  simp [cylinderForm_apply, hA]

set_option backward.isDefEq.respectTransparency false in
/-- The flat Riemannian metric `g + τ² dt²` of the cylinder `FlatTorus d × [0, 1]` of length
`τ > 0`: on every tangent space, which is `ℝᵈ × ℝ`, it is the form
`⟪v₁, w₁⟫ + τ² ⟪v₂, w₂⟫`. -/
def cylinderMetric (τ : ℝ) (hτ : 0 < τ) : ContMDiffRiemannianMetric ((𝓡 d).prod (𝓡∂ 1)) ∞
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1))
    (fun x : FlatTorus d × Icc (0 : ℝ) 1 => TangentSpace ((𝓡 d).prod (𝓡∂ 1)) x) where
  inner _ := cylinderForm d τ
  symm _ v w := cylinderForm_symm d τ v w
  pos _ v hv := cylinderForm_pos d hτ.ne' v hv
  isVonNBounded _ := isVonNBounded_setOf_posDef_lt_one (cylinderForm d τ)
    (cylinderForm_pos d hτ.ne')
  contMDiff := by
    intro x
    rw [contMDiffAt_section]
    refine (contMDiffAt_const (c := cylinderForm d τ)).congr_of_eventuallyEq ?_
    filter_upwards [(chartAt (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1))
      x).open_source.mem_nhds (mem_chart_source _ x)] with y hy
    refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
    simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
      ContinuousLinearMap.comp_apply]
    have hb : y ∈ (trivializationAt
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
        (fun x : FlatTorus d × Icc (0 : ℝ) 1 => TangentSpace ((𝓡 d).prod (𝓡∂ 1)) x →L[ℝ] ℝ)
        x).baseSet := by
      simp only [hom_trivializationAt_baseSet, TangentBundle.trivializationAt_baseSet]
      exact ⟨hy, mem_univ y⟩
    rw [Trivialization.continuousLinearMapAt_apply, Trivialization.coe_linearMapAt_of_mem _ hb]
    simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
      ContinuousLinearMap.comp_apply]
    rw [TangentBundle.symmL_trivializationAt_eq_core hy]
    have hy' : y.1 ∈ (chartAt (EuclideanSpace ℝ (Fin d)) x.1).source ∧
        y.2 ∈ (chartAt (EuclideanHalfSpace 1) x.2).source := hy
    have hA : (tangentBundleCore ((𝓡 d).prod (𝓡∂ 1)) (FlatTorus d × Icc (0 : ℝ) 1)).coordChange
        (achart (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) x)
        (achart (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) y) y =
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).prodMap
          (tangentCoordChange (𝓡∂ 1) x.2 y.2 y.2) := by
      have h := tangentCoordChange_prod (I := 𝓡 d) (J := 𝓡∂ 1) (p := x) (q := y) (z := y)
        ⟨by rw [extChartAt_source]; exact hy'.1, mem_extChartAt_source y.1⟩
        ⟨by rw [extChartAt_source]; exact hy'.2, mem_extChartAt_source y.2⟩
      rw [tangentCoordChange_eq_id (by rw [extChartAt_source]; exact hy'.1)
        (mem_extChartAt_source y.1)] at h
      exact h
    rw [hA]
    have ht : ∀ r : ℝ, (Trivialization.continuousLinearMapAt ℝ
        (trivializationAt ℝ (fun _ : FlatTorus d × Icc (0 : ℝ) 1 => ℝ) x) y) r = r :=
      fun r => by simp
    rw [ht]
    exact cylinderForm_prodMap d τ (inner_tangentCoordChange_Icc hy'.2) v w

/-- The flat metric of the cylinder of length `τ` is `⟪v₁, w₁⟫ + τ² ⟪v₂, w₂⟫` on every tangent
space. -/
theorem cylinderMetric_inner (τ : ℝ) (hτ : 0 < τ) (x : FlatTorus d × Icc (0 : ℝ) 1)
    (v w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1)) :
    (cylinderMetric d τ hτ).inner x v w = inner ℝ v.1 w.1 + τ ^ 2 * inner ℝ v.2 w.2 :=
  cylinderForm_apply d τ v w

end Manifold.FlatTorus
