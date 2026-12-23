/-
The components of a manifold of constant curvature.
-/
import Canon.Lemmas.Links3.Riemannian.ConstantScalarCurvature
import Canon.Lemmas.Links3.Riemannian.RoundQuotient
import Canon.Lemmas.Links3.Riemannian.SectionalCurvatureIn
import Canon.Lemmas.Manifold.SphereBall
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Connected three-manifolds of constant curvature

* `Published3.RicciFlow.sectionalCurvatureIn_iff_of_constant`: the sectional curvatures of a
  manifold of constant curvature `κ` lie in a set exactly when `κ` does.
* `Published3.RicciFlow.hasConstantCurvature_of_sectionalCurvatureIn`: a metric with the one
  sectional curvature `κ` has constant curvature `κ`.
* `Published3.RicciFlow.nonempty_diffeomorph_of_eq_univ`: the open submanifold of all points is
  diffeomorphic to the manifold.
* `Published3.RicciFlow.exists_hasConstantCurvature_one`: the metric of the unit sphere without a
  point, in the coordinates of the stereographic projection.
-/

open Bundle Set TopologicalSpace
open scoped ContDiff Manifold

namespace Published3.RicciFlow

open Published3.Riemannian (SectionalCurvatureIn scalarCurvatureAt)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The open submanifold of all points is diffeomorphic to the manifold. -/
theorem nonempty_diffeomorph_of_eq_univ {U : Opens M} (hU : (U : Set M) = univ) :
    Nonempty (U ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) :=
  ⟨{ toFun := Subtype.val
     invFun := fun x => ⟨x, hU.ge (mem_univ x)⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl
     contMDiff_toFun := contMDiff_subtype_val
     contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff _ _).1 contMDiff_id }⟩

variable [IsManifold (𝓡 3) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)} {κ : ℝ}

/-- The sectional curvatures of a three-manifold of constant curvature `κ` lie in a set exactly when
`κ` does. -/
theorem sectionalCurvatureIn_iff_of_constant (h : _root_.Riemannian.HasConstantCurvature g κ)
    {s : Set M} (hs : s.Nonempty) {K : Set ℝ} : SectionalCurvatureIn g s K ↔ κ ∈ K :=
  ⟨Riemannian.mem_of_hasConstantCurvature h (by norm_num) hs.some_mem,
    Riemannian.sectionalCurvatureIn_of_constant h⟩

set_option maxSynthPendingDepth 3 in
/-- A metric with the one sectional curvature `κ` has constant curvature `κ`. -/
theorem hasConstantCurvature_of_sectionalCurvatureIn (h : SectionalCurvatureIn g univ {κ}) :
    _root_.Riemannian.HasConstantCurvature g κ := by
  intro e he y hy u v huv
  obtain ⟨x, hx, rfl⟩ : ∃ x ∈ e.source, e x = y := ⟨_, e.map_target hy, e.right_inv hy⟩
  set c := chartAt (EuclideanSpace ℝ (Fin 3)) x
  have hc := chart_mem_atlas (EuclideanSpace ℝ (Fin 3)) x
  have hcx : c x ∈ c.target := c.map_source (mem_chart_source _ x)
  have hl : c.symm (c x) = x := c.left_inv (mem_chart_source _ x)
  have hp := _root_.Riemannian.pullsBackNear_chartMetric g hc he hcx (by rwa [hl])
  have hm := _root_.Riemannian.isMetricOn_chartMetric g hc
  have h0 : (e ∘ c.symm) (c x) = e x := congrArg e hl
  obtain ⟨u', rfl⟩ := _root_.Riemannian.surjective_fderiv_of_pullsBack hm hcx hp u
  obtain ⟨v', rfl⟩ := _root_.Riemannian.surjective_fderiv_of_pullsBack hm hcx hp v
  rw [← h0, _root_.Riemannian.sectionalCurvature_pullback hm
    (_root_.Riemannian.isMetricOn_chartMetric g he) hcx (h0 ▸ hy)
    ((_root_.Riemannian.contDiffAt_transition hc he hcx (by rwa [hl])).of_le
      (WithTop.coe_le_coe.2 le_top)) hp]
  refine h x (mem_univ x) u' v' (LinearIndependent.pair_iff.2 fun a b hab =>
    LinearIndependent.pair_iff.1 huv a b ?_)
  rw [← map_smul, ← map_smul, ← map_add, hab, map_zero]

/-- The unit sphere without a point, in the coordinates of the stereographic projection: a metric of
constant curvature one on the Euclidean space. -/
theorem exists_hasConstantCurvature_one :
    ∃ g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : EuclideanSpace ℝ (Fin 3) => TangentSpace (𝓡 3) x),
      _root_.Riemannian.HasConstantCurvature g 1 := by
  have _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hd := Manifold.isLocalDiffeomorph_sphereBall (E := EuclideanSpace ℝ (Fin 4)) (n := 3)
    ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨g, hg⟩ := _root_.Riemannian.exists_metric_comap (Riemannian.roundMetric 3) hd.contMDiff
    fun x => (hd.mfderivToContinuousLinearEquiv (by simp) x).injective
  exact ⟨g, (RoundSphere.hasConstantCurvature_roundMetric 3).of_comap hd.contMDiff hg⟩

/-- A three-manifold of constant curvature one has the scalar curvature six. -/
theorem scalarCurvatureAt_eq_six (h : _root_.Riemannian.HasConstantCurvature g 1) (x : M) :
    scalarCurvatureAt g x = 6 := by
  rw [Riemannian.scalarCurvatureAt_of_hasConstantCurvature h]
  norm_num

end Published3.RicciFlow
