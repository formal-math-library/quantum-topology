/-
The Riemannian metrics of a closed oriented three-manifold are those of its oriented frames.
-/
import Canon.Lemmas.InstantonFloer.Closed.Proofs.FrameExists
import Canon.Lemmas.Manifold.FrameMetric
import Canon.Lemmas.Manifold.FrameOrthonormalization
import Canon.Lemmas.Riemannian.OrthonormalLocalFrame

/-!
# Oriented orthonormal frames

In instanton homology a Riemannian metric on a closed oriented three-manifold is given by a
positively oriented frame (`InstantonFloer.Closed.OrientedFrame`), for which it is orthonormal.
Every metric is of this kind: by Stiefel's theorem the manifold has a positive frame, which the
Gram–Schmidt process makes orthonormal.  Conversely every frame is orthonormal for exactly one
metric.

## Main results

* `RefinedNotions.exists_orthonormal_orientedFrame`: every metric has an oriented orthonormal frame.
* `RefinedNotions.existsUnique_metric_of_orientedFrame`: the metric of an oriented frame.
-/

open Bundle InnerProductSpace Manifold Module Set
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The Gram–Schmidt process makes an oriented frame orthonormal for a given metric. -/
theorem exists_orthonormal_of_orientedFrame (e : InstantonFloer.Closed.OrientedFrame o)
    (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)) :
    ∃ e : InstantonFloer.Closed.OrientedFrame o, ∀ x i j,
      g.inner x (e.toFun i x) (e.toFun j x) = if i = j then 1 else 0 := by
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨g.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x) := ⟨g.inner, g.contMDiff, fun _ _ _ => rfl⟩
  obtain ⟨hf, ho⟩ := e.isFrame.gramSchmidtNormed
  refine ⟨⟨_, hf, fun x => ?_⟩, fun x i j => ?_⟩
  · have : FiniteDimensional ℝ (TangentSpace (𝓡 3) x) :=
      inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 3)))
    obtain ⟨b, hb, hv⟩ := exists_basis_lineMap_gramSchmidtNormed
      (e.isFrame.toBasisAt (mem_univ x)) zero_le_one le_rfl
    simp only [sub_self, zero_smul, one_smul, zero_add] at hv
    have hbx : hf.toBasisAt (mem_univ x) = b := Basis.eq_of_apply_eq fun i => by
      rw [hf.toBasisAt_coe, hv]
      exact congrArg (fun v => gramSchmidtNormed ℝ v i)
        (funext fun j => (e.isFrame.toBasisAt_coe (mem_univ x) j).symm)
    rw [hbx, Basis.orientation_reindex, hb, ← Basis.orientation_reindex]
    exact e.positive x
  · exact orthonormal_iff_ite.1 (ho x (mem_univ x)) i j

/-- **Every metric has an oriented orthonormal frame.** On a closed oriented three-manifold every
smooth Riemannian metric is the one in which some positively oriented frame is orthonormal. -/
theorem exists_orthonormal_orientedFrame {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
    (o : Manifold.Orientation (𝓡 3) M)
    (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)) :
    ∃ e : InstantonFloer.Closed.OrientedFrame o, ∀ x i j,
      g.inner x (e.toFun i x) (e.toFun j x) = if i = j then 1 else 0 :=
  exists_orthonormal_of_orientedFrame
    (InstantonFloer.Closed.nonempty_orientedFrame_of_compactSpace o).some g

/-- **The metric of an oriented frame.** Every oriented frame is orthonormal for exactly one
smooth Riemannian metric. -/
theorem existsUnique_metric_of_orientedFrame (e : InstantonFloer.Closed.OrientedFrame o) :
    ∃! g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x), ∀ x i j,
        g.inner x (e.toFun i x) (e.toFun j x) = if i = j then 1 else 0 := by
  obtain ⟨g, hg⟩ := exists_metric_orthonormal e.isFrame
  refine ⟨g, hg, fun g' hg' => ?_⟩
  have h : g'.inner = g.inner := funext fun x => by
    have hb : ∀ i, e.isFrame.toBasisAt (mem_univ x) i = e.toFun i x :=
      e.isFrame.toBasisAt_coe (mem_univ x)
    refine ContinuousLinearMap.coe_injective ((e.isFrame.toBasisAt (mem_univ x)).ext fun i =>
      ContinuousLinearMap.coe_injective ((e.isFrame.toBasisAt (mem_univ x)).ext fun j => ?_))
    rw [hb, hb]
    exact (hg' x i j).trans (hg x i j).symm
  cases g
  cases g'
  cases h
  rfl

end RefinedNotions

end
