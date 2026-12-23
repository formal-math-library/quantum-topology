/-
The standard orientation of spheres in the sense of the library and of `Port`.
-/
import Canon.Lemmas.Port.Compare.SmoothOrientation
import Canon.Manifold.Orientation.Sphere
import Canon.Lemmas.Port.Notions.Manifold.SphereOrientation

/-!
# The orientation of spheres in the sense of the library and of `Port`

Both orientations of the unit sphere take the outward normal first: `Manifold.sphereOrientation`
by a volume form, `Port.ManifoldOrientation.sphere` by the map that puts the normal in front of
a tangent frame.

## Main result

* `Manifold.toPort_sphereOrientation`: the two orientations of the sphere agree.
-/

open Module Metric
open scoped Manifold Topology ContDiff

noncomputable section

namespace Manifold

/-- With the orientation of the sphere on the tangent space, the normal followed by a tangent
frame carries the product orientation to that of the ambient space. -/
theorem preservesOrientation_sphereNormalMap_sphereOrientation' (n : ℕ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    Port.PreservesOrientation (Port.sphereNormalMap x).toLinearMap
      (Port.prodOrientation Port.realOrientation
        (show _root_.Orientation ℝ (EuclideanSpace ℝ (Fin n))
          (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) from (sphereOrientation n).toFun x))
      (Port.euclideanOrientation (n + 1)) := by
  set w : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (EuclideanSpace ℝ (Fin n)) :=
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.reindex
      (finCongr finrank_euclideanSpace_fin.symm) with hw
  set v : Basis (Fin (finrank ℝ ℝ)) ℝ ℝ :=
    (Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm) with hv
  set e : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))) ℝ
      (EuclideanSpace ℝ (Fin (n + 1))) :=
    (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.reindex
      (finCongr finrank_euclideanSpace_fin.symm) with he
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) =
      finrank ℝ (ℝ × EuclideanSpace ℝ (Fin n)) := by
    simp [add_comm]
  suffices key : ∀ (f : EuclideanSpace ℝ (Fin n)
      [⋀^Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))]→ₗ[ℝ] ℝ) (hf : f ≠ 0),
      e.det (Port.frameMap (Port.sphereNormalMap x).toLinearMap hdim
        (Port.prodFrame (⇑v) (⇑w))) = f (⇑w) →
      Port.PreservesOrientation (Port.sphereNormalMap x).toLinearMap
        (Port.prodOrientation (rayOfNeZero ℝ v.det v.det_ne_zero) (rayOfNeZero ℝ f hf))
        (rayOfNeZero ℝ e.det e.det_ne_zero) by
    refine key (sphereForm n x) (sphereForm_ne_zero n x) ?_
    rw [he, Basis.det_reindex]
    change (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det _ =
      (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det
        (Matrix.vecCons (x : EuclideanSpace ℝ (Fin (n + 1))) fun j =>
          mvfderiv (𝓡 n) (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
            EuclideanSpace ℝ (Fin (n + 1))) x (w (finCongr finrank_euclideanSpace_fin.symm j)))
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · have h0 : Fin.cast hdim (finCongr finrank_euclideanSpace_fin.symm 0) =
          Port.prodFrameEquiv ℝ (EuclideanSpace ℝ (Fin n))
            (Sum.inl (finCongr (finrank_self ℝ).symm 0)) := by
        apply Fin.ext; simp [Port.prodFrameEquiv]
      change Port.sphereNormalMap x (Port.prodFrame (⇑v) (⇑w) (Fin.cast hdim
        (finCongr finrank_euclideanSpace_fin.symm 0))) = _
      rw [h0, Port.prodFrame, Function.comp_apply, Equiv.symm_apply_apply]
      simp [Port.sphereNormalMap, hv]
    · have h1 : Fin.cast hdim (finCongr finrank_euclideanSpace_fin.symm j.succ) =
          Port.prodFrameEquiv ℝ (EuclideanSpace ℝ (Fin n))
            (Sum.inr (finCongr finrank_euclideanSpace_fin.symm j)) := by
        apply Fin.ext; simp [Port.prodFrameEquiv, add_comm]
      change Port.sphereNormalMap x (Port.prodFrame (⇑v) (⇑w) (Fin.cast hdim
        (finCongr finrank_euclideanSpace_fin.symm j.succ))) = _
      rw [h1, Port.prodFrame, Function.comp_apply, Equiv.symm_apply_apply]
      simp [Port.sphereNormalMap]
      rfl
  intro f hf key
  rw [Port.prodOrientation_rayOfNeZero,
    Port.preservesOrientation_rayOfNeZero_iff _ _ hdim
      ((v.prod w).reindex (Port.prodFrameEquiv ℝ (EuclideanSpace ℝ (Fin n))))]
  have hB : ⇑((v.prod w).reindex (Port.prodFrameEquiv ℝ (EuclideanSpace ℝ (Fin n)))) =
      Port.prodFrame (⇑v) (⇑w) := by
    funext i
    rw [Basis.reindex_apply, Port.prodFrame, Function.comp_apply]
    cases (Port.prodFrameEquiv ℝ (EuclideanSpace ℝ (Fin n))).symm i <;> ext <;> simp
  rw [hB, Port.prodForm_apply, Basis.det_self, one_mul, key]
  exact mul_self_pos.2 ((AlternatingMap.map_basis_ne_zero_iff w f).2 hf)

/-- The two standard orientations of the sphere agree. -/
theorem toPort_sphereOrientation (n : ℕ) :
    (sphereOrientation n).toPort = Port.ManifoldOrientation.sphere n := by
  ext1
  funext x
  have h := preservesOrientation_sphereNormalMap_sphereOrientation' n x
  have h' := Port.preservesOrientation_sphereNormalMap (n := n) x
  by_contra hne
  have hneg := (_root_.Orientation.ne_iff_eq_neg _ _ (by simp)).1 hne
  refine h'.not_neg ?_
  refine Port.preservesOrientation_neg_iff.1 ?_
  rw [← Port.prodOrientation_neg_right]
  have hneg' : -Port.sphereTangentOrientation x =
      (show _root_.Orientation ℝ (EuclideanSpace ℝ (Fin n))
        (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) from (sphereOrientation n).toFun x) :=
    hneg.symm
  convert h using 1
  · rw [hneg']
  · exact neg_neg (Port.euclideanOrientation (n + 1))

end Manifold
