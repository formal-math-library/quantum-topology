/-
A connected four-manifold with an orientation preserving map to four-space has a spin structure.
-/
import Canon.Manifold.SpinStructure
import Canon.Manifold.Orientation.Euclidean
import Canon.Lemmas.Manifold.FramesSpinClass
import Canon.Lemmas.Manifold.FrameBundlePoint
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Lemmas.Manifold.SpinHalfPlane
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# A four-manifold immersed in four-space is spin

Let `W` be a connected manifold of dimension four, possibly with boundary, with an orientation
`o`, and let `g : W → ℝ⁴` be a continuously differentiable map that preserves orientation, so
that its differential is invertible at every point.  The differential of `g` sends every
positively oriented frame of `W` to four vectors of `ℝ⁴` with positive determinant, and it sends
the rotation loops of the frame bundle of `W` to the rotation loops of the space of positive
frames of `ℝ⁴`.  The homomorphism from the fundamental group of that space to `{1, -1}` that is
`-1` on the rotation loops therefore pulls back to a spin structure of `W`.

## Main definitions and results

* `Manifold.OrientedFrameBundle.euclideanFrame o g hg ho`: the map from the oriented frame
  bundle of `W` to the positive frames of `ℝ⁴` given by the differential of `g`.
* `Manifold.OrientedFrameBundle.euclideanFrame_comp_rotationLoop`: it carries rotation loops to
  rotation loops.
* `Manifold.nonempty_spinStructure_of_preserves_euclidean`: `W` has a spin structure at every
  base frame.
-/

open scoped Manifold
open Module

noncomputable section

namespace Manifold

namespace OrientedFrameBundle

variable {n : ℕ} [NeZero n] {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace n) W]
  [IsManifold (𝓡∂ n) 1 W] {o : Orientation (𝓡∂ n) W} {g : W → EuclideanSpace ℝ (Fin n)}

/-- The images of the vectors of a positively oriented frame under the differential of an
orientation preserving map to `ℝⁿ` have positive determinant in the standard basis. -/
theorem mvfderiv_vec_mem_positiveFrames (ho : o.Preserves (Orientation.euclidean n) g)
    (p : OrientedFrameBundle o) :
    (fun i : Fin n => mvfderiv (𝓡∂ n) g p.1.1
      (vec p (finCongr finrank_euclideanSpace_fin.symm i))) ∈ ClosedBall.PositiveFrames n := by
  obtain ⟨b, hb, hv⟩ := p.2
  have hvec : ∀ k, vec p k = b k := by
    intro k
    change (p.1.2 k).2 = b k
    rw [hv k]
  obtain ⟨A, hA, hAo'⟩ := ho p.1.1
  have hAo : _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) A
      (o.toFun p.1.1) = (Orientation.euclidean n).toFun (g p.1.1) :=
    (Orientation.reindex_finCongr_self _ _).symm.trans hAo'
  obtain ⟨bE, hbE1, hbE2⟩ : ∃ bE : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ
      (EuclideanSpace ℝ (Fin n)), (∀ k, bE k = A (b k)) ∧
        bE.orientation =
          _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) A b.orientation :=
    ⟨b.map A, fun k => Basis.map_apply _ _ _, Basis.orientation_map _ _⟩
  have hdet : (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det (fun i =>
      mvfderiv (𝓡∂ n) g p.1.1 (b (finCongr finrank_euclideanSpace_fin.symm i))) =
      (Matrix.of fun a c : Fin n =>
        bE (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm c) a).det := by
    rw [Basis.det_apply]
    congr 1
    ext a c
    rw [Basis.toMatrix_apply, Matrix.of_apply, hbE1, hA]
    rfl
  rw [ClosedBall.PositiveFrames, Set.mem_ofPred_eq]
  simp only [hvec]
  rw [hdet, ← orientation_eq_euclidean_iff bE (g p.1.1)]
  exact hbE2.trans ((congrArg _ hb).trans hAo)

/-- The map from the oriented frame bundle of a manifold `W` to the positive frames of `ℝⁿ`
given by a continuously differentiable, orientation preserving map `g : W → ℝⁿ`: a frame goes
to the images of its vectors under the differential of `g`. -/
def euclideanFrame (o : Orientation (𝓡∂ n) W) (g : W → EuclideanSpace ℝ (Fin n))
    (hg : ContMDiff (𝓡∂ n) (𝓡 n) 1 g) (ho : o.Preserves (Orientation.euclidean n) g) :
    C(OrientedFrameBundle o, ClosedBall.PositiveFrames n) where
  toFun p := ⟨fun i => mvfderiv (𝓡∂ n) g p.1.1
    (vec p (finCongr finrank_euclideanSpace_fin.symm i)), mvfderiv_vec_mem_positiveFrames ho p⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    have h1 : Continuous fun p : OrientedFrameBundle o =>
        p.1.2 (finCongr finrank_euclideanSpace_fin.symm i) :=
      (continuous_apply _).comp (continuous_snd.comp continuous_subtype_val)
    have h0 : Continuous fun v : TangentBundle (𝓡∂ n) W => mvfderiv (𝓡∂ n) g v.proj v.2 :=
      (continuous_snd.comp (tangentBundleModelSpaceHomeomorph (𝓡 n)).continuous).comp
        (hg.continuous_tangentMap le_rfl)
    have h2 := h0.comp h1
    refine h2.congr fun p => ?_
    change mvfderiv (𝓡∂ n) g (p.1.2 (finCongr finrank_euclideanSpace_fin.symm i)).proj
      (p.1.2 (finCongr finrank_euclideanSpace_fin.symm i)).2 = _
    rw [← totalSpaceMk_vec p]

/-- The vectors of the image of a frame are the images of its vectors under the
differential. -/
theorem coe_euclideanFrame_apply (hg : ContMDiff (𝓡∂ n) (𝓡 n) 1 g)
    (ho : o.Preserves (Orientation.euclidean n) g) (p : OrientedFrameBundle o) (i : Fin n) :
    (euclideanFrame o g hg ho p).1 i =
      mvfderiv (𝓡∂ n) g p.1.1 (vec p (finCongr finrank_euclideanSpace_fin.symm i)) :=
  rfl

/-- The differential of an orientation preserving map to `ℝⁿ` carries the rotation loop of a
frame `q` to the rotation loop of the positive frame of `ℝⁿ` that is the image of `q`. -/
theorem euclideanFrame_comp_rotationLoop (hg : ContMDiff (𝓡∂ n) (𝓡 n) 1 g)
    (ho : o.Preserves (Orientation.euclidean n) g) (q : OrientedFrameBundle o)
    (i j : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) (h : i ≠ j) :
    (euclideanFrame o g hg ho).comp (rotationLoop q i j h) =
      ClosedBall.PositiveFrames.rotationLoop (euclideanFrame o g hg ho q)
        (finCongr finrank_euclideanSpace_fin i) (finCongr finrank_euclideanSpace_fin j)
        (fun hij => h ((finCongr finrank_euclideanSpace_fin).injective hij)) := by
  refine ContinuousMap.ext fun z => Subtype.ext (funext fun k => ?_)
  rw [ContinuousMap.comp_apply, coe_euclideanFrame_apply,
    ClosedBall.PositiveFrames.coe_rotationLoop]
  change mvfderiv (𝓡∂ n) g q.1.1
    (rotatedVec q i j z (finCongr finrank_euclideanSpace_fin.symm k)) = _
  unfold rotatedVec ClosedBall.PositiveFrames.rotate
  have hk : ∀ l : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))),
      finCongr finrank_euclideanSpace_fin.symm k = l ↔ k = finCongr finrank_euclideanSpace_fin l :=
    fun l => ⟨fun hl => by rw [← hl]; exact Fin.ext rfl, fun hl => by rw [hl]; exact Fin.ext rfl⟩
  have hv : ∀ l : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))),
      mvfderiv (𝓡∂ n) g q.1.1 (vec q l) =
        (euclideanFrame o g hg ho q).1 (finCongr finrank_euclideanSpace_fin l) := fun l => by
    rw [coe_euclideanFrame_apply]
    congr 2
  simp only [hk]
  split_ifs
  · rw [map_add, map_smul, map_smul, hv, hv]
  · rw [map_add, map_smul, map_smul, hv, hv]
  · rw [coe_euclideanFrame_apply]

end OrientedFrameBundle

/-- **A four-manifold immersed in `ℝ⁴` is spin.**  A connected manifold `W` of dimension four,
possibly with boundary, with an orientation `o` and a continuously differentiable map to `ℝ⁴`
that preserves orientation, has a spin structure at every base frame: the pull-back, along the
differential of the map, of the homomorphism from the fundamental group of the positive frames
of `ℝ⁴` to `{1, -1}` that is `-1` on the rotation loops. -/
theorem nonempty_spinStructure_of_preserves_euclidean {W : Type*} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) 1 W] [ConnectedSpace W]
    (o : Orientation (𝓡∂ 4) W) (g : W → EuclideanSpace ℝ (Fin 4))
    (hg : ContMDiff (𝓡∂ 4) (𝓡 4) 1 g) (ho : o.Preserves (Orientation.euclidean 4) g)
    (q₀ : OrientedFrameBundle o) : Nonempty (SpinStructureB o q₀) := by
  obtain ⟨ξ, hξ⟩ := ClosedBall.PositiveFrames.exists_monoidHom_four
    (OrientedFrameBundle.euclideanFrame o g hg ho q₀)
  refine ⟨⟨ξ.comp (FundamentalGroup.map (OrientedFrameBundle.euclideanFrame o g hg ho) q₀),
    fun q i j h γ hγ => ?_⟩⟩
  rw [MonoidHom.comp_apply]
  have h1 := hγ.map (OrientedFrameBundle.euclideanFrame o g hg ho)
  rw [OrientedFrameBundle.euclideanFrame_comp_rotationLoop] at h1
  exact hξ _ _ _ _ _ h1

end Manifold
