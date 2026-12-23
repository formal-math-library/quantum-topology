/-
The map of oriented frame bundles from the unit sphere to the closed unit ball.
-/
import Canon.Manifold.Models.ClosedBallFrame
import Canon.Manifold.Models.ClosedBallOutward
import Canon.Manifold.Models.ClosedBallRotation
import Canon.Manifold.Models.SphereInclusion
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.FrameBundlePoint
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Manifold.SpinBoundary

/-!
# The sphere as the spin boundary of the closed ball

A positively oriented frame `(e_1, …, e_n)` of the unit sphere `Sⁿ` at a point `x`, for the
standard orientation, gives the frame `(x, e_1, …, e_n)` of the closed unit ball of `ℝⁿ⁺¹` at
`x`: the outward normal followed by the frame.  This is a map of oriented frame bundles, and
along it every spin structure of the ball pulls back to a spin structure of the sphere of which
the ball is a spin boundary.

## Main definitions and results

* `Manifold.ClosedBall.boundaryVectors n p`: the vectors `(x, dι e_1, …, dι e_n)` of `ℝⁿ⁺¹`
  given by a frame `p` of the sphere.
* `Manifold.ClosedBall.boundaryFrame n`: the map of oriented frame bundles.
* `Manifold.ClosedBall.exists_frame_of_isOutwardPointing`: a point of the sphere carries a
  positively oriented frame as soon as a positively oriented frame of the ball there begins
  with an outward vector; this is the case of dimension zero, the two points of `S⁰`.
* `Manifold.ClosedBall.isBoundaryOf_boundaryFrame`: the sphere with the pulled back spin
  structure is the spin boundary of the ball.
* `Manifold.ClosedBall.boundaryFrame_rotationLoop`: the frame map carries rotation loops to
  rotation loops.
* `Manifold.ClosedBall.boundarySpin τ`: the spin structure of the sphere induced by a spin
  structure `τ` of the ball, with `Manifold.ClosedBall.isBoundaryOf_boundarySpin`.
-/

open scoped Manifold ContDiff
open Module

noncomputable section

namespace Manifold

namespace ClosedBall

variable {n : ℕ}

/-- The vectors `(x, dι e_1, …, dι e_n)` of `ℝⁿ⁺¹` given by a frame `(e_1, …, e_n)` of the
unit sphere at the point `x`: the position vector followed by the images of the vectors of the
frame under the differential of the inclusion `ι` of the sphere. -/
def boundaryVectors (n : ℕ) (p : OrientedFrameBundle (sphereOrientation n)) :
    Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) :=
  Fin.cons (p.1.1 : EuclideanSpace ℝ (Fin (n + 1))) fun i : Fin n =>
    mvfderiv (𝓡 n) (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
      EuclideanSpace ℝ (Fin (n + 1))) p.1.1
      (OrientedFrameBundle.vec p (finCongr finrank_euclideanSpace_fin.symm i))

theorem boundaryVectors_zero (p : OrientedFrameBundle (sphereOrientation n)) :
    boundaryVectors n p 0 = (p.1.1 : EuclideanSpace ℝ (Fin (n + 1))) :=
  rfl

theorem boundaryVectors_succ (p : OrientedFrameBundle (sphereOrientation n)) (i : Fin n) :
    boundaryVectors n p i.succ =
      mvfderiv (𝓡 n) (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
        EuclideanSpace ℝ (Fin (n + 1))) p.1.1
        (OrientedFrameBundle.vec p (finCongr finrank_euclideanSpace_fin.symm i)) :=
  rfl

/-- The position vector followed by a positive frame of the sphere is a positive frame of
`ℝⁿ⁺¹`. -/
theorem boundaryVectors_mem (p : OrientedFrameBundle (sphereOrientation n)) :
    boundaryVectors n p ∈ PositiveFrames (n + 1) := by
  obtain ⟨b, hb, hv⟩ := p.2
  have h := (basis_orientation_eq_sphereOrientation_iff n p.1.1 b).1 hb
  have hvec : ∀ k, OrientedFrameBundle.vec p k = b k := fun k => by
    change (p.1.2 k).2 = b k
    rw [hv k]
  change 0 < (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det (boundaryVectors n p)
  unfold boundaryVectors
  simp only [hvec]
  exact h

/-- Two tangent vectors with equal base points and equal coordinates are equal points of the
tangent bundle. -/
theorem totalSpace_mk_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {a b : M} (h : a = b) {v : TangentSpace I a} {w : TangentSpace I b}
    (hvw : @id E v = @id E w) : (⟨a, v⟩ : TangentBundle I M) = ⟨b, w⟩ := by
  subst h
  exact congrArg _ hvw

theorem continuous_boundaryVectors (n : ℕ) : Continuous (boundaryVectors n) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  refine continuous_pi fun k => ?_
  refine Fin.cases ?_ (fun i => ?_) k
  · exact continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
  · have h1 : Continuous fun p : OrientedFrameBundle (sphereOrientation n) =>
        p.1.2 (finCongr finrank_euclideanSpace_fin.symm i) :=
      (continuous_apply _).comp (continuous_snd.comp continuous_subtype_val)
    have h2 := continuous_mvfderiv_apply
      (I := 𝓡 n) (f := (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
        EuclideanSpace ℝ (Fin (n + 1)))) (contMDiff_coe_sphere.of_le le_top)
    have h3 := h2.comp h1
    refine h3.congr fun p => ?_
    obtain ⟨b, hb, hv⟩ := p.2
    simp only [Function.comp_apply, boundaryVectors_succ]
    rw [hv]
    change _ = mvfderiv (𝓡 n) _ p.1.1 ((p.1.2 _).2)
    rw [hv]

/-- The map from the oriented frame bundle of the unit sphere `Sⁿ`, with its standard
orientation, to the oriented frame bundle of the closed unit ball of `ℝⁿ⁺¹`: the frame
`(e_1, …, e_n)` at `x` goes to the frame at `x` whose vectors have the images
`(x, dι e_1, …, dι e_n)` in `ℝⁿ⁺¹`, the outward normal followed by the frame. -/
def boundaryFrame (n : ℕ) :
    C(OrientedFrameBundle (sphereOrientation n), OrientedFrameBundle (orientation (n + 1))) where
  toFun p := (frameHomeomorph (n + 1)).symm
    (sphereInclusion n p.1.1, ⟨boundaryVectors n p, boundaryVectors_mem p⟩)
  continuous_toFun := (frameHomeomorph (n + 1)).symm.continuous.comp
    (((isEmbedding_sphereInclusion n).continuous.comp
      (continuous_fst.comp continuous_subtype_val)).prodMk
      ((continuous_boundaryVectors n).subtype_mk _))

theorem frameHomeomorph_boundaryFrame (p : OrientedFrameBundle (sphereOrientation n)) :
    frameHomeomorph (n + 1) (boundaryFrame n p) =
      (sphereInclusion n p.1.1, ⟨boundaryVectors n p, boundaryVectors_mem p⟩) :=
  (frameHomeomorph (n + 1)).apply_symm_apply _

/-- The frame of the ball given by a frame of the sphere is based at the same point. -/
theorem boundaryFrame_proj (p : OrientedFrameBundle (sphereOrientation n)) :
    (boundaryFrame n p).1.1 = sphereInclusion n p.1.1 := by
  rw [← frameHomeomorph_apply_fst, frameHomeomorph_boundaryFrame]

/-- The vectors of the frame of the ball given by a frame of the sphere, read in `ℝⁿ⁺¹`. -/
theorem mvfderiv_val_vec_boundaryFrame (p : OrientedFrameBundle (sphereOrientation n))
    (k : Fin (n + 1)) :
    mvfderiv (𝓡∂ (n + 1)) (val : ClosedBall (n + 1) → EuclideanSpace ℝ (Fin (n + 1)))
        (boundaryFrame n p).1.1
        (OrientedFrameBundle.vec (boundaryFrame n p)
          (finCongr finrank_euclideanSpace_fin.symm k)) =
      boundaryVectors n p k := by
  rw [← frameHomeomorph_apply_snd, frameHomeomorph_boundaryFrame]

/-- The differential of the inclusion of the ball at equal points takes equal values. -/
theorem mvfderiv_val_congr {n : ℕ} [NeZero n] {q q' : ClosedBall n} (h : q = q')
    (v : EuclideanSpace ℝ (Fin n)) :
    mvfderiv (𝓡∂ n) (val : ClosedBall n → EuclideanSpace ℝ (Fin n)) q v =
      mvfderiv (𝓡∂ n) (val : ClosedBall n → EuclideanSpace ℝ (Fin n)) q' v := by
  subst h
  rfl

/-- A point of the sphere `Sⁿ` carries a positively oriented frame as soon as some positively
oriented frame of the closed ball at that point begins with an outward pointing vector.  In
positive dimension every point carries a positively oriented frame; on `S⁰` the point `1` does
and the point `-1` does not, and at `-1` the outward vectors of the interval are negative. -/
theorem exists_frame_of_isOutwardPointing (n : ℕ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (q : OrientedFrameBundle (orientation (n + 1))) (hq : q.1.1 = sphereInclusion n x)
    (hd : finrank ℝ (EuclideanSpace ℝ (Fin n)) + 1 =
      finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))
    (hout : IsOutwardPointing (𝓡∂ (n + 1)) q.1.1 (OrientedFrameBundle.vec q (Fin.cast hd 0))) :
    ∃ p : OrientedFrameBundle (sphereOrientation n), p.1.1 = x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hnorm : ‖(q.1.1).val‖ = 1 := by
      rw [hq, val_sphereInclusion]
      exact mem_sphere_zero_iff_norm.1 x.2
    have hval : (q.1.1).val = (x : EuclideanSpace ℝ (Fin (0 + 1))) := by
      rw [hq, val_sphereInclusion]
    have hdet : ∀ w : Fin (0 + 1) → EuclideanSpace ℝ (Fin (0 + 1)),
        (EuclideanSpace.basisFun (Fin (0 + 1)) ℝ).toBasis.det w = w 0 0 := fun w => by
      simp [Basis.det_apply, Basis.toMatrix_apply]
    have hinner : ∀ a c : EuclideanSpace ℝ (Fin (0 + 1)), inner ℝ a c = a 0 * c 0 :=
      fun a c => by simp [PiLp.inner_apply, mul_comm]
    have h1 := (isOutwardPointing_iff_inner_pos hnorm _).1 hout
    have h2 := mvfderiv_val_vec_mem_positiveFrames q
    have h0 : Fin.cast hd 0 = finCongr finrank_euclideanSpace_fin.symm (0 : Fin (0 + 1)) :=
      Fin.ext rfl
    rw [PositiveFrames, Set.mem_ofPred_eq, hdet] at h2
    rw [h0, hval, hinner] at h1
    have h3 : 0 < (x : EuclideanSpace ℝ (Fin (0 + 1))) 0 := (mul_pos_iff_of_pos_left h2).1 h1
    let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) ℝ (TangentSpace (𝓡 0) x) :=
      Module.finBasis ℝ (EuclideanSpace ℝ (Fin 0))
    refine ⟨⟨(x, fun i => ⟨x, b i⟩), b, ?_, fun _ => rfl⟩, rfl⟩
    rw [basis_orientation_eq_sphereOrientation_iff, hdet]
    exact h3
  · exact ⟨_, (OrientedFrameBundle.exists_proj_eq (sphereOrientation n)
      (by rw [finrank_euclideanSpace_fin]; exact hn) x).choose_spec⟩

/-- The unit sphere `Sⁿ` with a spin structure `σ` is the spin boundary of the closed unit ball
of `ℝⁿ⁺¹` with a spin structure `τ`, by the inclusion and the map of frame bundles that puts
the outward normal first, as soon as `σ` is the pull-back of `τ`. -/
theorem isBoundaryOf_boundaryFrame
    [ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)]
    {p₀ : OrientedFrameBundle (sphereOrientation n)}
    (σ : SpinStructureB (sphereOrientation n) p₀)
    (τ : SpinStructureB (orientation (n + 1)) (boundaryFrame n p₀))
    (h : ∀ g : FundamentalGroup (OrientedFrameBundle (sphereOrientation n)) p₀,
      σ.1 g = τ.1 (FundamentalGroup.map (boundaryFrame n) p₀ g)) :
    σ.IsBoundaryOf (sphereInclusion n) (boundaryFrame n) τ := by
  have hd : finrank ℝ (EuclideanSpace ℝ (Fin n)) + 1 =
      finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by simp
  refine ⟨(contMDiff_sphereInclusion n).of_le (by simp), isEmbedding_sphereInclusion n,
    range_sphereInclusion n, ⟨hd, fun p => ⟨boundaryFrame_proj p, ?_, fun i => ?_⟩,
      fun x q hq hout => exists_frame_of_isOutwardPointing n x q hq hd hout⟩, h⟩
  · -- the first vector points outward
    have hnorm : ‖((boundaryFrame n p).1.1).val‖ = 1 := by
      rw [boundaryFrame_proj, val_sphereInclusion]
      exact mem_sphere_zero_iff_norm.1 p.1.1.2
    rw [isOutwardPointing_iff_inner_pos hnorm]
    have h0 : Fin.cast hd 0 = finCongr finrank_euclideanSpace_fin.symm (0 : Fin (n + 1)) :=
      Fin.ext rfl
    rw [h0, mvfderiv_val_vec_boundaryFrame, boundaryVectors_zero, boundaryFrame_proj,
      val_sphereInclusion, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 p.1.1.2]
    norm_num
  · -- the other vectors are the images of the vectors of the frame of the sphere
    rw [frame_apply_eq]
    have hbase := boundaryFrame_proj p
    have hi : Fin.cast hd i.succ = finCongr finrank_euclideanSpace_fin.symm
        ((finCongr finrank_euclideanSpace_fin i).succ : Fin (n + 1)) := Fin.ext rfl
    have h1 : mvfderiv (𝓡∂ (n + 1)) (val : ClosedBall (n + 1) → EuclideanSpace ℝ (Fin (n + 1)))
        (boundaryFrame n p).1.1
        (OrientedFrameBundle.vec (boundaryFrame n p) (Fin.cast hd i.succ)) =
        boundaryVectors n p (finCongr finrank_euclideanSpace_fin i).succ := by
      rw [hi]
      exact mvfderiv_val_vec_boundaryFrame p _
    have h2 : mvfderiv (𝓡∂ (n + 1)) (val : ClosedBall (n + 1) → EuclideanSpace ℝ (Fin (n + 1)))
        (boundaryFrame n p).1.1
        (mfderiv (𝓡 n) (𝓡∂ (n + 1)) (sphereInclusion n) p.1.1 (OrientedFrameBundle.vec p i)) =
        boundaryVectors n p (finCongr finrank_euclideanSpace_fin i).succ := by
      refine (mvfderiv_val_congr hbase _).trans ?_
      rw [boundaryVectors_succ]
      refine (mvfderiv_val_mfderiv_sphereInclusion n p.1.1 (OrientedFrameBundle.vec p i)).trans ?_
      congr 2
    have key := (bijective_mvfderiv_val (boundaryFrame n p).1.1).1 (h1.trans h2.symm)
    exact totalSpace_mk_congr hbase key

/-- The vectors in `ℝⁿ⁺¹` of a rotated frame of the sphere are the rotated vectors. -/
theorem boundaryVectors_rotationLoop (p : OrientedFrameBundle (sphereOrientation n))
    (i j : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) (h : i ≠ j) (z : Circle) :
    boundaryVectors n (OrientedFrameBundle.rotationLoop p i j h z) =
      PositiveFrames.rotate (boundaryVectors n p) (finCongr finrank_euclideanSpace_fin i).succ
        (finCongr finrank_euclideanSpace_fin j).succ z := by
  funext k
  refine Fin.cases ?_ (fun l => ?_) k
  · rw [boundaryVectors_zero]
    unfold PositiveFrames.rotate
    rw [if_neg (Fin.succ_ne_zero _).symm, if_neg (Fin.succ_ne_zero _).symm, boundaryVectors_zero]
    rfl
  · rw [boundaryVectors_succ]
    change mvfderiv (𝓡 n) (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
      EuclideanSpace ℝ (Fin (n + 1))) p.1.1
      (OrientedFrameBundle.rotatedVec p i j z (finCongr finrank_euclideanSpace_fin.symm l)) = _
    unfold OrientedFrameBundle.rotatedVec PositiveFrames.rotate
    have hl : ∀ m : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))),
        finCongr finrank_euclideanSpace_fin.symm l = m ↔
          l.succ = (finCongr finrank_euclideanSpace_fin m).succ := fun m => by
      rw [Fin.succ_inj]
      exact ⟨fun hm => by rw [← hm]; exact Fin.ext rfl, fun hm => by rw [hm]; exact Fin.ext rfl⟩
    have hv : ∀ m : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))),
        mvfderiv (𝓡 n) (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
          EuclideanSpace ℝ (Fin (n + 1))) p.1.1 (OrientedFrameBundle.vec p m) =
        boundaryVectors n p (finCongr finrank_euclideanSpace_fin m).succ := fun m => by
      rw [boundaryVectors_succ]
      congr 2
    simp only [hl]
    split_ifs
    · rw [map_add, map_smul, map_smul, hv, hv]
    · rw [map_add, map_smul, map_smul, hv, hv]
    · rw [boundaryVectors_succ]

/-- The frame map from the sphere to the ball carries rotation loops to rotation loops. -/
theorem boundaryFrame_rotationLoop (p : OrientedFrameBundle (sphereOrientation n))
    (i j : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) (h : i ≠ j) (z : Circle) :
    boundaryFrame n (OrientedFrameBundle.rotationLoop p i j h z) =
      OrientedFrameBundle.rotationLoop (boundaryFrame n p)
        (finCongr finrank_euclideanSpace_fin.symm (finCongr finrank_euclideanSpace_fin i).succ)
        (finCongr finrank_euclideanSpace_fin.symm (finCongr finrank_euclideanSpace_fin j).succ)
        (fun hij => h ((finCongr finrank_euclideanSpace_fin).injective (Fin.succ_injective _
          ((finCongr finrank_euclideanSpace_fin.symm).injective hij)))) z := by
  apply (frameHomeomorph (n + 1)).injective
  rw [frameHomeomorph_boundaryFrame, frameHomeomorph_rotationLoop]
  refine Prod.ext ?_ (Subtype.ext ?_)
  · exact (boundaryFrame_proj p).symm
  · rw [PositiveFrames.coe_rotationLoop]
    change boundaryVectors n (OrientedFrameBundle.rotationLoop p i j h z) = _
    rw [boundaryVectors_rotationLoop, frameHomeomorph_boundaryFrame]
    rfl

/-- The spin structure of the sphere `Sⁿ` induced by a spin structure `τ` of the closed ball of
`ℝⁿ⁺¹`: the pull-back of `τ` along the frame map that puts the outward normal first. -/
def boundarySpin [ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)]
    {p₀ : OrientedFrameBundle (sphereOrientation n)}
    (τ : SpinStructureB (orientation (n + 1)) (boundaryFrame n p₀)) :
    SpinStructureB (sphereOrientation n) p₀ :=
  ⟨τ.1.comp (FundamentalGroup.map (boundaryFrame n) p₀), fun p i j h g hg => by
    rw [MonoidHom.comp_apply]
    have h1 := hg.map (boundaryFrame n)
    have h2 : (boundaryFrame n).comp (OrientedFrameBundle.rotationLoop p i j h) =
        OrientedFrameBundle.rotationLoop (boundaryFrame n p)
          (finCongr finrank_euclideanSpace_fin.symm (finCongr finrank_euclideanSpace_fin i).succ)
          (finCongr finrank_euclideanSpace_fin.symm (finCongr finrank_euclideanSpace_fin j).succ)
          (fun hij => h ((finCongr finrank_euclideanSpace_fin).injective (Fin.succ_injective _
            ((finCongr finrank_euclideanSpace_fin.symm).injective hij)))) :=
      ContinuousMap.ext fun z => boundaryFrame_rotationLoop p i j h z
    rw [h2] at h1
    exact τ.2 _ _ _ _ _ h1⟩

theorem boundarySpin_apply [ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)]
    {p₀ : OrientedFrameBundle (sphereOrientation n)}
    (τ : SpinStructureB (orientation (n + 1)) (boundaryFrame n p₀))
    (g : FundamentalGroup (OrientedFrameBundle (sphereOrientation n)) p₀) :
    (boundarySpin τ).1 g = τ.1 (FundamentalGroup.map (boundaryFrame n) p₀ g) :=
  rfl

/-- The unit sphere with the spin structure induced by a spin structure of the closed ball is
the spin boundary of the ball. -/
theorem isBoundaryOf_boundarySpin
    [ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)]
    {p₀ : OrientedFrameBundle (sphereOrientation n)}
    (τ : SpinStructureB (orientation (n + 1)) (boundaryFrame n p₀)) :
    (boundarySpin τ).IsBoundaryOf (sphereInclusion n) (boundaryFrame n) τ :=
  isBoundaryOf_boundaryFrame _ τ fun _ => rfl

end ClosedBall

end Manifold
