/-
The sphere as the oriented boundary of the closed ball, in every dimension.
-/
import Canon.Lemmas.Manifold.OrientedBoundary
import Canon.Manifold.Models.BoundaryFrame

/-!
# The sphere is the oriented boundary of the closed ball

The position vector followed by a positive frame of the unit sphere `Sⁿ`, `n ≥ 1`, is a positive
frame of the closed unit ball of `ℝⁿ⁺¹` whose first vector points outward.

## Main result

* `Manifold.ClosedBall.isBoundary_sphereInclusion`: the sphere is the oriented boundary of the
  ball.
-/

open scoped Manifold ContDiff
open Module

noncomputable section

namespace Manifold.ClosedBall

/-- The unit sphere with its standard orientation is the oriented boundary of the closed unit
ball with its standard orientation. -/
theorem isBoundary_sphereInclusion (n : ℕ) [hn : NeZero n] :
    (sphereOrientation n).IsBoundary (sphereInclusion n) (orientation (n + 1)) := by
  have hd : finrank ℝ (EuclideanSpace ℝ (Fin n)) + 1 =
      finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by simp
  refine Orientation.IsBoundary.of_forall_exists_basis
    ((contMDiff_sphereInclusion n).of_le (by simp)) (isEmbedding_sphereInclusion n)
    (range_sphereInclusion n) hd (fun x b hb => ?_)
    (fun h0 => absurd h0 (by rw [finrank_euclideanSpace_fin]; exact hn.out))
  let p : OrientedFrameBundle (sphereOrientation n) :=
    ⟨(x, fun i => ⟨x, b i⟩), b, hb, fun _ => rfl⟩
  have hbase := boundaryFrame_proj p
  have hout : IsOutwardPointing (𝓡∂ (n + 1)) (boundaryFrame n p).1.1
      (OrientedFrameBundle.vec (boundaryFrame n p) (Fin.cast hd 0)) := by
    have hnorm : ‖((boundaryFrame n p).1.1).val‖ = 1 := by
      rw [hbase, val_sphereInclusion]
      exact mem_sphere_zero_iff_norm.1 p.1.1.2
    rw [isOutwardPointing_iff_inner_pos hnorm]
    have h0 : Fin.cast hd 0 = finCongr finrank_euclideanSpace_fin.symm (0 : Fin (n + 1)) :=
      Fin.ext rfl
    rw [h0, mvfderiv_val_vec_boundaryFrame, boundaryVectors_zero, hbase,
      val_sphereInclusion, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 p.1.1.2]
    norm_num
  have hvec : ∀ i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))),
      (boundaryFrame n p).1.2 (Fin.cast hd i.succ) =
        ⟨sphereInclusion n p.1.1, mfderiv (𝓡 n) (𝓡∂ (n + 1)) (sphereInclusion n) p.1.1
          (OrientedFrameBundle.vec p i)⟩ := by
    intro i
    rw [frame_apply_eq]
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
  generalize boundaryFrame n p = q at hbase hout hvec
  obtain ⟨⟨w, fr⟩, c', hc', hfr⟩ := q
  change w = sphereInclusion n x at hbase
  subst hbase
  have hval : ∀ k, @id (EuclideanSpace ℝ (Fin (n + 1))) (fr k).2 = c' k := fun k =>
    congrArg (fun v : TangentBundle (𝓡∂ (n + 1)) (ClosedBall (n + 1)) =>
      @id (EuclideanSpace ℝ (Fin (n + 1))) v.2) (hfr k)
  refine ⟨c', hc', ?_, fun i => ?_⟩
  · rw [← hval]
    exact hout
  · rw [← hval]
    exact congrArg (fun v : TangentBundle (𝓡∂ (n + 1)) (ClosedBall (n + 1)) =>
      @id (EuclideanSpace ℝ (Fin (n + 1))) v.2) (hvec i)

end Manifold.ClosedBall
