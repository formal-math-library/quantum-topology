/-
The diameter of a closed Riemannian manifold.
-/
import Canon.Lemmas.Riemannian.Global.BallVolume

/-!
# A closed connected Riemannian manifold has a finite diameter

* `Published5.exists_ball_eq_univ`: the balls of some radius are the whole manifold.
-/

open scoped Manifold ContDiff
open Bundle Set

namespace Published5

open Riemannian

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))

/-- The triangle inequality. -/
theorem mem_ball_add {x y z : M} {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hy : y ∈ Riemannian.ball g x r) (hz : z ∈ Riemannian.ball g y s) :
    z ∈ Riemannian.ball g x (r + s) := by
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  change Manifold.riemannianEDist (𝓡 n) x z < ENNReal.ofReal (r + s)
  rw [ENNReal.ofReal_add hr hs]
  exact Manifold.riemannianEDist_triangle.trans_lt (ENNReal.add_lt_add hy hz)

/-- If `y` is in a ball about `x`, then `x` is in the ball of the same radius about `y`. -/
theorem mem_ball_comm {x y : M} {r : ℝ} (hy : y ∈ Riemannian.ball g x r) :
    x ∈ Riemannian.ball g y r := by
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  change Manifold.riemannianEDist (𝓡 n) y x < ENNReal.ofReal r
  rw [Manifold.riemannianEDist_comm]
  exact hy

/-- A closed connected Riemannian manifold has a finite diameter. -/
theorem exists_ball_eq_univ [T2Space M] [CompactSpace M] [ConnectedSpace M] :
    ∃ D > 0, ∀ x, Riemannian.ball g x D = univ := by
  obtain ⟨x₀⟩ := ‹ConnectedSpace M›.toNonempty
  have h0 : (⋃ k : ℕ, Riemannian.ball g x₀ k) = univ := by
    refine IsClopen.eq_univ ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun y hy => ?_),
      isOpen_iUnion fun k => isOpen_ball g x₀ k⟩
        ⟨x₀, mem_iUnion.2 ⟨1, mem_ball_self g x₀ (by simp)⟩⟩
    refine Filter.mem_of_superset ((isOpen_ball g y 1).mem_nhds (mem_ball_self g y one_pos))
      fun z hz hz' => hy ?_
    obtain ⟨k, hk⟩ := mem_iUnion.1 hz'
    refine mem_iUnion.2 ⟨k + 1, ?_⟩
    rw [Nat.cast_succ]
    exact mem_ball_add g k.cast_nonneg zero_le_one hk (mem_ball_comm g hz)
  obtain ⟨k, hk⟩ := isCompact_univ.elim_directed_cover (fun k : ℕ => Riemannian.ball g x₀ k)
    (fun k => isOpen_ball g x₀ k) h0.ge
    (Monotone.directed_le fun i j h => ball_subset_ball g x₀ (by exact_mod_cast h))
  refine ⟨k + k + 1, by positivity, fun x => eq_univ_of_forall fun y => ?_⟩
  exact ball_subset_ball g x (by linarith)
    (mem_ball_add g k.cast_nonneg k.cast_nonneg (mem_ball_comm g (hk (mem_univ x)))
      (hk (mem_univ y)))

end Published5
