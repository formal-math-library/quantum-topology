/-
Balls of the round sphere.
-/
import Canon.Lemmas.Riemannian.Ball
import Canon.Lemmas.Riemannian.RoundSphere
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.Riemannian.Basic

/-!
# Distances on the round sphere

* `Published5.dist_lt_of_mem_ball`: the distance of two points of the round unit sphere is at least
  their distance in the Euclidean space.
* `Published5.neg_notMem_ball`: so the distance of antipodal points is at least two.
-/

open scoped Manifold ContDiff
open Bundle MeasureTheory Metric Set

namespace Published5

open Riemannian

/-- A point of the round unit sphere at a distance less than `r` from `x` is also at a distance less
than `r` in the Euclidean space. -/
theorem dist_lt_of_mem_ball {n : ℕ} {x y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1} {r : ℝ}
    (h : y ∈ Riemannian.ball (sphereRoundMetric n) x r) :
    dist (x : EuclideanSpace ℝ (Fin (n + 1))) y < r := by
  have := Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n + 1))
  let _ : RiemannianBundle (fun x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
    TangentSpace (𝓡 n) x) := ⟨(sphereRoundMetric n).toRiemannianMetric⟩
  obtain ⟨γ, h0, h1, hγ, hl⟩ := Manifold.exists_lt_of_riemannianEDist_lt
    (h : Manifold.riemannianEDist (𝓡 n) x y < ENNReal.ofReal r)
  have hs := contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n) (m := 1)
  have h2 : edist (x : EuclideanSpace ℝ (Fin (n + 1))) y ≤ Manifold.pathELength (𝓡 n) γ 0 1 := by
    rw [IsRiemannianManifold.out (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))))]
    refine (Manifold.riemannianEDist_le_pathELength (hs.comp_contMDiffOn hγ)
      (congrArg Subtype.val h0)
      (congrArg Subtype.val h1) zero_le_one).trans ?_
    rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo,
      Manifold.pathELength_eq_lintegral_mfderiv_Ioo]
    refine setLIntegral_mono' measurableSet_Ioo fun t ht => le_of_eq ?_
    have ht' : MDifferentiableAt 𝓘(ℝ) (𝓡 n) γ t :=
      (hγ.contMDiffAt (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt one_ne_zero
    rw [mfderiv_comp t (hs.mdifferentiable one_ne_zero _) ht', enorm_tangentSpace_vectorSpace,
      enorm_tangentSpace_eq, sphereRoundMetric_inner]
    exact (ofReal_norm (E := EuclideanSpace ℝ (Fin (n + 1))) _).symm.trans
      (congrArg ENNReal.ofReal (norm_eq_sqrt_real_inner (F := EuclideanSpace ℝ (Fin (n + 1))) _))
  have h3 := h2.trans_lt hl
  rw [edist_dist] at h3
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).1 h3

/-- The distance of antipodal points of the round unit sphere is at least two. -/
theorem neg_notMem_ball {n : ℕ} (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) {r : ℝ}
    (hr : r ≤ 2) : -x ∉ Riemannian.ball (sphereRoundMetric n) x r := by
  intro h
  have h1 := dist_lt_of_mem_ball h
  rw [coe_neg_sphere, dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul,
    mem_sphere_zero_iff_norm.1 x.2, mul_one, Real.norm_two] at h1
  exact hr.not_gt h1

/-- The three-sphere is connected. -/
theorem connectedSpace_sphere :
    ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1) :=
  isConnected_iff_connectedSpace.1 <| isConnected_sphere (by simp [← Module.finrank_eq_rank]) _
    zero_le_one

end Published5
