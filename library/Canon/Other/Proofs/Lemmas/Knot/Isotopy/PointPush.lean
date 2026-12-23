import Canon.Other.Proofs.Lemmas.Knot.Isotopy.Compact
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Pushing a point inside an open set

In a connected open set of space any point is carried to any other by an ambient isotopy whose
last map fixes every point outside the set.

## Main statements

* `Canon.AmbientIsotopy.exists_apply_eq_of_isPreconnected`
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Metric

namespace Canon.AmbientIsotopy

/-- In a connected open set any point is carried to any other by an isotopy whose last map is the
identity off the set. -/
theorem exists_apply_eq_of_isPreconnected {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U)
    (hc : IsPreconnected U) {a b : EuclideanSpace ℝ (Fin 3)} (ha : a ∈ U) (hb : b ∈ U) :
    ∃ ψ : AmbientIsotopy, ψ.toFun 1 a = b ∧ ∀ x ∉ U, ψ.toFun 1 x = x := by
  refine hc.induction₂' (fun x y => ∃ ψ : AmbientIsotopy, ψ.toFun 1 x = y ∧
      ∀ z ∉ U, ψ.toFun 1 z = z)
    (fun z hz => ?_) (fun x y w _ _ _ ⟨T, hT, hT'⟩ ⟨S, hS, hS'⟩ => ⟨T.trans S,
      show S.toFun 1 (T.toFun 1 x) = w by rw [hT, hS], fun u hu =>
      show S.toFun 1 (T.toFun 1 u) = u by rw [hT' u hu, hS' u hu]⟩) ha hb
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU z hz
  let g : ContDiffBump z := ⟨r / 3, r / 2, by positivity, by linarith⟩
  obtain ⟨C, hC⟩ := ((g.contDiff (n := ⊤)).continuous_fderiv
    (by simp)).bounded_above_of_compact_support (g.hasCompactSupport.fderiv ℝ)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC z)
  refine nhdsWithin_le_nhds ?_
  filter_upwards [closedBall_mem_nhds z (show (0 : ℝ) < 1 / (2 * (C + 1)) by positivity)] with v hv
  rw [mem_closedBall, dist_eq_norm] at hv
  obtain ⟨ψ, hψ, -⟩ := exists_compactEnd_of_small (X := fun q => g q • (v - z))
    (g.contDiff.smul contDiff_const) g.hasCompactSupport.smul_right fun q => by
      rw [← NNReal.coe_le_coe, coe_nnnorm,
        fderiv_smul_const (g.contDiffAt (n := ⊤) |>.differentiableAt (by simp)),
        ContinuousLinearMap.norm_smulRight_apply]
      calc ‖fderiv ℝ g q‖ * ‖v - z‖ ≤ (C + 1) * (1 / (2 * (C + 1))) :=
            mul_le_mul ((hC q).trans (by linarith)) hv (norm_nonneg _) (by positivity)
        _ = ((1 / 2 : NNReal) : ℝ) := by push_cast; field_simp
  have hzv : ψ.toFun 1 z = v := by
    rw [hψ, g.one_of_mem_closedBall (mem_closedBall_self (by positivity)), one_smul,
      add_sub_cancel]
  have hoff : ∀ u ∉ U, ψ.toFun 1 u = u := fun u hu => by
    rw [hψ, g.zero_of_le_dist, zero_smul, add_zero]
    by_contra hlt
    rw [not_le] at hlt
    exact hu (hball (mem_ball.2 (lt_trans hlt (by show r / 2 < r; linarith))))
  refine ⟨⟨ψ, hzv, hoff⟩, ψ.symm, ?_, fun u hu => ?_⟩
  · show ψ.invFun 1 v = z
    rw [← hzv, ψ.left_inv]
  · show ψ.invFun 1 u = u
    conv_lhs => rw [← hoff u hu]
    exact ψ.left_inv 1 u

end Canon.AmbientIsotopy

end
