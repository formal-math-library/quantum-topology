/-
Different functions with the same sublevel ball.
-/
import Canon.Lemmas.Manifold.SupportedHomogeneity
import Canon.Lemmas.Published5.Cerf.Ball
import Canon.Lemmas.Published5.MappedLink

/-!
# Other functions of attaching links

The function of an attaching link in the boundary of the unit ball can be replaced by another one
with the same ball.

## Main results

* `Published5.Cerf.Ball.exists_cut_ne`: the same solid tori with another function.
-/

open Manifold Metric

namespace Published5.Cerf.Ball

/-- An attaching link in the boundary of the unit ball has the same part below the level and the
same solid tori as one with another function: push the centre of the ball aside. -/
theorem exists_cut_ne {L : AttachingLink (EuclideanSpace ℝ (Fin 4))}
    (hL : L.cut = emptyLink.cut) : ∃ L' : AttachingLink (EuclideanSpace ℝ (Fin 4)),
      L'.cut ≠ L.cut ∧ (∀ x, L'.cut x ≤ 0 ↔ L.cut x ≤ 0) ∧
      ∃ σ : Fin L.numTubes ≃ Fin L'.numTubes, ∀ i p, L'.tube (σ i) p = L.tube i p := by
  let y : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 (1 / 2)
  have hy : ‖y‖ = 1 / 2 := by simp [y]
  obtain ⟨ψ, -, -, -, h3, K, -, hK, h4⟩ := exists_supported_isotopy_apply_eq
    (isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin 4))) (ε := 1)) (convex_ball _ _).isPreconnected
    (mem_ball_self one_pos) (y := y) (by rw [mem_ball_zero_iff, hy]; norm_num)
  have hc (x : EuclideanSpace ℝ (Fin 4)) : L.cut x = ‖x‖ ^ 2 - 1 := congrFun hL x
  have hfix (x : EuclideanSpace ℝ (Fin 4)) (hx : 1 ≤ ‖x‖) : ψ 1 x = x :=
    h4 1 x fun h => not_lt.2 hx (mem_ball_zero_iff.1 (hK h))
  have hcut (x) : (L.map (ψ 1)).cut (ψ 1 x) = L.cut x := congrArg L.cut ((ψ 1).symm_apply_apply x)
  refine ⟨L.map (ψ 1), fun h => ?_, fun x => ?_, Equiv.refl _, fun i p => hfix _
    (norm_eq_one (hL ▸ L.isTubeFamily.apply_eq_zero i p)).ge⟩
  · have h5 := hcut 0
    rw [h3, h, hc, hc, hy] at h5
    norm_num at h5
  · obtain ⟨z, rfl⟩ : ∃ z, ψ 1 z = x := ⟨_, (ψ 1).apply_symm_apply x⟩
    rw [hcut]
    by_cases hz : 1 ≤ ‖z‖
    · rw [hfix z hz]
    · have h5 : ‖ψ 1 z‖ < 1 := by
        by_contra h
        exact hz ((ψ 1).injective (hfix _ (not_lt.1 h)) ▸ not_lt.1 h)
      rw [hc, hc]
      constructor <;> intro <;> nlinarith [norm_nonneg (ψ 1 z), norm_nonneg z, not_le.1 hz]

end Published5.Cerf.Ball
