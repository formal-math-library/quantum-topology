import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Tubes about curves that wind twice

For odd `k` the curve `z ↦ (z ^ 2, r z ^ k)` of `S¹ × ℂ` is embedded and has an open tube.
-/

noncomputable section

open Topology Real

namespace Canon

lemma isOpenMap_circle_sq : IsOpenMap fun z : Circle => z ^ 2 := fun s hs => by
  have h2 : IsOpenMap fun t : ℝ => 2 * t := (Homeomorph.mulLeft₀ (2 : ℝ) two_ne_zero).isOpenMap
  convert Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap _
    (h2 _ (hs.preimage Circle.exp.continuous)) using 1
  ext z
  simp only [Set.mem_image, Set.mem_preimage]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨a, rfl⟩ : ∃ a, Circle.exp a = w := ⟨_, Circle.exp_arg w⟩
    exact ⟨2 * a, ⟨a, hw, rfl⟩, by rw [two_mul, Circle.exp_add, sq]⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨_, ha, by rw [two_mul, Circle.exp_add, sq]⟩

/-- An open tube about the curve `z ↦ (z ^ 2, r z ^ k)`, which for odd `k` winds twice. -/
def twoStrandTubeMap (r : ℝ) (k : ℕ) (p : Circle × ℂ) : Circle × ℂ :=
  (p.1 ^ 2, (r : ℂ) * (p.1 : ℂ) ^ k + OpenPartialHomeomorph.univBall (0 : ℂ) (1 / 8) p.2)

lemma norm_univBall_lt (w : ℂ) :
    ‖OpenPartialHomeomorph.univBall (0 : ℂ) (1 / 8) w‖ < 1 / 8 := by
  have h := (OpenPartialHomeomorph.univBall (0 : ℂ) (1 / 8)).map_source (x := w) (by simp)
  rwa [OpenPartialHomeomorph.univBall_target _ (by norm_num), mem_ball_zero_iff] at h

lemma isOpenEmbedding_twoStrandTubeMap {r : ℝ} {k : ℕ} (hr : 1 / 8 ≤ r) (hk : Odd k) :
    IsOpenEmbedding (twoStrandTubeMap r k) := by
  have hu : IsOpenEmbedding (OpenPartialHomeomorph.univBall (0 : ℂ) (1 / 8)) :=
    (OpenPartialHomeomorph.univBall (0 : ℂ) (1 / 8)).isOpenEmbedding (by simp)
  let shear : Circle × ℂ ≃ₜ Circle × ℂ :=
    { toFun := fun p => (p.1, (r : ℂ) * (p.1 : ℂ) ^ k + p.2)
      invFun := fun p => (p.1, p.2 - (r : ℂ) * (p.1 : ℂ) ^ k)
      left_inv := fun p => Prod.ext rfl (by simp)
      right_inv := fun p => Prod.ext rfl (by simp)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hcomp : twoStrandTubeMap r k =
      Prod.map (fun z : Circle => z ^ 2) id ∘ shear ∘
        Prod.map id (OpenPartialHomeomorph.univBall (0 : ℂ) (1 / 8)) := rfl
  refine .of_continuous_injective_isOpenMap (by
    rw [hcomp]
    exact (((continuous_pow 2).prodMap continuous_id).comp shear.continuous).comp
      (continuous_id.prodMap hu.continuous)) ?_ ?_
  · rintro ⟨z, w⟩ ⟨z', w'⟩ e
    simp only [twoStrandTubeMap, Prod.mk.injEq] at e
    have hs := congrArg (fun u : Circle => (u : ℂ)) e.1
    simp only [sq, Circle.coe_mul, mul_self_eq_mul_self_iff] at hs
    rcases hs with hs | hs
    · rw [hs, add_right_inj] at e
      exact Prod.ext (Circle.coe_injective hs) (hu.injective e.2)
    · exfalso
      have h1 := norm_univBall_lt w
      have h2 := norm_univBall_lt w'
      have he : (2 * r : ℂ) * (z' : ℂ) ^ k = OpenPartialHomeomorph.univBall (0 : ℂ) (1 / 8) w -
          OpenPartialHomeomorph.univBall (0 : ℂ) (1 / 8) w' := by
        have := e.2
        rw [hs, hk.neg_pow] at this
        linear_combination -this
      have := norm_sub_le (OpenPartialHomeomorph.univBall (0 : ℂ) (1 / 8) w)
        (OpenPartialHomeomorph.univBall (0 : ℂ) (1 / 8) w')
      rw [← he, norm_mul, norm_mul, norm_pow, Circle.norm_coe, one_pow, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : (0 : ℝ) < r)] at this
      norm_num at this
      linarith
  · rw [hcomp]
    exact (isOpenMap_circle_sq.prodMap IsOpenMap.id).comp
      (shear.isOpenMap.comp (IsOpenMap.id.prodMap hu.isOpenMap))

end Canon

end
