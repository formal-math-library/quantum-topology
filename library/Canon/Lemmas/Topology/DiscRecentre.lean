/-
Homeomorphisms of the closed disc moving the centre and a boundary point.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Recentring the closed disc

Some homeomorphism of the closed unit disc sends the centre to a given interior point and `1` to
a given point of the circle, and keeps the circle.

* `Complex.exists_homeomorph_closedBall_recentre`.
-/

open Metric Set ComplexConjugate

namespace Complex

/-- The fractional linear map of the disc sending `0` to `a`. -/
private noncomputable def recentre (a x : ℂ) : ℂ :=
  (x + a) / (1 + conj a * x)

/-- The denominator of the fractional linear map vanishes nowhere on the closed disc. -/
private theorem one_add_conj_mul_ne_zero {a x : ℂ} (ha : ‖a‖ < 1) (hx : ‖x‖ ≤ 1) :
    1 + conj a * x ≠ 0 := fun h => by
  have h1 : ‖conj a * x‖ = 1 := by rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one]
  rw [norm_mul, RCLike.norm_conj] at h1
  nlinarith [norm_nonneg a, norm_nonneg x]

/-- The fractional linear map keeps the closed disc and its circle. -/
private theorem norm_recentre_le {a x : ℂ} (ha : ‖a‖ < 1) (hx : ‖x‖ ≤ 1) :
    ‖recentre a x‖ ≤ 1 ∧ (‖recentre a x‖ = 1 ↔ ‖x‖ = 1) := by
  have hne := one_add_conj_mul_ne_zero ha hx
  have key : ‖1 + conj a * x‖ ^ 2 - ‖x + a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖x‖ ^ 2) := by
    simp only [Complex.sq_norm, normSq_apply, add_re, add_im, one_re, one_im, mul_re, mul_im,
      conj_re, conj_im]
    ring
  have hpos : 0 < ‖1 + conj a * x‖ := norm_pos_iff.2 hne
  have h1 : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  rw [recentre, norm_div, div_le_one hpos, div_eq_one_iff_eq hpos.ne']
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · have : 0 ≤ (1 - ‖a‖ ^ 2) * (1 - ‖x‖ ^ 2) := mul_nonneg h1.le (by nlinarith [norm_nonneg x])
    nlinarith [norm_nonneg (x + a)]
  · rw [h, sub_self] at key
    rcases mul_eq_zero.1 key.symm with h2 | h2
    · exact absurd h2 h1.ne'
    · nlinarith [norm_nonneg x]
  · rw [h, one_pow, sub_self, mul_zero] at key
    nlinarith [norm_nonneg (x + a)]

/-- The map for `-a` undoes the map for `a`. -/
private theorem recentre_neg_recentre {a x : ℂ} (ha : ‖a‖ < 1) (hx : ‖x‖ ≤ 1) :
    recentre (-a) (recentre a x) = x := by
  have hne := one_add_conj_mul_ne_zero ha hx
  have h2 := one_add_conj_mul_ne_zero (a := -a) (by rwa [norm_neg]) (norm_recentre_le ha hx).1
  have hw : recentre a x * (1 + conj a * x) = x + a := div_mul_cancel₀ _ hne
  rw [recentre, div_eq_iff h2, map_neg]
  linear_combination hw

/-- The fractional linear map is continuous on the closed disc. -/
private theorem continuousOn_recentre {a : ℂ} (ha : ‖a‖ < 1) :
    ContinuousOn (recentre a) (closedBall 0 1) :=
  (by fun_prop : ContinuousOn (fun x : ℂ => x + a) (closedBall 0 1)).div (by fun_prop)
    fun _ hx => one_add_conj_mul_ne_zero ha (mem_closedBall_zero_iff.1 hx)

/-- **Recentring the closed disc.** -/
theorem exists_homeomorph_closedBall_recentre {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ = 1) :
    ∃ h : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1,
      (∀ x : closedBall (0 : ℂ) 1, (x : ℂ) = 0 → (h x : ℂ) = a) ∧
      (∀ x : closedBall (0 : ℂ) 1, (x : ℂ) = 1 → (h x : ℂ) = z) ∧
      ∀ x : closedBall (0 : ℂ) 1, ‖(h x : ℂ)‖ = 1 ↔ ‖(x : ℂ)‖ = 1 := by
  have ha' : ‖-a‖ < 1 := by rwa [norm_neg]
  set u := recentre (-a) z with hudef
  have hu : ‖u‖ = 1 := (norm_recentre_le ha' hz.le).2.2 hz
  have hu0 : conj u * u = 1 := by
    rw [mul_comm, mul_conj', hu]
    norm_num
  have hmul : ∀ x : closedBall (0 : ℂ) 1, ‖u * x‖ ≤ 1 := fun x => by
    rw [norm_mul, hu, one_mul]
    exact mem_closedBall_zero_iff.1 x.2
  have hle : ∀ x : closedBall (0 : ℂ) 1, ‖(x : ℂ)‖ ≤ 1 := fun x => mem_closedBall_zero_iff.1 x.2
  refine ⟨{
    toFun := fun x => ⟨recentre a (u * x),
      mem_closedBall_zero_iff.2 (norm_recentre_le ha (hmul x)).1⟩
    invFun := fun y => ⟨conj u * recentre (-a) y, mem_closedBall_zero_iff.2 (by
      rw [norm_mul, RCLike.norm_conj, hu, one_mul]
      exact (norm_recentre_le ha' (hle y)).1)⟩
    left_inv := fun x => Subtype.ext (by
      show conj u * recentre (-a) (recentre a (u * x)) = x
      rw [recentre_neg_recentre ha (hmul x), ← mul_assoc, hu0, one_mul])
    right_inv := fun y => Subtype.ext (by
      show recentre a (u * (conj u * recentre (-a) y)) = y
      rw [← mul_assoc, mul_comm u, hu0, one_mul]
      simpa using recentre_neg_recentre ha' (hle y))
    continuous_toFun := ((continuousOn_recentre ha).comp_continuous (by fun_prop)
      fun x => mem_closedBall_zero_iff.2 (hmul x)).subtype_mk _
    continuous_invFun := (continuous_const.mul ((continuousOn_recentre ha').comp_continuous
      continuous_subtype_val fun x => x.2)).subtype_mk _ }, ?_, ?_, fun x => ?_⟩
  · intro x hx
    show recentre a (u * x) = a
    simp [recentre, hx]
  · intro x hx
    show recentre a (u * x) = z
    rw [hx, mul_one, hudef]
    simpa using recentre_neg_recentre ha' hz.le
  · show ‖recentre a (u * x)‖ = 1 ↔ _
    rw [(norm_recentre_le ha (hmul x)).2, norm_mul, hu, one_mul]

end Complex
