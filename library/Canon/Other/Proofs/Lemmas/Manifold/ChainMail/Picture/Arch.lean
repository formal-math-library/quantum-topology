import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# An arch over two vertical legs

Nested smooth arches about a point: the radius and the parameter are smooth coordinates off the
centre, and outside the middle third of the parameter the arches are vertical lines.

## Main definitions

* `Canon.ChainMail.archTurn`, `Canon.ChainMail.archRise`: the unit arch;
* `Canon.ChainMail.archPoint`: the point with a radius, a depth and a parameter.

## Main results

* `Canon.ChainMail.arch_injective`, `Canon.ChainMail.archPoint_inj`,
  `Canon.ChainMail.cross_arch_pos`.
-/

open Set Real
open scoped ContDiff

noncomputable section

namespace Canon.ChainMail

/-- The horizontal coordinate of the unit arch. -/
def archTurn (t : ℝ) : ℝ := 2 * smoothTransition ((t + 1) / 2) - 1

/-- The vertical coordinate of the unit arch. -/
def archRise (t : ℝ) : ℝ := -(t * archTurn t) + 1 - archTurn t ^ 2

theorem archTurn_of_one_le {t : ℝ} (h : 1 ≤ t) : archTurn t = 1 := by
  rw [archTurn, smoothTransition.one_of_one_le (by linarith)]
  norm_num

theorem archTurn_of_le_neg_one {t : ℝ} (h : t ≤ -1) : archTurn t = -1 := by
  rw [archTurn, smoothTransition.zero_of_nonpos (by linarith)]
  norm_num

theorem archRise_of_one_le {t : ℝ} (h : 1 ≤ t) : archRise t = -t := by
  simp [archRise, archTurn_of_one_le h]

theorem archRise_of_le_neg_one {t : ℝ} (h : t ≤ -1) : archRise t = t := by
  simp [archRise, archTurn_of_le_neg_one h]

theorem abs_archTurn_le (t : ℝ) : |archTurn t| ≤ 1 := by
  rw [archTurn, abs_le]
  constructor <;>
    linarith [smoothTransition.nonneg ((t + 1) / 2), smoothTransition.le_one ((t + 1) / 2)]

theorem monotone_archTurn : Monotone archTurn := fun s t h => by
  have := smoothTransition.monotone (show (s + 1) / 2 ≤ (t + 1) / 2 by linarith)
  simp only [archTurn]
  linarith

theorem archTurn_pos_iff {t : ℝ} : 0 < archTurn t ↔ 0 < t := by
  have h0 : archTurn 0 = 0 := by
    norm_num [archTurn, smoothTransition_half]
  constructor
  · intro h
    by_contra! ht
    linarith [monotone_archTurn ht]
  · intro ht
    rcases le_total 1 t with h | h
    · rw [archTurn_of_one_le h]
      norm_num
    · have := smoothTransition_strictMonoOn (show (1 / 2 : ℝ) ∈ Icc 0 1 by norm_num)
        (show (t + 1) / 2 ∈ Icc (0 : ℝ) 1 from ⟨by linarith, by linarith⟩) (by linarith)
      rw [smoothTransition_half] at this
      rw [archTurn]
      linarith

theorem archTurn_neg_iff {t : ℝ} : archTurn t < 0 ↔ t < 0 := by
  constructor
  · intro h
    by_contra! ht
    have := monotone_archTurn ht
    norm_num [archTurn, smoothTransition_half] at this h
    linarith
  · intro ht
    rw [archTurn]
    linarith [smoothTransition_lt_half (show (t + 1) / 2 < 1 / 2 by linarith)]

/-- No ray from the centre meets the unit arch twice. -/
theorem arch_injective {r r' s t : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (hx : r * archTurn s = r' * archTurn t) (hy : r * archRise s = r' * archRise t) :
    r = r' ∧ s = t := by
  suffices hst : s = t by
    subst hst
    refine ⟨?_, rfl⟩
    rcases eq_or_ne (archTurn s) 0 with h | h
    · simpa [archRise, h] using hy
    · exact mul_right_cancel₀ h hx
  have zero : ∀ x, archTurn x = 0 → x = 0 := fun x h => by
    rcases lt_trichotomy x 0 with h' | h' | h'
    · linarith [archTurn_neg_iff.2 h']
    · exact h'
    · linarith [archTurn_pos_iff.2 h']
  rcases eq_or_ne (archTurn s) 0 with hs | hs
  · rw [hs, mul_zero, eq_comm, mul_eq_zero] at hx
    rw [zero s hs, zero t (hx.resolve_left hr'.ne')]
  have ht : archTurn t ≠ 0 := fun h => hs (by
    rw [h, mul_zero, mul_eq_zero] at hx
    exact hx.resolve_left hr.ne')
  have f : ∀ x, archTurn x ≠ 0 → archRise x / archTurn x = -x + (archTurn x)⁻¹ - archTurn x :=
    fun x hx => by rw [archRise]; field_simp
  have e : archRise s / archTurn s = archRise t / archTurn t := by
    rw [← mul_div_mul_left (archRise s) (archTurn s) hr.ne', hx, hy,
      mul_div_mul_left _ _ hr'.ne']
  rw [f s hs, f t ht] at e
  have key : ∀ x y, x < y → 0 < archTurn x * archTurn y →
      (archTurn y)⁻¹ ≤ (archTurn x)⁻¹ := fun x y h hxy => by
    have m := monotone_archTurn h.le
    have h₁ : archTurn x ≠ 0 := left_ne_zero_of_mul hxy.ne'
    have h₂ : archTurn y ≠ 0 := right_ne_zero_of_mul hxy.ne'
    refine sub_nonneg.1 ?_
    have : (archTurn x)⁻¹ - (archTurn y)⁻¹ =
        (archTurn y - archTurn x) / (archTurn x * archTurn y) := by
      field_simp
    rw [this]
    exact div_nonneg (by linarith) hxy.le
  have sign : 0 < archTurn s * archTurn t := by
    have : 0 < r * r' := mul_pos hr hr'
    have hm : r' * (archTurn s * archTurn t) = r * archTurn s ^ 2 := by
      linear_combination -archTurn s * hx
    have : 0 < r * archTurn s ^ 2 := by positivity
    nlinarith
  rcases lt_trichotomy s t with h | h | h
  · linarith [key s t h sign, monotone_archTurn h.le]
  · exact h
  · linarith [key t s h (mul_comm (archTurn s) _ ▸ sign), monotone_archTurn h.le]

theorem contDiff_archTurn : ContDiff ℝ ∞ archTurn := by
  unfold archTurn
  fun_prop

theorem contDiff_archRise : ContDiff ℝ ∞ archRise := by
  have := contDiff_archTurn
  unfold archRise
  fun_prop

/-- The unit arch runs clockwise round its centre, never along a ray. -/
theorem cross_arch_pos (t : ℝ) :
    0 < deriv archTurn t * archRise t - archTurn t * deriv archRise t := by
  have hd := (contDiff_archTurn.differentiable (by simp) t).hasDerivAt
  have hr : deriv archRise t =
      -(archTurn t + t * deriv archTurn t) - 2 * archTurn t * deriv archTurn t := by
    refine HasDerivAt.deriv ?_
    refine ((((hasDerivAt_id' t).mul hd).neg.add_const 1).sub (hd.pow 2)).congr_deriv ?_
    ring
  have hn : 0 ≤ deriv archTurn t := monotone_archTurn.deriv_nonneg
  have e : deriv archTurn t * archRise t - archTurn t * deriv archRise t =
      deriv archTurn t * (1 + archTurn t ^ 2) + archTurn t ^ 2 := by
    rw [hr, archRise]
    ring
  rw [e]
  rcases eq_or_ne t 0 with rfl | ht
  · have hat : HasDerivAt archTurn (2 * (2 * (1 / 2))) 0 := by
      have h := (HasDerivAt.comp (0 : ℝ)
        (show HasDerivAt smoothTransition 2 ((0 + 1) / 2) by
          norm_num; simpa using smoothTransition_hasDerivAt_half)
        (((hasDerivAt_id' (0 : ℝ)).add_const 1).div_const 2)).const_mul 2 |>.sub_const 1
      exact h.congr_deriv (by norm_num)
    rw [hat.deriv]
    positivity
  · have : archTurn t ≠ 0 := by
      rcases lt_or_gt_of_ne ht with h | h
      · exact (archTurn_neg_iff.2 h).ne
      · exact (archTurn_pos_iff.2 h).ne'
    positivity

/-- The point of the arch about `(c, H)` with the radius `r`, the depth `v` and the parameter
`t`. -/
def archPoint (c H r v t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[c + r * archTurn t, H + r * archRise t, v]

theorem archPoint_inj {c H r r' v v' s t : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (h : archPoint c H r v s = archPoint c H r' v' t) : r = r' ∧ v = v' ∧ s = t := by
  have e := fun i => congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p i) h
  have e₀ := e 0
  have e₁ := e 1
  have e₂ := e 2
  simp [archPoint] at e₀ e₁ e₂
  exact ⟨(arch_injective hr hr' e₀ e₁).1, e₂, (arch_injective hr hr' e₀ e₁).2⟩

end Canon.ChainMail

end
