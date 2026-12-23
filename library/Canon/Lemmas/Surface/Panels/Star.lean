/-
The coordinate at a boundary point of a gluing of panels: the sectors around it, rooted.
-/
import Canon.Lemmas.Surface.Panels.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Coordinates at a boundary point

The sectors at the spots of one point follow each other around it, the forward ray of each at
the place of the backward ray of the next.  Their quarter turns make an even number `2 p`, and
the branches of the power `2 / p` of the coordinates of the sectors fit together.  This is a
coordinate centred at the point, whose `p`-th power is the square of the coordinate of each
panel.

These are auxiliary definitions for the proof of the classification of mapping classes; none of
them is a notion of a source.

* `Surface.Panels.period`, `Surface.Panels.turns`, `Surface.Panels.prongs`.
* `Surface.Panels.value`: the branch on each sector.
-/

noncomputable section

open Set Filter Complex
open scoped Topology Real

namespace Surface

namespace Panels

variable {D : Type} [TopologicalSpace D] (P : Panels D) (u₀ : P.Spot)

/-- The spots after `u₀` around its point. -/
def seq (k : ℕ) : P.Spot :=
  P.succ^[k] u₀

/-- The number of spots around the point of `u₀`. -/
def period : ℕ :=
  Function.minimalPeriod P.succ u₀

/-- The quarter turns of the sectors of the spots `1` to `k`. -/
def turns (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, P.quarters (P.seq u₀ (i + 1))

/-- Half the number of quarter turns around the point. -/
def prongs : ℕ :=
  P.turns u₀ (P.period u₀) / 2

/-- The power of the coordinate. -/
def power : ℝ :=
  2 / P.prongs u₀

/-- The branch of the coordinate on the sector of a spot. -/
def value (k : ℕ) (z : ℂ) : ℂ :=
  exp (P.power u₀ * (arg (P.dir u₀) + π / 2 - P.turns u₀ k * (π / 2)) * I) *
    (-I * P.coord (P.seq u₀ k) z) ^ (P.power u₀ : ℂ)

theorem seq_succ (k : ℕ) : P.seq u₀ (k + 1) = P.succ (P.seq u₀ k) :=
  Function.iterate_succ_apply' _ _ _

theorem seq_period : P.seq u₀ (P.period u₀) = u₀ :=
  Function.iterate_minimalPeriod

theorem seq_add_period (k : ℕ) : P.seq u₀ (k + P.period u₀) = P.seq u₀ k := by
  simp [seq, Function.iterate_add_apply, period, Function.iterate_minimalPeriod]

theorem seq_mod (k : ℕ) : P.seq u₀ (k % P.period u₀) = P.seq u₀ k :=
  Function.iterate_mod_minimalPeriod_eq

theorem turns_succ (k : ℕ) :
    P.turns u₀ (k + 1) = P.turns u₀ k + P.quarters (P.seq u₀ (k + 1)) :=
  Finset.sum_range_succ _ k

theorem turns_add_period (k : ℕ) :
    P.turns u₀ (k + P.period u₀) = P.turns u₀ k + P.turns u₀ (P.period u₀) := by
  induction k with
  | zero => simp [turns]
  | succ k ih =>
    have : P.seq u₀ (k + P.period u₀ + 1) = P.seq u₀ (k + 1) := by
      rw [add_right_comm, seq_add_period]
    rw [add_right_comm, turns_succ, turns_succ, ih, this]
    ring

theorem dir_seq_sq (k : ℕ) :
    P.dir (P.seq u₀ k) ^ 2 = P.dir u₀ ^ 2 * (-1) ^ P.turns u₀ k := by
  induction k with
  | zero => simp [seq, turns]
  | succ k ih =>
    have h := P.parallel _ _ (P.glues_succ (P.seq u₀ k))
    rw [← seq_succ, ih] at h
    rw [turns_succ, pow_add, ← mul_assoc, h, PanelShape.backDir, mul_pow, mul_assoc,
      ← pow_mul, mul_comm (P.quarters _) 2, pow_mul, I_sq, ← mul_pow]
    simp

theorem even_turns_period : Even (P.turns u₀ (P.period u₀)) := by
  have h := P.dir_seq_sq u₀ (P.period u₀)
  rw [seq_period] at h
  have h' : ((-1 : ℂ)) ^ P.turns u₀ (P.period u₀) = 1 :=
    mul_left_cancel₀ (pow_ne_zero 2 (P.dir_ne_zero u₀)) (by rw [mul_one]; exact h.symm)
  exact (neg_one_pow_eq_one_iff_even (by norm_num)).1 h'

theorem two_mul_prongs : 2 * P.prongs u₀ = P.turns u₀ (P.period u₀) :=
  Nat.two_mul_div_two_of_even (P.even_turns_period u₀)

/-- The branches in polar coordinates. -/
theorem value_polar {k : ℕ} {z : ℂ} {r ψ : ℝ} (hr : 0 < r) (h0 : 0 ≤ ψ) (h1 : ψ ≤ π)
    (hz : P.coord (P.seq u₀ k) z = r * exp (ψ * I)) :
    P.value u₀ k z = exp (P.power u₀ *
      (Real.log r + (arg (P.dir u₀) - P.turns u₀ k * (π / 2) + ψ : ℝ) * I)) := by
  have hrot : -I * P.coord (P.seq u₀ k) z = exp ((Real.log r : ℂ) + (ψ - π / 2 : ℝ) * I) := by
    rw [hz, exp_add, ← ofReal_exp, Real.exp_log hr]
    push_cast
    rw [sub_mul, exp_sub, exp_pi_div_two_mul_I]
    field_simp
    ring_nf
    simp
  rw [value, hrot, cpow_def_of_ne_zero (exp_ne_zero _), log_exp, ← exp_add]
  · congr 1
    push_cast
    ring
  · simp
    linarith [Real.pi_pos]
  · simp
    linarith [Real.pi_pos]

theorem norm_value (k : ℕ) (z : ℂ) :
    ‖P.value u₀ k z‖ = ‖z - P.edge (P.seq u₀ k)‖ ^ P.power u₀ := by
  rw [value, norm_mul, norm_cpow_real, norm_exp]
  simp [PanelShape.coord, P.norm_dir]

variable [Finite D] [DiscreteTopology D]

theorem pt_seq (k : ℕ) : P.pt (P.spotPoint (P.seq u₀ k)) = P.pt (P.spotPoint u₀) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [seq_succ, P.pt_spotPoint_succ, ih]

theorem period_pos : 0 < P.period u₀ := by
  refine Function.minimalPeriod_pos_of_mem_periodicPts ?_
  obtain ⟨i, j, hne, hij⟩ := Finite.exists_ne_map_eq_of_infinite
    (α := ℕ) (β := (P.finite_spotsAt (P.pt (P.spotPoint u₀))).toFinset)
    fun k => ⟨P.seq u₀ k, (P.finite_spotsAt _).mem_toFinset.2 (P.pt_seq u₀ k)⟩
  have hij : P.succ^[i] u₀ = P.succ^[j] u₀ := congrArg Subtype.val hij
  wlog h : i < j generalizing i j with H
  · exact H j i hne.symm (Subtype.ext (hij.symm : P.seq u₀ j = P.seq u₀ i)) hij.symm
      (lt_of_le_of_ne (not_lt.1 h) hne.symm)
  refine Function.mk_mem_periodicPts (n := j - i) (by omega) ?_
  rw [Function.IsPeriodicPt, Function.IsFixedPt]
  apply P.injective_succ.iterate i
  rw [← Function.iterate_add_apply, Nat.add_sub_cancel' h.le, hij]

theorem prongs_pos : 0 < P.prongs u₀ := by
  have h1 : P.period u₀ ≤ P.turns u₀ (P.period u₀) := by
    calc P.period u₀ = ∑ _i ∈ Finset.range (P.period u₀), 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => P.quarters_pos _
  have h2 := P.two_mul_prongs u₀
  have := P.period_pos u₀
  omega

theorem power_pos : 0 < P.power u₀ := by
  have := P.prongs_pos u₀
  rw [power]
  positivity

theorem power_mul_prongs : P.power u₀ * P.prongs u₀ = 2 := by
  have := P.prongs_pos u₀
  rw [power, div_mul_cancel₀]
  exact_mod_cast this.ne'

theorem value_add_period (k : ℕ) (z : ℂ) :
    P.value u₀ (k + P.period u₀) z = P.value u₀ k z := by
  rw [value, value, seq_add_period, turns_add_period, ← P.two_mul_prongs u₀]
  congr 1
  refine exp_eq_exp_iff_exists_int.2 ⟨-1, ?_⟩
  have h : (P.power u₀ : ℂ) * P.prongs u₀ = 2 := by exact_mod_cast P.power_mul_prongs u₀
  push_cast
  linear_combination -((π : ℂ) * I) * h

theorem value_mod (k : ℕ) (z : ℂ) : P.value u₀ (k % P.period u₀) z = P.value u₀ k z := by
  conv_rhs => rw [← Nat.mod_add_div k (P.period u₀)]
  generalize k / P.period u₀ = n
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, ← add_assoc, value_add_period, ih]

theorem value_congr {k l : ℕ} (h : P.seq u₀ k = P.seq u₀ l) (z : ℂ) :
    P.value u₀ k z = P.value u₀ l z := by
  rw [← P.value_mod u₀ k, ← P.value_mod u₀ l]
  rw [← P.seq_mod u₀ k, ← P.seq_mod u₀ l] at h
  have e : k % P.period u₀ = l % P.period u₀ :=
    (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (f := P.succ) (x := u₀)
      (Nat.mod_lt _ (P.period_pos u₀)) (Nat.mod_lt _ (P.period_pos u₀))).1 h
  rw [e]

theorem value_edge (k : ℕ) : P.value u₀ k (P.edge (P.seq u₀ k)) = 0 := by
  simp [value, PanelShape.coord, zero_cpow (ofReal_ne_zero.2 (P.power_pos u₀).ne')]

/-- The power of a branch is the square of the coordinate of the panel. -/
theorem value_pow (k : ℕ) (z : ℂ) :
    P.value u₀ k z ^ P.prongs u₀ = (z - P.edge (P.seq u₀ k)) ^ 2 := by
  have hs : (P.prongs u₀ : ℂ) * P.power u₀ = 2 := by
    rw [mul_comm]
    exact_mod_cast P.power_mul_prongs u₀
  rw [value, mul_pow, ← cpow_nat_mul, hs, ← exp_nat_mul, cpow_two]
  have he : exp ((P.prongs u₀ : ℂ) * ((P.power u₀ : ℂ) *
      (arg (P.dir u₀) + π / 2 - P.turns u₀ k * (π / 2)) * I)) =
        -(P.dir u₀ ^ 2 * (-1) ^ P.turns u₀ k) := by
    rw [show (P.prongs u₀ : ℂ) * ((P.power u₀ : ℂ) *
      (arg (P.dir u₀) + π / 2 - P.turns u₀ k * (π / 2)) * I) =
        ((2 : ℕ) : ℂ) * (arg (P.dir u₀) * I) + π * I - (P.turns u₀ k : ℕ) * (π * I) by
      push_cast
      linear_combination
        ((arg (P.dir u₀) : ℂ) + π / 2 - P.turns u₀ k * (π / 2)) * I * hs,
      exp_sub, exp_add, exp_nat_mul, exp_nat_mul, exp_pi_mul_I]
    have h := norm_mul_exp_arg_mul_I (P.dir u₀)
    rw [P.norm_dir, ofReal_one, one_mul] at h
    rw [h, div_eq_mul_inv, ← inv_pow]
    norm_num
  have hd := P.dir_seq_sq u₀ k
  rw [he, PanelShape.coord, ← hd, mul_pow, div_pow, neg_sq, I_sq]
  have h0 := P.dir_ne_zero (P.seq u₀ k)
  field_simp

theorem continuousAt_value {k : ℕ} {z : ℂ} (hz : 0 ≤ (P.coord (P.seq u₀ k) z).im) :
    ContinuousAt (P.value u₀ k) z := by
  refine continuousAt_const.mul ?_
  refine ContinuousAt.comp (g := fun w : ℂ => w ^ (P.power u₀ : ℂ)) ?_ ?_
  · exact continuousAt_cpow_const_of_re_pos (Or.inl (by simpa using hz))
      (by simpa using P.power_pos u₀)
  · unfold PanelShape.coord
    fun_prop

omit [Finite D] [DiscreteTopology D] in
/-- The forward ray of a spot and the backward ray of the next one have one value. -/
theorem value_ray_succ (k : ℕ) {t : ℝ} (ht : 0 < t) :
    P.value u₀ k (P.edge (P.seq u₀ k) + t * P.dir (P.seq u₀ k)) =
      P.value u₀ (k + 1) (P.edge (P.seq u₀ (k + 1)) + t * P.backDir (P.seq u₀ (k + 1))) := by
  set q := P.quarters (P.seq u₀ (k + 1))
  have hq : (q : ℝ) * (π / 2) ≤ π := by
    have : (q : ℝ) ≤ 2 := by exact_mod_cast P.quarters_le _
    nlinarith [Real.pi_pos]
  rw [P.value_polar u₀ ht le_rfl Real.pi_nonneg
      (by simp [P.coord_ray, P.dir_ne_zero]),
    P.value_polar u₀ ht (by positivity) hq (by
      rw [P.coord_ray, PanelShape.backDir, mul_div_cancel_left₀ _ (P.dir_ne_zero _)]
      push_cast
      rw [mul_assoc, exp_nat_mul, exp_pi_div_two_mul_I]),
    turns_succ]
  congr 1
  push_cast
  ring

end Panels

end Surface

end
