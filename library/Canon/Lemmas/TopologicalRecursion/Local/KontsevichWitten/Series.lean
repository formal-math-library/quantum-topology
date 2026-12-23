/-
The solution of the loop equations without deformation, one point fixed.
-/
import Canon.Lemmas.TopologicalRecursion.Local.KontsevichWitten.Filtration

/-!
# The one-point series of the intersection numbers

The loop equation of level `j` gives the series `u j = (2 j + 1)!! ∂ j S` from the family itself,
with a gain of one in the order.  So there is exactly one family that solves all of these
equations; it has the degree of a derivative of the correlators.

## Main definitions

* `TopologicalRecursion.Local.wittenStep`: the right-hand sides of the equations.
* `TopologicalRecursion.Local.wittenSeries`: their solution.

## Main results

* `TopologicalRecursion.Local.wittenStep_wittenSeries`: it solves the equations.
* `TopologicalRecursion.Local.wittenSeries_mem_graded`: its degree.
-/

noncomputable section

namespace TopologicalRecursion.Local

open MvPowerSeries Finsupp

/-- The terms of genus zero with two labels and of genus one without labels. -/
def wittenBase (j : ℕ) : Series :=
  if j = 0 then (1 / 2 : ℂ) • (X (timeVar 0) * X (timeVar 0))
  else if j = 1 then (1 / 8 : ℂ) • hbar else 0

/-- The right-hand side of the loop equation of level `j`, for the family `u`. -/
def wittenStep (u : ℕ → Series) (j : ℕ) : Series :=
  (1 / 2 : ℂ) • (hbar * pairSum j (fun a b => oddDeriv a (u b)) +
    pairSum j fun a b => u a * u b) + shiftSum j u + wittenBase j

theorem wittenBase_mem_below (j : ℕ) : wittenBase j ∈ below 2 := by
  rw [wittenBase]
  split_ifs
  · exact Submodule.smul_mem _ _ (mul_mem_below (X_time_mem_below 0) (X_time_mem_below 0) le_rfl)
  · exact Submodule.smul_mem _ _ hbar_mem_below
  · exact zero_mem _

theorem wittenBase_mem_graded (j : ℕ) : wittenBase j ∈ graded (-(j : ℤ) - 2) := by
  rw [wittenBase]
  split_ifs with h0 h1
  · subst h0
    exact Submodule.smul_mem _ _
      (mul_mem_graded (X_time_mem_graded 0) (X_time_mem_graded 0) (by norm_num))
  · subst h1
    exact Submodule.smul_mem _ _ (by simpa using hbar_mem_graded)
  · exact zero_mem _

theorem wittenStep_mem_below {u : ℕ → Series} (hu : ∀ b, u b ∈ below 2) (j : ℕ) :
    wittenStep u j ∈ below 2 := by
  refine add_mem (add_mem (Submodule.smul_mem _ _ (add_mem ?_ ?_)) ?_) (wittenBase_mem_below j)
  · exact mul_mem_below hbar_mem_below (mem_below_zero _) le_rfl
  · exact pairSum_mem _ fun a b _ => mul_mem_below (hu a) (hu b) (by norm_num)
  · exact below_antitone (by norm_num) (shiftSum_mem_below j hu)

/-- The step gains one in the order. -/
theorem wittenStep_sub_mem_below {u v : ℕ → Series} {m : ℕ} (hu : ∀ b, u b ∈ below 2)
    (hv : ∀ b, v b ∈ below 2) (h : ∀ b, u b - v b ∈ below m) (j : ℕ) :
    wittenStep u j - wittenStep v j ∈ below (m + 1) := by
  have e : wittenStep u j - wittenStep v j =
      (1 / 2 : ℂ) • (hbar * pairSum j (fun a b => oddDeriv a (u b - v b)) +
        pairSum j (fun a b => (u a - v a) * u b + v a * (u b - v b))) +
      shiftSum j (fun x => u x - v x) := by
    have e1 : (fun a b => (u a - v a) * u b + v a * (u b - v b)) =
        fun a b => u a * u b - v a * v b := by
      funext a b
      ring
    rw [e1]
    simp only [wittenStep, map_sub, pairSum_sub, shiftSum_sub, mul_sub, smul_add, smul_sub]
    abel
  rw [e]
  refine add_mem (Submodule.smul_mem _ _ (add_mem ?_ ?_)) (shiftSum_mem_below j h)
  · cases m with
    | zero => exact mul_mem_below hbar_mem_below (mem_below_zero _) (by norm_num)
    | succ m => exact mul_mem_below hbar_mem_below (pairSum_mem _ fun a b _ =>
        oddDeriv_mem_below (h b) a) (by omega)
  · exact pairSum_mem _ fun a b _ => add_mem (mul_mem_below (h a) (hu b) (by omega))
      (mul_mem_below (hv a) (h b) (by omega))

/-- The iterates of the step. -/
def wittenStage (N : ℕ) : ℕ → Series :=
  wittenStep^[N] 0

theorem wittenStage_succ (N : ℕ) : wittenStage (N + 1) = wittenStep (wittenStage N) :=
  Function.iterate_succ_apply' _ _ _

theorem wittenStage_mem_below (N b : ℕ) : wittenStage N b ∈ below 2 := by
  induction N generalizing b with
  | zero => exact zero_mem _
  | succ N ih => rw [wittenStage_succ]; exact wittenStep_mem_below ih b

theorem wittenStage_sub_mem_below {N M : ℕ} (h : N ≤ M) (b : ℕ) :
    wittenStage M b - wittenStage N b ∈ below N := by
  have hstep : ∀ N b, wittenStage (N + 1) b - wittenStage N b ∈ below N := by
    intro N
    induction N with
    | zero => exact fun b => mem_below_zero _
    | succ N ih =>
      intro b
      rw [wittenStage_succ, wittenStage_succ N]
      exact wittenStep_sub_mem_below (fun b => by
        rw [← wittenStage_succ]; exact wittenStage_mem_below _ b) (wittenStage_mem_below N)
        (fun b => by rw [← wittenStage_succ]; exact ih b) b
  induction M, h using Nat.le_induction with
  | base => simp
  | succ M hM ih =>
    rw [← sub_add_sub_cancel (wittenStage (M + 1) b) (wittenStage M b)]
    exact add_mem (below_antitone hM (hstep M b)) ih

/-- The series `(2 j + 1)!! ∂ j S` of the intersection numbers. -/
def wittenSeries (j : ℕ) : Series :=
  fun n => coeff n (wittenStage (weight varOrder n + 1) j)

theorem coeff_wittenSeries (j : ℕ) (n : Var →₀ ℕ) :
    coeff n (wittenSeries j) = coeff n (wittenStage (weight varOrder n + 1) j) := by
  rw [coeff_apply]
  rfl

theorem wittenSeries_sub_stage_mem_below (N j : ℕ) :
    wittenSeries j - wittenStage N j ∈ below N := fun n hn => by
  have h := wittenStage_sub_mem_below (Nat.succ_le_of_lt hn) j n (Nat.lt_succ_self _)
  rw [map_sub] at h
  rw [map_sub, coeff_wittenSeries, ← neg_sub, h, neg_zero]

theorem wittenSeries_mem_below (j : ℕ) : wittenSeries j ∈ below 2 := fun n hn => by
  rw [coeff_wittenSeries]
  exact wittenStage_mem_below _ _ n hn

/-- **The series solves the loop equations.** -/
theorem wittenStep_wittenSeries (j : ℕ) : wittenStep wittenSeries j = wittenSeries j := by
  refine sub_eq_zero.1 (eq_zero_of_mem_below fun N => ?_)
  rw [← sub_add_sub_cancel (wittenStep wittenSeries j) (wittenStep (wittenStage N) j)]
  refine add_mem (below_antitone N.le_succ (wittenStep_sub_mem_below wittenSeries_mem_below
    (wittenStage_mem_below N) (wittenSeries_sub_stage_mem_below N) j)) ?_
  rw [← wittenStage_succ, ← neg_sub, Submodule.neg_mem_iff]
  exact below_antitone N.le_succ (wittenSeries_sub_stage_mem_below (N + 1) j)

theorem wittenStep_mem_graded {u : ℕ → Series} (hu : ∀ b : ℕ, u b ∈ graded (-(b : ℤ) - 2))
    (j : ℕ) : wittenStep u j ∈ graded (-(j : ℤ) - 2) := by
  refine add_mem (add_mem (Submodule.smul_mem _ _ (add_mem ?_ ?_)) ?_) (wittenBase_mem_graded j)
  · rw [← pairSum_mul_left]
    exact pairSum_mem _ fun a b h => mul_mem_graded hbar_mem_graded
      (oddDeriv_mem_graded (hu b) a (c' := -(a : ℤ) - b - 1) (by ring)) (by omega)
  · exact pairSum_mem _ fun a b h => mul_mem_graded (hu a) (hu b) (by omega)
  · refine shiftSum_mem_graded j fun x => ?_
    rw [show -(j : ℤ) - 2 + j - x = -(x : ℤ) - 2 by ring]
    exact hu x

/-- The degree of the series. -/
theorem wittenSeries_mem_graded (j : ℕ) : wittenSeries j ∈ graded (-(j : ℤ) - 2) := by
  have h : ∀ N (b : ℕ), wittenStage N b ∈ graded (-(b : ℤ) - 2) := by
    intro N
    induction N with
    | zero => exact fun b => zero_mem _
    | succ N ih => intro b; rw [wittenStage_succ]; exact wittenStep_mem_graded ih b
  intro n hn
  rw [coeff_wittenSeries] at hn
  exact h _ j n hn

end TopologicalRecursion.Local
