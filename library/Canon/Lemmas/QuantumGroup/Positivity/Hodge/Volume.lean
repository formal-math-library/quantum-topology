/-
Powers of Kähler forms give positive volumes.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Analytic.Primitive
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Frame
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Stokes

/-!
# The volume of a Kähler form

The `d`-th power of `∑ dx_j ∧ dy_j` on `ℂ^d` is `d!` times the volume form, so a form of degree two
that `J` fixes and that is positive on complex lines has a positive `d`-th power, and the integral
of this power over a space given by charts is positive.

* `HodgeRiemann.Form.top_standardForm_pow`: the power of the standard form.
* `HodgeRiemann.ChartAtlas.IsKahler.top_pow_pos`: positivity at every point.
* `HodgeRiemann.ChartAtlas.IsKahler.integral_pow_pos`: positivity of the integral.
-/

open Finset MeasureTheory
open scoped ContDiff Nat

noncomputable section

namespace HodgeRiemann

namespace Form

variable {d : ℕ}

/-- The coefficients of the powers of the standard form. -/
theorem standardForm_pow_apply (k : ℕ) :
    ∀ P Q : Finset (Fin d),
      (standardForm d ^ k) (ofSlices P Q) = if P = Q ∧ #(P) = k then (k ! : ℝ) else 0 := by
  induction k with
  | zero =>
    intro P Q
    have h1 : (1 : Form d) = monomial ∅ := by
      rw [← exteriorEquiv_basis, basis_eq_prod, sort_empty, List.map_nil, List.prod_nil, one_def]
    rw [pow_zero, h1, monomial_apply]
    refine if_congr ?_ (by simp) rfl
    constructor
    · intro h
      have hP : P = ∅ := eq_empty_of_forall_notMem fun j hj => by
        simpa [h] using toLex_zero_mem_ofSlices (P := P) (Q := Q) (j := j) |>.2 hj
      have hQ : Q = ∅ := eq_empty_of_forall_notMem fun j hj => by
        simpa [h] using toLex_one_mem_ofSlices (P := P) (Q := Q) (j := j) |>.2 hj
      simp [hP, hQ]
    · rintro ⟨rfl, hP⟩
      rw [card_eq_zero.1 hP]
      ext a
      rcases eq_toLex_zero_or_one a with h | h <;> rw [h] <;> simp
  | succ k ih =>
    intro P Q
    rw [pow_succ', standardForm_mul_apply, sum_congr rfl fun j _ => ih _ _]
    by_cases h : P = Q ∧ #(P) = k + 1
    · obtain ⟨rfl, hP⟩ := h
      rw [inter_self, if_pos ⟨rfl, hP⟩, sum_congr rfl fun j hj => if_pos
        ⟨rfl, by rw [card_erase_of_mem hj, hP, Nat.add_sub_cancel]⟩]
      simp [hP, Nat.factorial_succ]
    · rw [if_neg h, sum_eq_zero]
      intro j hj
      rw [if_neg]
      rintro ⟨he, hk⟩
      rw [mem_inter] at hj
      refine h ⟨by rw [← insert_erase hj.1, he, insert_erase hj.2], ?_⟩
      rw [← card_erase_add_one hj.1, hk]

/-- The top power of the standard form is `d!` times the volume form. -/
theorem top_standardForm_pow : top d (standardForm d ^ d) = (d ! : ℝ) := by
  have h : ofSlices (univ : Finset (Fin d)) univ = univ := by
    ext a
    rcases eq_toLex_zero_or_one a with h | h <;> rw [h] <;> simp
  change (standardForm d ^ d) univ = _
  rw [← h, standardForm_pow_apply, if_pos ⟨rfl, by simp⟩]

end Form

namespace ChartAtlas.IsKahler

variable {ι : Type} [Fintype ι] {d : ℕ} {X : ChartAtlas ι d} {w : ι → (Fin d → ℂ) → Form d}

/-- The top power of a Kähler form is positive at every point. -/
theorem top_pow_pos (hw : X.IsKahler w) (σ : ι) (z : Fin d → ℂ) :
    0 < Form.top d (w σ z ^ d) := by
  obtain ⟨A, -, -, -, -, hA⟩ := Form.exists_unitaryFrame (hw.isGlobal.1 σ) (hw.mem_gr σ)
    (hw.invariant σ) (hw.positive σ)
  have h : 0 < Complex.normSq (LinearMap.det (Matrix.toLin' (A z))) * Form.top d (w σ z ^ d) := by
    rw [← Form.top_pullback_complex, map_pow, hA z]
    exact lt_of_lt_of_eq (by positivity) (Form.top_standardForm_pow (d := d)).symm
  exact pos_of_mul_pos_right h (Complex.normSq_nonneg _)

/-- The integral of the top power of a Kähler form is positive. -/
theorem integral_pow_pos (hw : X.IsKahler w) [Nonempty ι] : 0 < X.integral (w ^ d) := by
  inhabit ι
  obtain ⟨σ₀, -, hσ₀⟩ : ∃ σ ∈ (univ : Finset ι), 0 < X.bump σ default 0 :=
    exists_lt_of_sum_lt (by simp [X.sum_bump])
  have hdom : (0 : Fin d → ℂ) ∈ X.dom default σ₀ :=
    X.tsupport_bump σ₀ default (subset_tsupport _ (Function.mem_support.2 hσ₀.ne'))
  have hnn : ∀ σ z, 0 ≤ X.bump σ σ z * Form.top d ((w ^ d) σ z) := fun σ z =>
    mul_nonneg (X.bump_nonneg σ σ z) (hw.top_pow_pos σ z).le
  refine sum_pos' (fun σ _ => integral_nonneg (hnn σ)) ⟨σ₀, mem_univ σ₀, ?_⟩
  refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    ((X.bump_smooth σ₀ σ₀).continuous.mul (Form.continuous_top.comp
      ((pow_mem (S := X.globalForms) hw.isGlobal d).1 σ₀).continuous))
    (X.bump_compact σ₀).mul_right (hnn σ₀) (x := X.trans default σ₀ 0) ?_
  rw [X.bump_trans σ₀ default σ₀ 0 hdom]
  exact mul_ne_zero hσ₀.ne' (hw.top_pow_pos σ₀ _).ne'

end ChartAtlas.IsKahler

end HodgeRiemann
