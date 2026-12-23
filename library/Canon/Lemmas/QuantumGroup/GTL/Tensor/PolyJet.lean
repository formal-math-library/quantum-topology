/-
Multiplying partial fractions by polynomials.
-/
import Canon.Lemmas.QuantumGroup.GTL.Jet
import Canon.Lemmas.QuantumGroup.GTL.Sequence

/-!
# Multiplying partial fractions by polynomials

The value of a current at `f` times the interpolation polynomial of a coefficient is the sum of the
following coefficients with the Taylor coefficients of `f`.
-/

noncomputable section

open Polynomial Finset

namespace QuantumGroup.GTL

/-- **The value at a multiple of an interpolation polynomial.** -/
theorem IsAdapted.evalSeq_mul_interp {M : Type*} [AddCommGroup M] [Module ℂ M] {c : ℕ → M}
    {P : Finset ℂ} {K : ℕ} (hc : IsAdapted c P K) {p : ℂ} (hp : p ∈ P) (f : ℂ[X]) (l : ℕ) :
    evalSeq c (f * interp P K p l) =
      ∑ n ∈ range K, (taylor p f).coeff n • part c P K p (l + n) := by
  simp only [part, ← map_smul, ← map_sum]
  refine hc.evalSeq_congr fun q hq m hm => ?_
  simp only [map_sum, map_smul, finsetSum_coeff, coeff_smul, taylor_mul, coeff_mul,
    taylor_interp hq hm, smul_eq_mul]
  rw [sum_congr rfl fun x hx => by
    rw [taylor_interp hq (show x.2 < K by
      have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx; omega)]]
  rcases eq_or_ne q p with rfl | hqp
  swap
  · simp [hqp]
  simp only [true_and, mul_ite, mul_one, mul_zero, sum_ite, sum_const_zero, add_zero]
  rw [show (range K).filter (fun n => m = l + n) = if l ≤ m then {m - l} else ∅ by
    ext n
    split_ifs with h <;> simp <;> omega,
    show (antidiagonal m).filter (fun x : ℕ × ℕ => x.2 = l) =
      if l ≤ m then {(m - l, l)} else ∅ by
    ext x
    split_ifs with h <;> simp [Prod.ext_iff] <;> omega]
  split_ifs <;> simp

/-- The Taylor coefficients of a polynomial times a vector. -/
theorem jet_eval_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : ℂ[X]) (v : E)
    (p : ℂ) (l : ℕ) : jet (fun z => f.eval z • v) p l = (taylor p f).coeff l • v := by
  have hpow : ∀ n l, jet (fun z => (z - p) ^ n • v) p l = if n = l then v else 0 := by
    intro n
    induction n with
    | zero =>
      intro l
      simp only [pow_zero, one_smul, jet_const]
      rcases l with _ | l <;> simp
    | succ n ih =>
      intro l
      have ha : AnalyticAt ℂ (fun z => (z - p) ^ n • v) p :=
        ((analyticAt_id.sub analyticAt_const).fun_pow n).fun_smul analyticAt_const
      simp only [pow_succ', mul_smul]
      rcases l with _ | l
      · simp
      · rw [jet_sub_smul_self ha, ih]
        simp
  have h : ∀ g : ℂ[X], jet (fun z => g.eval (z - p) • v) p l = g.coeff l • v := by
    intro g
    simp only [eval_eq_sum_range, sum_smul, mul_smul]
    have ha : ∀ n, AnalyticAt ℂ (fun z => (z - p) ^ n • v) p := fun n =>
      ((analyticAt_id.sub analyticAt_const).fun_pow n).fun_smul analyticAt_const
    rw [jet_sum _ fun n _ => (ha n).fun_const_smul]
    simp only [jet_smul (ha _), hpow, smul_ite, smul_zero, sum_ite_eq', mem_range]
    split_ifs with hl
    · rfl
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_smul]
  rw [← h (taylor p f)]
  congr 1
  funext z
  rw [taylor_eval, sub_add_cancel]

end QuantumGroup.GTL
