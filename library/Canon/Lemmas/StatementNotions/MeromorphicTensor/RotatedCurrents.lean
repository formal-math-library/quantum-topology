/-
Maps of loop modules that rotate the currents.
-/
import Canon.Lemmas.QuantumAffine.AlgebraRelations
import Canon.Lemmas.QuantumGroup.GTL.Sequence
import Canon.Lemmas.QuantumGroup.QuantumAffine.FieldRational
import Canon.Lemmas.QuantumGroup.QuantumAffine.Presentation

/-!
# Maps of loop modules that rotate the currents

A map of finite-dimensional loop modules that multiplies the modes `x^±_{i,k}` by `a ^ k` for
`k ≥ 0` does so for all `k`, as the modes satisfy recurrences in both directions.  If it commutes
with the `k_i` it also multiplies the modes `φ^±_{i,k}` by `a ^ k`.

## Main results

* `StatementNotions.MeromorphicTensor.map_x_smul_of_natCast`
* `StatementNotions.MeromorphicTensor.map_phi_smul_of_x`
-/

noncomputable section

open Finset Polynomial LinearRecurrence

namespace StatementNotions.MeromorphicTensor

open QuantumGroup QuantumGroup.QuantumAffine QuantumGroup.GTL

/-- A sequence in both directions with a recurrence without the root `0` vanishes when it vanishes
in one direction. -/
theorem eq_zero_of_isGeneratingPoly {M : Type*} [AddCommGroup M] [Module ℂ M] {D : ℤ → M}
    {g : ℂ[X]} (hg : g.coeff 0 ≠ 0) (h : ∀ r : ℤ, IsGeneratingPoly g fun n : ℕ => D (r + n))
    (h0 : ∀ k : ℕ, D k = 0) (k : ℤ) : D k = 0 := by
  suffices H : ∀ m : ℕ, ∀ r : ℤ, -m ≤ r → D r = 0 from H k.natAbs k (by omega)
  intro m
  induction m with
  | zero =>
    intro r hr
    lift r to ℕ using by simpa using hr
    exact h0 r
  | succ m ih =>
    intro r hr
    have h1 := isGeneratingPoly_iff.1 (h r) 1
    rw [one_mul, evalSeq_apply, starProd, sum_over_range _ fun n => by simp, sum_range_succ',
      sum_eq_zero fun n _ => by rw [ih _ (by push_cast at hr ⊢; omega), smul_zero], zero_add] at h1
    simpa [hg] using h1

/-- The value of a polynomial on a sequence with a geometric factor. -/
theorem evalSeq_pow_smul {M : Type*} [AddCommGroup M] [Module ℂ M] (a : ℂ) (c : ℕ → M) (f : ℂ[X]) :
    evalSeq (fun n => a ^ n • c n) f = evalSeq c (f.comp (C a * X)) := by
  induction f using Polynomial.induction_on' with
  | add f f' h h' => rw [map_add, add_comp, map_add, h, h']
  | monomial n r =>
    rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, smul_comp, X_pow_comp, mul_pow, ← map_pow,
      ← smul_eq_C_mul]
    simp only [map_smul, evalSeq_X_pow]

variable {I : Type} {C : CartanDatum I} {q : ℂˣ}
  {T : Type*} [AddCommGroup T] [Module ℂ T] [Module (QuantumAffine C q) T]
  [IsScalarTower ℂ (QuantumAffine C q) T]
  {T' : Type*} [AddCommGroup T'] [Module ℂ T'] [Module (QuantumAffine C q) T']
  [IsScalarTower ℂ (QuantumAffine C q) T'] (hT : ∀ v : T, cHalf C q 1 • v = v)
  (hT' : ∀ v : T', cHalf C q 1 • v = v) {j : I} (hv : (qPow C q j : ℂ) ^ 4 ≠ 1) {a : ℂ}
  {f : T →ₗ[ℂ] T'}
include hT hT' hv

/-- **A map that rotates the modes `x^s_{j,k}` with `k ≥ 0` rotates all of them.** -/
theorem map_x_smul_of_natCast [FiniteDimensional ℂ T] [FiniteDimensional ℂ T'] (ha : a ≠ 0)
    (s : ℤˣ) (v : T) (h : ∀ k : ℕ, f (x C q s j k • v) = a ^ k • x C q s j k • f v) (k : ℤ) :
    f (x C q s j k • v) = a ^ k • x C q s j k • f v := by
  obtain ⟨g, hg0, hg⟩ := exists_isGeneratingPoly_x hT hv s 1
  obtain ⟨g', hg0', hg'⟩ := exists_isGeneratingPoly_x hT' hv s 1
  refine sub_eq_zero.1 (eq_zero_of_isGeneratingPoly
    (D := fun k => f (x C q s j k • v) - a ^ k • x C q s j k • f v)
    (g := g * g'.comp (Polynomial.C a⁻¹ * X)) ?_ (fun r => ?_) (fun k => ?_) k)
  · rw [mul_coeff_zero]
    refine mul_ne_zero hg0 ?_
    rwa [coeff_zero_eq_eval_zero, eval_comp, eval_mul, eval_X, mul_zero, ← coeff_zero_eq_eval_zero]
  · refine isGeneratingPoly_iff.2 fun p => ?_
    have e1 := map_evalSeq (f ∘ₗ LinearMap.applyₗ v)
      (fun n : ℕ => Algebra.lsmul ℂ ℂ T (x C q s j (r + ((1 : ℤˣ) : ℤ) * n)))
      (p * g'.comp (Polynomial.C a⁻¹ * X) * g)
    have e2 := map_evalSeq (a ^ r • LinearMap.applyₗ (f v))
      (fun n : ℕ => Algebra.lsmul ℂ ℂ T' (x C q s j (r + ((1 : ℤˣ) : ℤ) * n)))
      ((p * g).comp (Polynomial.C a * X) * g')
    rw [isGeneratingPoly_iff.1 (hg r), map_zero] at e1
    rw [isGeneratingPoly_iff.1 (hg' r), map_zero] at e2
    have e3 : ∀ c c' : ℕ → T', ∀ F, evalSeq (fun n => c n - c' n) F = evalSeq c F - evalSeq c' F :=
      fun c c' F => by simp [evalSeq_apply, starProd, Polynomial.sum, smul_sub]
    have e4 : (fun n : ℕ => a ^ (r + n) • x C q s j (r + n) • f v) =
        fun n : ℕ => a ^ n • a ^ r • x C q s j (r + n) • f v := funext fun n => by
      rw [zpow_add₀ ha, zpow_natCast, mul_comm, mul_smul]
    have e5 : (g'.comp (Polynomial.C a⁻¹ * X)).comp (Polynomial.C a * X) = g' := by
      rw [comp_assoc, mul_comp, C_comp, X_comp, ← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one,
        one_mul, comp_X]
    rw [e3, e4, evalSeq_pow_smul, ← mul_assoc, mul_comp (p * g), e5, sub_eq_zero]
    refine Eq.trans ?_ (e1.symm.trans (e2.trans ?_))
    · rw [mul_right_comm]
      simp
    · simp
  · rw [sub_eq_zero]
    exact_mod_cast h k

/-- **A map that rotates the modes `x^±_{j,k}` and commutes with the `k_j` rotates the modes
`φ^±_{j,k}`.** -/
theorem map_phi_smul_of_x
    (hx : ∀ (s : ℤˣ) (k : ℤ) v, f (x C q s j k • v) = a ^ k • x C q s j k • f v)
    (hk : ∀ (s : ℤˣ) v, f (k C q s j • v) = k C q s j • f v) (s : ℤˣ) (n : ℕ) (v : T) :
    f (phi C q s j ((s : ℤ) * n) • v) =
      a ^ ((s : ℤ) * n) • phi C q s j ((s : ℤ) * n) • f v := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [phi_zero, hk]
  have hd := (qPow_add_inv_ne_zero_and_sub_inv_ne_zero hv).2
  have key : ∀ r : ℤ, f (phi C q 1 j r • v - phi C q (-1) j r • v) =
      a ^ r • (phi C q 1 j r • f v - phi C q (-1) j r • f v) := fun r => by
    have h1 := congrArg f (LinearMap.congr_fun (lsmul_x_commutator_zero hT j r) v)
    have h2 := LinearMap.congr_fun (lsmul_x_commutator_zero hT' j r) (f v)
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, Algebra.lsmul_coe,
      map_sub f, map_smul, hx, zpow_zero, one_smul, smul_comm _ (a ^ r)] at h1 h2
    rw [map_sub]
    refine smul_right_injective T' (inv_ne_zero hd) ?_
    beta_reduce
    rw [← h1, smul_comm _ (a ^ r), ← h2, smul_sub]
  have h := key ((s : ℤ) * n)
  have h0 : phi C q (-s) j ((s : ℤ) * n) = 0 := phi_eq_zero j (by
    rw [← mul_assoc, ← Units.val_mul, neg_mul, Int.units_mul_self, Units.val_neg, Units.val_one]
    omega)
  rcases Int.units_eq_one_or s with rfl | rfl
  · rw [h0] at h
    simpa using h
  · rw [neg_neg] at h0
    rw [h0] at h
    simpa using h

end StatementNotions.MeromorphicTensor
