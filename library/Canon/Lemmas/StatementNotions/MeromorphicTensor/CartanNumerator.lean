/-
Common denominators of the currents of a loop module.
-/
import Canon.Lemmas.QuantumGroup.GTL.Tensor.ResiduePairing
import Canon.Lemmas.QuantumGroup.QuantumAffine.FieldPoles
import Canon.Lemmas.StatementNotions.MeromorphicTensor.ContourTerm

/-!
# Common denominators of the currents of a loop module

One polynomial without the root `0` is a denominator of all currents of a finite-dimensional module.
Times this polynomial the function `Ψ_i(z)` is a polynomial, with coefficients found from the
expansion at `∞` or from that at `0`.

## Main definitions

* `StatementNotions.MeromorphicTensor.IsCurrentDenominator C q V g`: the denominators of the currents.
* `StatementNotions.MeromorphicTensor.cartanNum C q σ i g m`: the coefficient of `z ^ m` in the
  product of `g` and the series of the `φ^σ_{i,n}`.

## Main results

* `StatementNotions.MeromorphicTensor.exists_isCurrentDenominator`
* `StatementNotions.MeromorphicTensor.eval_smul_psiField`
-/

noncomputable section

open Finset Polynomial LinearRecurrence

namespace StatementNotions.MeromorphicTensor

open QuantumGroup QuantumGroup.QuantumAffine QuantumGroup.GTL

variable {I : Type*} {C : CartanDatum I} {q : ℂˣ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  [Module (QuantumAffine C q) V] [IsScalarTower ℂ (QuantumAffine C q) V]

variable (C q V) in
/-- The polynomial is a denominator of all currents of the module, in both directions, and has not
the root `0`. -/
def IsCurrentDenominator (g : ℂ[X]) : Prop :=
  g.coeff 0 ≠ 0 ∧ ∀ (s : ℤˣ) (i : I) (r : ℤ),
    IsGeneratingPoly g fun n : ℕ => Algebra.lsmul ℂ ℂ V (x C q s i (r + n))

/-- Multiples of a generating polynomial generate the sequence. -/
theorem isGeneratingPoly_of_dvd {M : Type*} [AddCommGroup M] [Module ℂ M] {c : ℕ → M} {g h : ℂ[X]}
    (hg : IsGeneratingPoly g c) (hgh : g ∣ h) : IsGeneratingPoly h c := by
  obtain ⟨d, rfl⟩ := hgh
  exact isGeneratingPoly_iff.2 fun p => by
    rw [mul_left_comm, mul_comm]
    exact isGeneratingPoly_iff.1 hg _

/-- Multiples of a denominator are denominators. -/
theorem IsCurrentDenominator.of_dvd {g h : ℂ[X]} (hg : IsCurrentDenominator C q V g) (hgh : g ∣ h)
    (hh : h.coeff 0 ≠ 0) : IsCurrentDenominator C q V h :=
  ⟨hh, fun s i r => isGeneratingPoly_of_dvd (hg.2 s i r) hgh⟩

/-- **There is a denominator of all currents.** -/
theorem exists_isCurrentDenominator [Fintype I] [FiniteDimensional ℂ V]
    (hc : ∀ v : V, cHalf C q 1 • v = v) (hv : ∀ i, (qPow C q i : ℂ) ^ 4 ≠ 1) :
    ∃ g, IsCurrentDenominator C q V g := by
  choose g hg hgen using fun y : ℤˣ × I => exists_isGeneratingPoly_x hc (hv y.2) y.1 1
  refine ⟨∏ y, g y, ?_, fun s i r => isGeneratingPoly_of_dvd (g := g (s, i)) ?_
    (dvd_prod_of_mem g (mem_univ _))⟩
  · rw [coeff_zero_prod]
    exact prod_ne_zero_iff.2 fun y _ => hg y
  · simpa using hgen (s, i) r

/-- The value of a polynomial on a sequence of elements acts as its value on the operators. -/
theorem lsmul_evalSeq (a : ℕ → QuantumAffine C q) (f : ℂ[X]) : Algebra.lsmul ℂ ℂ V (evalSeq a f) =
    evalSeq (fun n => Algebra.lsmul ℂ ℂ V (a n)) f := by
  simpa using map_evalSeq (Algebra.lsmul ℂ ℂ V).toLinearMap a f

variable (C q) in
/-- The coefficient of `z ^ m` in the product of `g` and the series of the `φ^σ_{i,n}` in `z⁻¹`. -/
def cartanNum (σ : ℤˣ) (i : I) (g : ℂ[X]) (m : ℤ) : QuantumAffine C q :=
  evalSeq (fun n : ℕ => phi C q σ i (n - m)) g

/-- Above the degree there are no coefficients. -/
theorem cartanNum_one_eq_zero (i : I) {g : ℂ[X]} {m : ℤ} (hm : (g.natDegree : ℤ) < m) :
    cartanNum C q 1 i g m = 0 := by
  rw [cartanNum, evalSeq_apply, starProd]
  refine Finset.sum_eq_zero fun n hn => ?_
  have := le_natDegree_of_mem_supp n hn
  have h : phi C q 1 i (n - m) = 0 := by rw [phi, freePhi, if_neg (by simp; omega), map_zero]
  simp only [h, smul_zero]

/-- Below `0` there are no coefficients. -/
theorem cartanNum_neg_one_eq_zero (i : I) {g : ℂ[X]} {m : ℤ} (hm : m < 0) :
    cartanNum C q (-1) i g m = 0 := by
  rw [cartanNum, evalSeq_apply, starProd]
  refine Finset.sum_eq_zero fun n _ => ?_
  have h : phi C q (-1) i (n - m) = 0 := by rw [phi, freePhi, if_neg (by simp; omega), map_zero]
  simp only [h, smul_zero]

/-- **The coefficients found from the two expansions agree** on a module whose currents have this
denominator. -/
theorem lsmul_cartanNum_neg_one (hc : ∀ v : V, cHalf C q 1 • v = v) {i : I}
    (hv : (qPow C q i : ℂ) ^ 4 ≠ 1) {g : ℂ[X]} (hg : IsCurrentDenominator C q V g) (m : ℤ) :
    Algebra.lsmul ℂ ℂ V (cartanNum C q (-1) i g m) =
      Algebra.lsmul ℂ ℂ V (cartanNum C q 1 i g m) := by
  set X := Algebra.lsmul ℂ ℂ V (x C q (-1) i 0)
  set L := LinearMap.mulRight ℂ X - LinearMap.mulLeft ℂ X with hL
  have h := map_evalSeq L (fun n : ℕ => Algebra.lsmul ℂ ℂ V (x C q 1 i (-m + n))) (1 * g)
  rw [isGeneratingPoly_iff.1 (hg.2 1 i (-m)) 1, map_zero, one_mul] at h
  have hL' : ∀ r : ℤ, L (Algebra.lsmul ℂ ℂ V (x C q 1 i r)) =
      ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹ • (Algebra.lsmul ℂ ℂ V (phi C q 1 i r) -
        Algebra.lsmul ℂ ℂ V (phi C q (-1) i r)) := fun r => lsmul_x_commutator_zero hc i r
  have hd := inv_ne_zero (qPow_add_inv_ne_zero_and_sub_inv_ne_zero hv).2
  rw [cartanNum, cartanNum, lsmul_evalSeq, lsmul_evalSeq]
  simp only [hL', neg_add_eq_sub, evalSeq_apply, starProd, Polynomial.sum, smul_comm (g.coeff _),
    ← smul_sum] at h ⊢
  rw [eq_comm, smul_eq_zero_iff_right hd] at h
  simp only [smul_sub, sum_sub_distrib, sub_eq_zero] at h
  exact h.symm

/-- **The denominators of the currents are denominators of the Cartan currents.** -/
theorem IsCurrentDenominator.isGeneratingPoly_phiOp {g : ℂ[X]} (hg : IsCurrentDenominator C q V g)
    (hc : ∀ v : V, cHalf C q 1 • v = v) {i : I} (hv : (qPow C q i : ℂ) ^ 4 ≠ 1) :
    IsGeneratingPoly g fun n => phiOp C q V 1 i (n + 1) := fun r => by
  have h := lsmul_cartanNum_neg_one hc hv hg (-(r + 1))
  rw [cartanNum_neg_one_eq_zero i (by omega), map_zero, cartanNum, lsmul_evalSeq] at h
  rw [← evalSeq_apply, ← evalSeq_mulRight, h]
  refine congrArg (fun c => evalSeq c g) (funext fun n => ?_)
  simp only [← pow_add, evalSeq_X_pow, phiOp]
  rw [show ((1 : ℤˣ) : ℤ) * (r + n + 1 : ℕ) = n - -(r + 1) by push_cast; ring]

/-- **The function `Ψ_i(z)` times a denominator is a polynomial.** -/
theorem eval_smul_psiField (i : I) {g : ℂ[X]}
    (hg : IsGeneratingPoly g fun n => phiOp C q V 1 i (n + 1)) {z : ℂ} (hz : g.eval z ≠ 0) :
    g.eval z • psiField C q V i z = ∑ m ∈ range (g.natDegree + 1),
      z ^ m • Algebra.lsmul ℂ ℂ V (cartanNum C q 1 i g m) := by
  have hphi : ∀ n m : ℕ, Algebra.lsmul ℂ ℂ V (phi C q 1 i ((n : ℤ) - m)) =
      if m ≤ n then phiOp C q V 1 i (n - m) else 0 := fun n m => by
    split_ifs with h
    · simp [phiOp, Nat.cast_sub h]
    · rw [phi, freePhi, if_neg (by simp; omega), map_zero, map_zero]
  have hnum : ∀ m : ℕ, Algebra.lsmul ℂ ℂ V (cartanNum C q 1 i g m) =
      ∑ n ∈ range (g.natDegree + 1), if m ≤ n then g.coeff n • phiOp C q V 1 i (n - m) else 0 :=
    fun m => by
      rw [cartanNum, evalSeq_apply, starProd, sum_over_range _ fun n => by simp, map_sum]
      refine sum_congr rfl fun n _ => ?_
      rw [map_smul, hphi, smul_ite, smul_zero]
  simp only [hnum, smul_sum]
  rw [sum_comm, psiField, smul_add, eval_smul_value hg hz, RationalSeries.numerator,
    sum_over_range _ fun n => by simp, eval_eq_sum_range, sum_smul, ← sum_add_distrib]
  refine sum_congr rfl fun n hn => ?_
  simp only [smul_ite, smul_zero]
  rw [← sum_filter, show (range (g.natDegree + 1)).filter (· ≤ n) = range (n + 1) by
    ext m; simp at hn ⊢; omega]
  trans ∑ r ∈ range (n + 1), z ^ (n - r) • g.coeff n • phiOp C q V 1 i r
  · rw [sum_range_succ', add_comm, smul_sum, Nat.sub_zero, smul_smul, mul_comm (g.coeff n)]
    refine congrArg (· + _) (sum_congr rfl fun r _ => ?_)
    rw [smul_comm, Nat.sub_sub, add_comm 1 r]
  · rw [← sum_flip]
    refine sum_congr rfl fun m hm => ?_
    rw [Nat.sub_sub_self (Nat.lt_succ_iff.1 (mem_range.1 hm))]

end StatementNotions.MeromorphicTensor
