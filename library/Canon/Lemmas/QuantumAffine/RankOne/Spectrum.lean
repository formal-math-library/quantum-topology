import Canon.Lemmas.QuantumAffine.RankOne.Currents
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# The spectrum of the rank-one Cartan series

At a subset `T` the Cartan series of the rank-one modules have as eigenvalues the expansions at
`0` and at `∞` of `∏ r, k_r (1 - α_r u) / (1 - x_r u)`, where `k_r = q^{∓1}` and `α_r = q^{±2} x_r`
for `r` inside, resp. outside `T`. Their coefficients are computed by partial fractions and
identified with the commutator of the two currents, and their logarithmic derivatives are power
sums, which are the eigenvalues of the imaginary root vectors.
-/

open Finset

namespace QuantumAffine.RankOne

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/-- The power series with coefficients `x ^ n`, inverse to `1 - x X`. -/
noncomputable def geometricSeries (x : K) : PowerSeries K :=
  PowerSeries.mk fun n => x ^ n

/-- `geometricSeries x` is the inverse of `1 - x X`. -/
theorem geometricSeries_mul (x : K) :
    geometricSeries x * (1 - PowerSeries.C x * PowerSeries.X) = 1 := by
  ext n
  rw [mul_sub, mul_one, map_sub, mul_left_comm, PowerSeries.coeff_C_mul]
  rcases n with _ | n
  · simp [geometricSeries]
  · simp [geometricSeries, pow_succ, mul_comm, PowerSeries.coeff_one]

/-- The power series `∏ r, (1 - α r X) / (1 - x r X)`. -/
noncomputable def ratioSeries (x α : ι → K) : PowerSeries K :=
  ∏ r, (1 - PowerSeries.C (α r) * PowerSeries.X) * geometricSeries (x r)

/-- The residue at `1 / x j` of `∏ r, (1 - α r u) / (1 - x r u)`. -/
def residue (x α : ι → K) (j : ι) : K :=
  (1 - α j / x j) * ∏ r ∈ univ.erase j, (x j - α r) / (x j - x r)

variable {x α : ι → K}

/-- The partial fraction identity of the numerators. -/
theorem prod_sub_eq_add_sum (hx : Function.Injective x) (hx0 : ∀ j, x j ≠ 0) (z : K) :
    ∏ r, (z - α r) =
      ∏ r, (z - x r) + ∑ j, x j * residue x α j * ∏ r ∈ univ.erase j, (z - x r) := by
  have hdeg : (Lagrange.nodal univ α - Lagrange.nodal univ x).degree < #(univ : Finset ι) := by
    refine (Polynomial.degree_sub_lt_left ?_ Lagrange.nodal_ne_zero ?_).trans_eq ?_
    · rw [Lagrange.degree_nodal, Lagrange.degree_nodal]
    · rw [Lagrange.nodal_monic.leadingCoeff, Lagrange.nodal_monic.leadingCoeff]
    · exact Lagrange.degree_nodal
  have h := congrArg (Polynomial.eval z) (Lagrange.eq_interpolate hx.injOn hdeg)
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Polynomial.eval_sub,
    Lagrange.eval_nodal, Lagrange.eval_nodal] at h
  rw [← sub_eq_iff_eq_add', h]
  refine sum_congr rfl fun j _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Lagrange.eval_nodal_at_node (v := x) (mem_univ j), sub_zero, Lagrange.eval_nodal,
    Lagrange.basis, Polynomial.eval_prod, residue, ← mul_prod_erase univ _ (mem_univ j),
    ← mul_assoc (x j), mul_one_sub, mul_div_cancel₀ _ (hx0 j), mul_assoc, mul_assoc,
    ← prod_mul_distrib, ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun r _ => ?_
  rw [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, div_eq_mul_inv]
  ring

/-- The residues and the value at infinity add up to the value at the origin. -/
theorem one_sub_sum_residue (hx : Function.Injective x) (hx0 : ∀ j, x j ≠ 0) :
    1 - ∑ j, residue x α j = ∏ r, α r / x r := by
  have h := prod_sub_eq_add_sum (α := α) hx hx0 0
  simp only [zero_sub, prod_neg] at h
  have hs : ∀ j, x j * residue x α j * ((-1) ^ #(univ.erase j) * ∏ r ∈ univ.erase j, x r) =
      residue x α j * (-((-1) ^ #(univ : Finset ι) * ∏ r, x r)) := fun j => by
    rw [← mul_prod_erase univ x (mem_univ j), ← card_erase_add_one (mem_univ j), pow_succ]
    ring
  rw [sum_congr rfl fun j _ => hs j, ← sum_mul] at h
  have hne : ((-1 : K) ^ #(univ : Finset ι)) ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)
  rw [prod_div_distrib, eq_div_iff (prod_ne_zero_iff.2 fun r _ => hx0 r)]
  refine mul_left_cancel₀ hne ?_
  linear_combination -h

/-- Partial fractions for `ratioSeries`. -/
theorem coeff_ratioSeries [Infinite K] (hx : Function.Injective x) (hx0 : ∀ j, x j ≠ 0) (N : ℕ) :
    PowerSeries.coeff N (ratioSeries x α) =
      (if N = 0 then 1 - ∑ j, residue x α j else 0) + ∑ j, residue x α j * x j ^ N := by
  open Polynomial in
  have hpoly : C (1 - ∑ j, residue x α j) * ∏ r, (1 - C (x r) * X) +
      ∑ j, C (residue x α j) * ∏ r ∈ univ.erase j, (1 - C (x r) * X) =
        ∏ r, (1 - C (α r) * X) := by
    refine eq_of_infinite_eval_eq _ _ ((Set.finite_singleton (0 : K)).infinite_compl.mono ?_)
    intro u hu
    have hu : u ≠ 0 := hu
    have hf : ∀ (y : ι → K) (r : ι), 1 - y r * u = u * (u⁻¹ - y r) := fun y r => by
      rw [mul_sub, mul_inv_cancel₀ hu]; ring
    have h := prod_sub_eq_add_sum (α := α) hx hx0 u⁻¹
    simp only [Set.mem_ofPred_eq, eval_add, eval_mul, eval_C, eval_prod, eval_sub, eval_one,
      eval_X, eval_finsetSum, hf, prod_mul_distrib, prod_const]
    rw [h, mul_add, sub_mul, one_mul, sum_mul, mul_sum, sub_add, ← sum_sub_distrib, sub_eq_add_neg,
      ← sum_neg_distrib]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_prod_erase univ _ (mem_univ j), ← card_erase_add_one (mem_univ j), pow_succ]
    linear_combination (residue x α j * u ^ #(univ.erase j) *
      ∏ r ∈ univ.erase j, (u⁻¹ - x r)) * (-mul_inv_cancel₀ hu)
  have hser : ratioSeries x α = PowerSeries.C (1 - ∑ j, residue x α j) +
      ∑ j, PowerSeries.C (residue x α j) * geometricSeries (x j) := by
    have h := congrArg (fun p => Polynomial.coeToPowerSeries.ringHom (R := K) p *
      ∏ r, geometricSeries (x r)) hpoly
    simp only [map_add, map_mul, map_sum, map_prod, map_sub, map_one,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X] at h
    rw [ratioSeries, prod_mul_distrib, ← h, add_mul, sum_mul, mul_assoc, ← prod_mul_distrib,
      prod_eq_one (fun r _ => by rw [mul_comm, geometricSeries_mul]), mul_one, map_sub, map_one,
      map_sum]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_prod_erase univ (fun r => geometricSeries (x r)) (mem_univ j), mul_assoc,
      mul_left_comm (∏ r ∈ univ.erase j, _), ← prod_mul_distrib,
      prod_eq_one (fun r _ => by rw [mul_comm, geometricSeries_mul]), mul_one]
  rw [hser, map_add, PowerSeries.coeff_C, map_sum]
  simp [PowerSeries.coeff_C_mul, geometricSeries]

/-- The logarithmic derivative of `ratioSeries` consists of power sums. -/
theorem X_mul_derivative_ratioSeries (x α : ι → K) :
    PowerSeries.X * PowerSeries.derivative K (ratioSeries x α) = ratioSeries x α *
      PowerSeries.mk fun l => ∑ r, (x r ^ l - α r ^ l) := by
  have hgeom : ∀ a : K, PowerSeries.X * PowerSeries.derivative K (geometricSeries a) =
      geometricSeries a * (geometricSeries a - 1) := fun a => by
    have h := congrArg (PowerSeries.derivative K) (geometricSeries_mul a)
    simp only [Derivation.leibniz, smul_eq_mul, Derivation.map_one_eq_zero, map_sub,
      PowerSeries.derivative_C, PowerSeries.derivative_X, mul_zero, add_zero, mul_one,
      zero_sub] at h
    linear_combination (PowerSeries.X * geometricSeries a) * h -
      (PowerSeries.X * PowerSeries.derivative K (geometricSeries a) + geometricSeries a) *
        geometricSeries_mul a
  have hone : ∀ a b : K, PowerSeries.X * PowerSeries.derivative K
      ((1 - PowerSeries.C b * PowerSeries.X) * geometricSeries a) =
      (1 - PowerSeries.C b * PowerSeries.X) * geometricSeries a *
        (geometricSeries a - geometricSeries b) := fun a b => by
    simp only [Derivation.leibniz, smul_eq_mul, Derivation.map_one_eq_zero, map_sub,
      PowerSeries.derivative_C, PowerSeries.derivative_X, mul_zero, add_zero, mul_one, zero_sub]
    linear_combination (1 - PowerSeries.C b * PowerSeries.X) * hgeom a +
      geometricSeries a * geometricSeries_mul b
  have hmk : (PowerSeries.mk fun l => ∑ r, (x r ^ l - α r ^ l)) =
      ∑ r, (geometricSeries (x r) - geometricSeries (α r)) := by
    ext l
    simp [geometricSeries, map_sum]
  rw [hmk, ratioSeries]
  induction (univ : Finset ι) using Finset.induction with
  | empty => simp
  | insert r s hr ih =>
    rw [prod_insert hr, sum_insert hr, Derivation.leibniz]
    simp only [smul_eq_mul]
    linear_combination (∏ i ∈ s, (1 - PowerSeries.C (α i) * PowerSeries.X) *
      geometricSeries (x i)) * hone (x r) (α r) +
      ((1 - PowerSeries.C (α r) * PowerSeries.X) * geometricSeries (x r)) * ih

variable (x) (q : K)

/-- The eigenvalue of `k` at the subset `T`. -/
def weightValue (T : Finset ι) : K :=
  ∏ r, if r ∈ T then q⁻¹ else q

/-- The zeros of the Cartan series at the subset `T`. -/
def zeroPoint (T : Finset ι) (r : ι) : K :=
  (if r ∈ T then q ^ 2 else q⁻¹ ^ 2) * x r

/-- The eigenvalue of the series `φ⁺` at the subset `T`. -/
noncomputable def plusSeries (T : Finset ι) : PowerSeries K :=
  PowerSeries.C (weightValue q T) * ratioSeries x (zeroPoint x q T)

/-- The eigenvalue of the series `φ⁻`, in the variable `u⁻¹`, at the subset `T`. -/
noncomputable def minusSeries (T : Finset ι) : PowerSeries K :=
  PowerSeries.C (weightValue q T)⁻¹ *
    ratioSeries (fun r => (x r)⁻¹) fun r => (zeroPoint x q T r)⁻¹

variable {x q}

/-- The weight times the product of the ratios of zeros to poles is the inverse weight. -/
theorem weightValue_mul_prod (hx0 : ∀ j, x j ≠ 0) (hq : q ≠ 0) (T : Finset ι) :
    weightValue q T * ∏ r, zeroPoint x q T r / x r = (weightValue q T)⁻¹ := by
  rw [weightValue, ← prod_mul_distrib, ← prod_inv_distrib]
  refine prod_congr rfl fun r _ => ?_
  have := hx0 r
  rw [zeroPoint]
  split_ifs <;> field_simp

/-- The residues at the subset `T` are the products of the coefficients of the currents. -/
theorem commutatorValue_eq_sum_residue (hx0 : ∀ j, x j ≠ 0) (hq : q ≠ 0) (hq2 : q - q⁻¹ ≠ 0)
    (N : ℤ) (T : Finset ι) :
    commutatorValue x q N T =
      weightValue q T * (∑ j, residue x (zeroPoint x q T) j * x j ^ N) / (q - q⁻¹) := by
  rw [eq_div_iff hq2, commutatorValue, ← sum_compl_add_sum T, mul_add, mul_sum, mul_sum, sub_mul,
    sum_mul, sum_mul, sub_eq_add_neg, ← sum_neg_distrib]
  have hne : ∀ j ∈ (univ : Finset ι), ∀ U : Finset ι, (∀ r ∈ U, r ≠ j ∧ r ∈ T) →
      (∏ r ∈ U, (if r ∈ T then q⁻¹ else q) *
        ((x j - zeroPoint x q T r) / (x j - x r))) = edgeCoeff x q U j := fun j _ U hU =>
    prod_congr rfl fun r hr => by
      rw [zeroPoint, if_pos (hU r hr).2, if_pos (hU r hr).2]
      field_simp
  have hne' : ∀ j ∈ (univ : Finset ι), ∀ U : Finset ι, (∀ r ∈ U, r ≠ j ∧ r ∉ T) →
      (∏ r ∈ U, (if r ∈ T then q⁻¹ else q) *
        ((x j - zeroPoint x q T r) / (x j - x r))) = edgeCoeff x q⁻¹ U j := fun j _ U hU =>
    prod_congr rfl fun r hr => by
      rw [zeroPoint, if_neg (hU r hr).2, if_neg (hU r hr).2, inv_inv]
      field_simp
  have key : ∀ j, weightValue q T * residue x (zeroPoint x q T) j =
      (if j ∈ T then q⁻¹ else q) * (1 - zeroPoint x q T j / x j) *
        (edgeCoeff x q⁻¹ (Tᶜ.erase j) j * edgeCoeff x q (T.erase j) j) := fun j => by
    rw [weightValue, residue, ← mul_prod_erase univ _ (mem_univ j),
      ← hne j (mem_univ j) (T.erase j) fun r hr => mem_erase.1 hr,
      ← hne' j (mem_univ j) (Tᶜ.erase j) fun r hr =>
        ⟨(mem_erase.1 hr).1, mem_compl.1 (mem_erase.1 hr).2⟩,
      mul_comm (∏ r ∈ Tᶜ.erase j, _), ← prod_union, ← erase_union_distrib, union_compl,
      prod_mul_distrib]
    · ring
    · exact disjoint_compl_right.mono (erase_subset _ _) (erase_subset _ _)
  congr 1
  · refine sum_congr rfl fun j hj => ?_
    rw [← mul_assoc, key, zeroPoint, if_neg (mem_compl.1 hj), if_neg (mem_compl.1 hj),
      erase_eq_of_notMem (mem_compl.1 hj)]
    have := hx0 j
    field_simp
  · refine sum_congr rfl fun j hj => ?_
    rw [← mul_assoc, key, zeroPoint, if_pos hj, if_pos hj,
      erase_eq_of_notMem (s := Tᶜ) (fun h => mem_compl.1 h hj)]
    have := hx0 j
    field_simp
    ring

/-- The positive coefficients of `plusSeries` are the commutator values. -/
theorem coeff_plusSeries [Infinite K] (hx : Function.Injective x) (hx0 : ∀ j, x j ≠ 0)
    (hq : q ≠ 0) (hq2 : q - q⁻¹ ≠ 0) {N : ℕ} (hN : N ≠ 0) (T : Finset ι) :
    PowerSeries.coeff N (plusSeries x q T) = (q - q⁻¹) * commutatorValue x q N T := by
  rw [plusSeries, PowerSeries.coeff_C_mul, coeff_ratioSeries hx hx0, if_neg hN, zero_add,
    commutatorValue_eq_sum_residue hx0 hq hq2, mul_div_cancel₀ _ hq2]
  simp only [zpow_natCast]

/-- At mode zero the commutator value is `(k - k⁻¹) / (q - q⁻¹)`. -/
theorem commutatorValue_zero (hx : Function.Injective x) (hx0 : ∀ j, x j ≠ 0) (hq : q ≠ 0)
    (hq2 : q - q⁻¹ ≠ 0) (T : Finset ι) :
    commutatorValue x q 0 T = (weightValue q T - (weightValue q T)⁻¹) / (q - q⁻¹) := by
  rw [commutatorValue_eq_sum_residue hx0 hq hq2]
  congr 1
  simp only [zpow_zero, mul_one]
  linear_combination -weightValue q T * one_sub_sum_residue (α := zeroPoint x q T) hx hx0 -
    weightValue_mul_prod hx0 hq T

/-- The positive coefficients of `minusSeries` are the commutator values of negative mode. -/
theorem coeff_minusSeries [Infinite K] (hx : Function.Injective x) (hx0 : ∀ j, x j ≠ 0)
    (hq : q ≠ 0) (hq2 : q - q⁻¹ ≠ 0) {N : ℕ} (hN : N ≠ 0) (T : Finset ι) :
    PowerSeries.coeff N (minusSeries x q T) = -(q - q⁻¹) * commutatorValue x q (-N) T := by
  have hα : ∀ r, zeroPoint x q T r ≠ 0 := fun r => by
    rw [zeroPoint]
    split_ifs <;> simp [hx0 r, hq]
  rw [minusSeries, PowerSeries.coeff_C_mul,
    coeff_ratioSeries (x := fun r => (x r)⁻¹) (inv_injective.comp hx)
      (fun j => inv_ne_zero (hx0 j)), if_neg hN, zero_add,
    commutatorValue_eq_sum_residue hx0 hq hq2, neg_mul, mul_div_cancel₀ _ hq2, ← mul_neg,
    ← sum_neg_distrib, mul_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [zpow_neg, zpow_natCast, inv_pow, ← weightValue_mul_prod hx0 hq T, residue, residue,
    ← mul_prod_erase univ _ (mem_univ j)]
  have hj : ((x j)⁻¹ ^ 1 : K) ≠ 0 := by simp [hx0 j]
  have hprod : (∏ r ∈ univ.erase j, zeroPoint x q T r / x r) *
      (∏ r ∈ univ.erase j,
        ((x j)⁻¹ - (zeroPoint x q T r)⁻¹) / ((x j)⁻¹ - (x r)⁻¹)) =
      ∏ r ∈ univ.erase j, (x j - zeroPoint x q T r) / (x j - x r) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun r hr => ?_
    have := hx0 j
    have := hx0 r
    have := hα r
    have : x j - x r ≠ 0 := sub_ne_zero.2 (hx.ne (mem_erase.1 hr).1.symm)
    have : x r - x j ≠ 0 := sub_ne_zero.2 (hx.ne (mem_erase.1 hr).1)
    field_simp
    ring
  rw [← hprod]
  have := hx0 j
  have := hα j
  field_simp
  ring

end QuantumAffine.RankOne
