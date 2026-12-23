import Canon.Other.Proofs.Lemmas.Combinatorics.PiecewiseQuasiPolynomial.ExponentialPolynomial
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Lattice sums with cyclotomic denominators

For integral vectors `α i`, `b` and `c` the sums
`∑ λ exp (2πi (⟨λ, b⟩ r + ⟨λ, c⟩) / (P r)) / ∏ i (1 - exp (2πi ⟨λ, α i⟩ / r))` over the residues
`λ` modulo `P r`, the terms with a vanishing denominator being zero, are quasi-polynomials in `r`
up to a power of `r`: by the sawtooth identity they count, with polynomial weights, the lattice
points of a family of polytopes depending affinely on `r`.

## Main results

* `Canon.exists_mem_piecewiseQuasiPolynomial_cyclotomicSum`
-/

noncomputable section

open Complex

namespace Canon

variable {l : ℕ}

/-- The sum over the residues modulo `N` of a character is `N` or zero. -/
theorem sum_range_exp_two_pi {N : ℕ} (hN : 0 < N) (a : ℤ) :
    ∑ k ∈ Finset.range N, exp (2 * Real.pi * I * a / N) ^ k =
      if (N : ℤ) ∣ a then (N : ℂ) else 0 := by
  have hNz : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hω : exp (2 * Real.pi * I * a / N) = exp (2 * Real.pi * I / N) ^ a := by
    rw [← exp_int_mul]
    congr 1
    field_simp
  split_ifs with h
  · rw [hω, (isPrimitiveRoot_exp N hN.ne').zpow_eq_one_iff_dvd a |>.2 h]
    simp
  · have hne : exp (2 * Real.pi * I * a / N) ≠ 1 := fun e =>
      h ((isPrimitiveRoot_exp N hN.ne').zpow_eq_one_iff_dvd a |>.1 (hω ▸ e))
    have h1 : exp (2 * Real.pi * I * a / N) ^ N = 1 := by
      rw [hω, ← zpow_natCast, ← zpow_mul, mul_comm a, zpow_mul, zpow_natCast,
        (isPrimitiveRoot_exp N hN.ne').pow_eq_one, one_zpow]
    rw [geom_sum_eq hne, h1]
    simp

/-- The sum over the residues modulo `N` in `l` coordinates of a character. -/
theorem sum_piFinset_exp_two_pi {N : ℕ} (hN : 0 < N) (a : Fin l → ℤ) :
    ∑ v ∈ Fintype.piFinset fun _ : Fin l => Finset.range N,
        exp (2 * Real.pi * I * (∑ k, (v k : ℤ) * a k : ℤ) / N) =
      ∏ k, if (N : ℤ) ∣ a k then (N : ℂ) else 0 := by
  rw [← Finset.prod_congr rfl fun k _ => sum_range_exp_two_pi hN (a k), Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [← exp_nat_mul, ← exp_sum]
  push_cast
  rw [Finset.mul_sum, Finset.sum_div]
  exact congrArg exp (Finset.sum_congr rfl fun k _ => by ring)

/-- A bounded multiple is exactly one of finitely many. -/
theorem ite_dvd_eq_sum_ite {N a B : ℤ} (hN : 0 < N) (ha : |a| ≤ B * N) :
    (if N ∣ a then (1 : ℂ) else 0) =
      ∑ z ∈ Finset.Icc (-B) B, (if 0 ≤ a - z * N then 1 else 0) *
        if 0 ≤ z * N - a then 1 else 0 := by
  have key : ∀ z : ℤ, ((if 0 ≤ a - z * N then (1 : ℂ) else 0) *
      if 0 ≤ z * N - a then 1 else 0) = if a = z * N then 1 else 0 := fun z => by
    split_ifs <;> first | (exfalso; omega) | simp
  simp only [key]
  split_ifs with h
  · obtain ⟨q, rfl⟩ := h
    have hq : q ∈ Finset.Icc (-B) B := by
      rw [abs_le] at ha
      rw [Finset.mem_Icc]
      constructor <;> nlinarith
    rw [Finset.sum_eq_single_of_mem q hq, if_pos (mul_comm N q)]
    intro z _ hz
    rw [if_neg]
    intro e
    exact hz (mul_left_cancel₀ hN.ne' (by linarith [e, mul_comm z N])).symm
  · refine (Finset.sum_eq_zero fun z _ => if_neg ?_).symm
    rintro rfl
    exact h (dvd_mul_left N z)

/-- Up to the power `r ^ card ι` the sum over the residues modulo `P r` of a character of rational
frequency divided by the product of the `1 - exp (2πi ⟨λ, α i⟩ / r)` is, for positive `r`, a
piecewise quasi-polynomial function of `r`. -/
theorem exists_mem_piecewiseQuasiPolynomial_cyclotomicSum {ι : Type*} [Fintype ι] {P : ℕ}
    (hP : 0 < P) (α : ι → Fin l → ℤ) (b c : Fin l → ℤ) :
    ∃ f ∈ piecewiseQuasiPolynomial ℤ, ∀ r : ℕ, 0 < r →
      (r : ℂ) ^ Fintype.card ι * ∑ v ∈ Fintype.piFinset fun _ : Fin l => Finset.range (P * r),
        exp (2 * Real.pi * I * (∑ k, (v k : ℤ) * (b k * r + c k) : ℤ) / (P * r : ℕ)) *
          ∏ i, (1 - exp (2 * Real.pi * I * (∑ k, (v k : ℤ) * α i k : ℤ) / r))⁻¹ = f r := by
  classical
  let e := Fintype.equivFin ι
  let β : Fin (Fintype.card ι) → Fin l → ℤ := fun i => α (e.symm i)
  let B : Fin l → ℤ := fun k => |b k| + |c k| + P * ∑ i, |β i k|
  let pr : (ℤ × (Fin (Fintype.card ι) → ℤ)) →ᵃ[ℤ] ℤ := (LinearMap.fst ℤ ℤ _).toAffineMap
  let pj (i : Fin (Fintype.card ι)) : (ℤ × (Fin (Fintype.card ι) → ℤ)) →ᵃ[ℤ] ℤ :=
    ((LinearMap.proj i).comp (LinearMap.snd ℤ ℤ _)).toAffineMap
  let A (k : Fin l) : (ℤ × (Fin (Fintype.card ι) → ℤ)) →ᵃ[ℤ] ℤ :=
    b k • pr + AffineMap.const ℤ (ℤ × (Fin (Fintype.card ι) → ℤ)) (c k) + ((P : ℤ) • ∑ i, β i k •
      ((LinearMap.proj i).comp (LinearMap.snd ℤ ℤ (Fin (Fintype.card ι) → ℤ)))).toAffineMap
  let w : (ℤ × (Fin (Fintype.card ι) → ℤ)) → ℂ := (fun _ => ((-1 : ℂ)) ^ Fintype.card ι) *
    (∏ i, ((fun x => (pj i x : ℂ)) - (fun _ => (2⁻¹ : ℂ)) * ((fun x => (pr x : ℂ)) - 1))) *
    ∏ k, (((fun _ => (P : ℂ)) * fun x => (pr x : ℂ)) * ∑ z ∈ Finset.Icc (-B k) (B k),
      (fun x => if 0 ≤ (A k - (z * P) • pr) x then 1 else 0) *
        fun x => if 0 ≤ ((z * P) • pr - A k) x then 1 else 0)
  have hw : w ∈ piecewiseQuasiPolynomial (ℤ × (Fin (Fintype.card ι) → ℤ)) :=
    mul_mem (mul_mem (piecewiseQuasiPolynomial.const_mem _)
      (prod_mem fun i _ => sub_mem (piecewiseQuasiPolynomial.intCast_mem _)
        (mul_mem (piecewiseQuasiPolynomial.const_mem _)
          (sub_mem (piecewiseQuasiPolynomial.intCast_mem _) (one_mem _)))))
      (prod_mem fun k _ => mul_mem (mul_mem (piecewiseQuasiPolynomial.const_mem _)
        (piecewiseQuasiPolynomial.intCast_mem _)) (sum_mem fun z _ =>
          mul_mem (piecewiseQuasiPolynomial.nonneg_mem _) (piecewiseQuasiPolynomial.nonneg_mem _)))
  refine ⟨_, sum_piFinset_mem_piecewiseQuasiPolynomial hw (fun _ => AffineMap.const ℤ ℤ 0)
    (fun _ => AffineMap.id ℤ ℤ - AffineMap.const ℤ ℤ 1), fun r hr => ?_⟩
  have hN : 0 < P * r := Nat.mul_pos hP hr
  have hrz : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
  have hPz : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hP.ne'
  have hA : ∀ (k : Fin l) (j : Fin (Fintype.card ι) → ℤ),
      A k ((r : ℤ), j) = b k * r + c k + P * ∑ i, β i k * j i := fun k j => by simp [A, pr]
  have hwj : ∀ j ∈ Fintype.piFinset fun _ : Fin (Fintype.card ι) => Finset.range r,
      w ((r : ℤ), fun i => (j i : ℤ)) = (∏ i, -((j i : ℂ) - ((r : ℂ) - 1) / 2)) *
        ∑ v ∈ Fintype.piFinset fun _ : Fin l => Finset.range (P * r),
          exp (2 * Real.pi * I *
            (∑ k, (v k : ℤ) * A k ((r : ℤ), fun i => (j i : ℤ)) : ℤ) / (P * r : ℕ)) := by
    intro j hj
    rw [sum_piFinset_exp_two_pi hN]
    simp only [w, Pi.mul_apply, Finset.prod_apply, Pi.sub_apply, Pi.one_apply, Finset.sum_apply]
    rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin, mul_assoc, mul_assoc]
    congr 1
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      simp [pj, pr]
      ring
    · refine Finset.prod_congr rfl fun k _ => ?_
      have hb : |A k ((r : ℤ), fun i => (j i : ℤ))| ≤ B k * (P * r : ℕ) := by
        rw [hA]
        rw [Fintype.mem_piFinset] at hj
        have h1 : |∑ i, β i k * (j i : ℤ)| ≤ (∑ i, |β i k|) * r := by
          rw [Finset.sum_mul]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [abs_mul, Nat.abs_cast]
          exact mul_le_mul_of_nonneg_left
            (by exact_mod_cast (Finset.mem_range.1 (hj i)).le) (abs_nonneg _)
        have hP1 : (1 : ℤ) ≤ P := by exact_mod_cast hP
        have hr1 : (1 : ℤ) ≤ r := by exact_mod_cast hr
        have hS : (0 : ℤ) ≤ ∑ i, |β i k| := Finset.sum_nonneg fun i _ => abs_nonneg _
        refine (abs_add_three _ _ _).trans ?_
        rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]
        push_cast
        have e1 : |b k| * r ≤ |b k| * (P * r) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hP1) (abs_nonneg _)
        have e2 : |c k| ≤ |c k| * (P * r) :=
          le_mul_of_one_le_right (abs_nonneg _) (one_le_mul_of_one_le_of_one_le hP1 hr1)
        have e3 : (P : ℤ) * |∑ i, β i k * (j i : ℤ)| ≤ P * (∑ i, |β i k|) * (P * r) := by
          refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hP1)
            (mul_nonneg (by positivity) hS)
        simp only [B]
        linarith
      have := ite_dvd_eq_sum_ite (N := ((P * r : ℕ) : ℤ)) (by exact_mod_cast hN) hb
      rw [← mul_one ((P * r : ℕ) : ℂ), ← mul_zero ((P * r : ℕ) : ℂ), ← mul_ite, this]
      simp [pr, mul_assoc]
  have hbox : (Fintype.piFinset fun _ : Fin (Fintype.card ι) =>
      Finset.Icc ((0 : ℤ)) ((r : ℤ) - 1)) =
      (Fintype.piFinset fun _ : Fin (Fintype.card ι) => Finset.range r).image
        fun j i => (j i : ℤ) := by
    ext j
    simp only [Fintype.mem_piFinset, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    refine ⟨fun h => ⟨fun i => (j i).toNat, fun i => (Int.toNat_lt' hr).2 (by have := h i; omega),
      funext fun i => Int.toNat_of_nonneg (h i).1⟩, ?_⟩
    rintro ⟨i, hi, rfl⟩ a
    have := hi a
    beta_reduce
    omega
  simp only [AffineMap.const_apply, AffineMap.coe_sub, Pi.sub_apply, AffineMap.id_apply]
  rw [hbox, Finset.sum_image (fun x _ y _ h => funext fun i => Int.ofNat_inj.1 (congrFun h i)),
    Finset.sum_congr rfl hwj]
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  set N : ℂ := ((P * r : ℕ) : ℂ)
  let z : Fin (Fintype.card ι) → ℂ := fun i =>
    exp (2 * Real.pi * I * (∑ k, (v k : ℤ) * β i k : ℤ) / r)
  have hz : ∀ i, ((r : ℂ) * (1 - z i)⁻¹) =
      ∑ m ∈ Finset.range r, -((m : ℂ) - ((r : ℂ) - 1) / 2) * z i ^ m := fun i => by
    have h1 : z i ^ r = 1 := by
      rw [← exp_nat_mul, mul_div_cancel₀ _ hrz, mul_comm (2 * (Real.pi : ℂ) * I),
        exp_int_mul_two_pi_mul_I]
    simp only [neg_mul, Finset.sum_neg_distrib, sum_sawtooth_mul_pow h1]
    ring
  have hprod : ∏ i, (1 - exp (2 * Real.pi * I * (∑ k, (v k : ℤ) * α i k : ℤ) / r))⁻¹ =
      ∏ i, (1 - z i)⁻¹ :=
    (Fintype.prod_equiv e.symm _ _ fun i => rfl).symm
  have key : (r : ℂ) ^ Fintype.card ι * ∏ i, (1 - z i)⁻¹ =
      ∑ j ∈ Fintype.piFinset fun _ : Fin (Fintype.card ι) => Finset.range r,
        ∏ i, -((j i : ℂ) - ((r : ℂ) - 1) / 2) * z i ^ j i := by
    rw [← Finset.prod_univ_sum (fun _ : Fin (Fintype.card ι) => Finset.range r)
        (fun i m => -((m : ℂ) - ((r : ℂ) - 1) / 2) * z i ^ m),
      ← Finset.prod_congr rfl fun i _ => hz i,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hprod, mul_left_comm, key, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.prod_mul_distrib, mul_left_comm]
  congr 1
  simp only [z, ← exp_nat_mul, ← exp_sum, ← exp_add]
  congr 1
  simp only [hA, N]
  push_cast
  simp only [Finset.mul_sum, Finset.sum_div, mul_add, add_div, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  field_simp

end Canon
