/-
The series of the universal R-matrix along a simple root, for weight representations of the
h-adic quantum group.
-/
import Canon.Lemmas.QuantumGroup.HadicWeightRep
import Canon.QuantumGroup.HadicWeightRepTensor
import Canon.QuantumGroup.QNumber

/-!
# The series of the R-matrix along a simple root

Let `M`, `N` be weight representations of the h-adic quantum group and `f : M ⊗ N → N ⊗ M` a
linear map that commutes with the action of `F_i` through the coproduct
`Δ F_i = F_i ⊗ 1 + K_i⁻¹ ⊗ F_i` and sends `v ⊗ w` to `q ^ (l, m) • w ⊗ v` for a vector `v` of
weight `l` killed by `E_i` and every vector `w` of a weight `m`. Then the values of `f` on the
tensors `F_i ^ k v ⊗ w` are those of the flip composed with the R-matrix of quantum `sl₂` at
`q_i = q ^ ((α_i, α_i) / 2)`:

`f (F_i ^ k v ⊗ w) = flip (∑ q_i ^ (n (n - 1) / 2) (q_i - q_i⁻¹) ^ n / [n]_{q_i}!`
`q ^ (l - (k - n) α_i, m - n α_i) E_i ^ n F_i ^ k v ⊗ F_i ^ n w)`,

the sum over `n ≤ k`.

## Main results

* `QuantumGroup.HadicWeightRep.smul_pow_E_pow_F_apply`: the action of `E_i ^ n` on `F_i ^ k v`.
* `QuantumGroup.HadicWeightRep.apply_pow_F_tmul_eq_comm_sum`: the formula above.
-/

open PowerSeries TensorProduct

noncomputable section

namespace QuantumGroup

/-- The series `q ^ c` has constant coefficient `1`. -/
theorem constantCoeff_coe_hadicPow (c : ℂ) : constantCoeff (hadicPow c : ℂ⟦X⟧) = 1 := by
  change constantCoeff (rescale c (exp ℂ)) = 1
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, coeff_exp]
  simp

/-- The quantum integer `[n + 1]` at `q ^ c` is the sum of the series `q ^ ((n - 2 j) c)` over
`j ≤ n`. -/
theorem qInt_hadicPow_succ (c : ℂ) (n : ℕ) :
    qInt (hadicPow c) ((n : ℤ) + 1) =
      ∑ j ∈ Finset.range (n + 1), (hadicPow (((n : ℂ) - 2 * (j : ℂ)) * c) : ℂ⟦X⟧) := by
  have h1 : ((n : ℤ) + 1).natAbs = n + 1 := by omega
  have h2 : ((n : ℤ) + 1).sign = 1 := Int.sign_eq_one_of_pos (by omega)
  rw [qInt, h1, h2, Int.cast_one, one_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hadicPow_int_mul]
  congr 2
  push_cast
  ring

/-- The quantum integer `[n + 1]` at `q ^ c` has constant coefficient `n + 1`. -/
theorem constantCoeff_qInt_hadicPow_succ (c : ℂ) (n : ℕ) :
    constantCoeff (qInt (hadicPow c) ((n : ℤ) + 1)) = (n : ℂ) + 1 := by
  rw [qInt_hadicPow_succ, map_sum]
  simp [constantCoeff_coe_hadicPow]

/-- The quantum factorials at `q ^ c` are invertible power series: their constant coefficients
are not zero. -/
theorem constantCoeff_qFactorial_hadicPow_ne_zero (c : ℂ) (n : ℕ) :
    constantCoeff (qFactorial (hadicPow c) n) ≠ 0 := by
  rw [qFactorial, map_prod]
  refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
  rw [constantCoeff_qInt_hadicPow_succ]
  exact Nat.cast_add_one_ne_zero j

namespace HadicWeightRep

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥]

section Pairing

variable (B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)) (l m n : Module.Dual ℂ 𝔥)

/-- The pairing is additive in its first argument: `(l - m, n) = (l, n) - (m, n)`. -/
theorem pairing_sub_left : pairing B (l - m) n = pairing B l n - pairing B m n := by
  rw [sub_eq_add_neg, pairing_add_left, pairing_neg_left, ← sub_eq_add_neg]

/-- The pairing is additive in its second argument: `(l, m - n) = (l, m) - (l, n)`. -/
theorem pairing_sub_right : pairing B l (m - n) = pairing B l m - pairing B l n := by
  rw [sub_eq_add_neg, pairing_add_right, pairing_neg_right, ← sub_eq_add_neg]

/-- The pairing with a multiple in the first place: `(k l, m) = k (l, m)`. -/
theorem pairing_nsmul_left (k : ℕ) : pairing B (k • l) m = k * pairing B l m := by
  induction k with
  | zero => rw [zero_smul, pairing_zero_left, Nat.cast_zero, zero_mul]
  | succ k ih => rw [succ_nsmul, pairing_add_left, ih, Nat.cast_succ, add_mul, one_mul]

/-- The pairing with a multiple in the second place: `(l, k m) = k (l, m)`. -/
theorem pairing_nsmul_right (k : ℕ) : pairing B l (k • m) = k * pairing B l m := by
  rw [pairing_comm, pairing_nsmul_left, pairing_comm]

end Pairing

section Scalars

variable {ι : Type*} (B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)) (α : ι → Module.Dual ℂ 𝔥)
  (i : ι) (l m : Module.Dual ℂ 𝔥)

/-- The scalar `q ^ (l, α_i) - q ^ (-(l, α_i))` by which `K_i - K_i⁻¹` multiplies the vectors of
weight `l`. -/
def cartanScalar : ℂ⟦X⟧ :=
  (hadicPow (pairing B l (α i)) : ℂ⟦X⟧) - (hadicPow (-pairing B l (α i)) : ℂ⟦X⟧)

/-- The scalar `s_j` with `(q_i - q_i⁻¹) E_i F_i ^ j v = s_j F_i ^ (j - 1) v` for a vector `v` of
weight `l` killed by `E_i`: the sum over `t < j` of the scalars of `K_i - K_i⁻¹` on the weights
`l - t α_i`. -/
def lowerScalar (j : ℕ) : ℂ⟦X⟧ :=
  ∑ t ∈ Finset.range j, cartanScalar B α i (l - t • α i)

/-- For `n ≤ k` the difference `s_(k + 1) - s_(k - n)` is the sum over `s ≤ n` of the scalars of
`K_i - K_i⁻¹` on the weights `l - (k - s) α_i`. -/
theorem lowerScalar_succ_sub (k n : ℕ) (hn : n ≤ k) :
    lowerScalar B α i l (k + 1) - lowerScalar B α i l (k - n) =
      ∑ s ∈ Finset.range (n + 1), cartanScalar B α i (l - (k - s) • α i) := by
  induction n with
  | zero =>
    rw [Nat.sub_zero, lowerScalar, lowerScalar, Finset.sum_range_succ, add_sub_cancel_left,
      Finset.sum_range_one, Nat.sub_zero]
  | succ n ih =>
    have hk : k - n = k - (n + 1) + 1 := by omega
    have h := ih (by omega)
    rw [hk, lowerScalar, lowerScalar, Finset.sum_range_succ _ (k - (n + 1)), ← lowerScalar,
      ← lowerScalar] at h
    rw [Finset.sum_range_succ _ (n + 1), ← h]
    ring

/-- The scalar of `K_i - K_i⁻¹` on the weight `l - t α_i` is `q ^ ((l, α_i) - t (α_i, α_i)) - q ^
(-((l, α_i) - t (α_i, α_i)))`. -/
theorem cartanScalar_sub_nsmul (t : ℕ) :
    cartanScalar B α i (l - t • α i) =
      (hadicPow (pairing B l (α i) - t * B (α i) (α i)) : ℂ⟦X⟧) -
        (hadicPow (-(pairing B l (α i) - t * B (α i) (α i))) : ℂ⟦X⟧) := by
  rw [cartanScalar, pairing_sub_left, pairing_nsmul_left, pairing_self]

/-- The identity of quantum numbers behind the series of the R-matrix along a simple root: for
`n ≤ k`, `q_i ^ n (s_(k + 1) - s_(k - n))` is
`[n + 1]_{q_i} (q ^ (l - (k - n) α_i, α_i) - q ^ (-(l - k α_i, α_i)))`. -/
theorem pow_mul_lowerScalar_succ_sub (k n : ℕ) (hn : n ≤ k) :
    (hadicPow (B (α i) (α i) / 2) : ℂ⟦X⟧) ^ n *
        (lowerScalar B α i l (k + 1) - lowerScalar B α i l (k - n)) =
      qInt (hadicPow (B (α i) (α i) / 2)) ((n : ℤ) + 1) *
        ((hadicPow (pairing B l (α i) - ((k : ℂ) - n) * B (α i) (α i)) : ℂ⟦X⟧) -
          (hadicPow (-pairing B l (α i) + k * B (α i) (α i)) : ℂ⟦X⟧)) := by
  set a := pairing B l (α i)
  set d := B (α i) (α i)
  rw [lowerScalar_succ_sub B α i l k n hn, qInt_hadicPow_succ, Finset.mul_sum, Finset.sum_mul,
    ← Units.val_pow_eq_pow_val, ← hadicPow_nat_mul]
  have h1 : ∀ s ∈ Finset.range (n + 1),
      (hadicPow (n * (d / 2)) : ℂ⟦X⟧) * cartanScalar B α i (l - (k - s) • α i) =
        (hadicPow (n * (d / 2) + a - ((k : ℂ) - s) * d) : ℂ⟦X⟧) -
          (hadicPow ((n - 2 * (s : ℂ)) * (d / 2) + (-a + k * d)) : ℂ⟦X⟧) := by
    intro s hs
    have hsk : s ≤ k := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)).trans hn
    rw [cartanScalar_sub_nsmul, mul_sub, ← Units.val_mul, ← Units.val_mul, ← hadicPow_add,
      ← hadicPow_add, Nat.cast_sub hsk]
    congr 3 <;> ring
  have h2 : ∀ j ∈ Finset.range (n + 1),
      (hadicPow ((n - 2 * (j : ℂ)) * (d / 2)) : ℂ⟦X⟧) *
          ((hadicPow (a - ((k : ℂ) - n) * d) : ℂ⟦X⟧) - (hadicPow (-a + k * d) : ℂ⟦X⟧)) =
        (hadicPow ((n - 2 * (j : ℂ)) * (d / 2) + (a - ((k : ℂ) - n) * d)) : ℂ⟦X⟧) -
          (hadicPow ((n - 2 * (j : ℂ)) * (d / 2) + (-a + k * d)) : ℂ⟦X⟧) := by
    intro j _
    rw [mul_sub, ← Units.val_mul, ← Units.val_mul, ← hadicPow_add, ← hadicPow_add]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib]
  congr 1
  rw [← Finset.sum_range_reflect (fun j =>
    (hadicPow ((n - 2 * (j : ℂ)) * (d / 2) + (a - ((k : ℂ) - n) * d)) : ℂ⟦X⟧)) (n + 1)]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hsn : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  rw [Nat.add_sub_cancel, Nat.cast_sub hsn]
  congr 2
  ring

/-- The coefficient `q_i ^ (n (n - 1) / 2) / [n]_{q_i}!` of the series of the R-matrix along the
simple root `α i`, where `q_i = q ^ ((α i, α i) / 2)`. -/
def seriesCoeff (n : ℕ) : ℂ⟦X⟧ :=
  (hadicPow (B (α i) (α i) / 2) : ℂ⟦X⟧) ^ (n * (n - 1) / 2) *
    (qFactorial (hadicPow (B (α i) (α i) / 2)) n)⁻¹

/-- The coefficient of index `n + 1` is that of index `n` times `q_i ^ n / [n + 1]_{q_i}`. -/
theorem seriesCoeff_succ (n : ℕ) :
    seriesCoeff B α i (n + 1) = (hadicPow (B (α i) (α i) / 2) : ℂ⟦X⟧) ^ n * seriesCoeff B α i n *
      (qInt (hadicPow (B (α i) (α i) / 2)) ((n : ℤ) + 1))⁻¹ := by
  have h : qFactorial (hadicPow (B (α i) (α i) / 2)) (n + 1) =
      qFactorial (hadicPow (B (α i) (α i) / 2)) n *
        qInt (hadicPow (B (α i) (α i) / 2)) ((n : ℤ) + 1) :=
    Finset.prod_range_succ _ _
  rw [seriesCoeff, seriesCoeff, Nat.triangle_succ, pow_add, h, PowerSeries.mul_inv_rev]
  ring

/-- For `n ≤ k`, the coefficient of index `n + 1` times `s_(k + 1) - s_(k - n)` is the coefficient
of index `n` times `q ^ (l - (k - n) α_i, α_i) - q ^ (-(l - k α_i, α_i))`. -/
theorem seriesCoeff_succ_mul_lowerScalar_sub (k n : ℕ) (hn : n ≤ k) :
    seriesCoeff B α i (n + 1) * (lowerScalar B α i l (k + 1) - lowerScalar B α i l (k - n)) =
      seriesCoeff B α i n *
        ((hadicPow (pairing B l (α i) - ((k : ℂ) - n) * B (α i) (α i)) : ℂ⟦X⟧) -
          (hadicPow (-pairing B l (α i) + k * B (α i) (α i)) : ℂ⟦X⟧)) := by
  have hinv : (qInt (hadicPow (B (α i) (α i) / 2)) ((n : ℤ) + 1))⁻¹ *
      qInt (hadicPow (B (α i) (α i) / 2)) ((n : ℤ) + 1) = 1 :=
    PowerSeries.inv_mul_cancel _ (by
      rw [constantCoeff_qInt_hadicPow_succ]
      exact Nat.cast_add_one_ne_zero n)
  have hq := pow_mul_lowerScalar_succ_sub B α i l k n hn
  calc seriesCoeff B α i (n + 1) * (lowerScalar B α i l (k + 1) - lowerScalar B α i l (k - n))
      = seriesCoeff B α i n * (qInt (hadicPow (B (α i) (α i) / 2)) ((n : ℤ) + 1))⁻¹ *
          ((hadicPow (B (α i) (α i) / 2) : ℂ⟦X⟧) ^ n *
            (lowerScalar B α i l (k + 1) - lowerScalar B α i l (k - n))) := by
        rw [seriesCoeff_succ]
        ring
    _ = seriesCoeff B α i n * ((qInt (hadicPow (B (α i) (α i) / 2)) ((n : ℤ) + 1))⁻¹ *
          qInt (hadicPow (B (α i) (α i) / 2)) ((n : ℤ) + 1)) *
          ((hadicPow (pairing B l (α i) - ((k : ℂ) - n) * B (α i) (α i)) : ℂ⟦X⟧) -
            (hadicPow (-pairing B l (α i) + k * B (α i) (α i)) : ℂ⟦X⟧)) := by
        rw [hq]
        ring
    _ = _ := by rw [hinv, mul_one]

/-- The scalar of `F_i ^ n w ⊗ F_i ^ (k - n) v` in the image of `F_i ^ k v ⊗ w` under the R-matrix
braiding, for `v` of weight `l` killed by `E_i` and `w` of weight `m`. -/
def seriesScalar (k n : ℕ) : ℂ⟦X⟧ :=
  seriesCoeff B α i n * (∏ t ∈ Finset.range n, lowerScalar B α i l (k - t)) *
    (hadicPow (pairing B (l - k • α i + n • α i) (m - n • α i)) : ℂ⟦X⟧)

/-- The scalar of index `n = k + 1` for the power `F_i ^ k` is zero. -/
theorem seriesScalar_self_succ (k : ℕ) : seriesScalar B α i l m k (k + 1) = 0 := by
  have h : ∏ t ∈ Finset.range (k + 1), lowerScalar B α i l (k - t) = 0 :=
    Finset.prod_eq_zero (Finset.self_mem_range_succ k) (by
      rw [Nat.sub_self, lowerScalar, Finset.sum_range_zero])
  rw [seriesScalar, h, mul_zero, zero_mul]

/-- The scalar of index `0` for the power `F_i ^ (k + 1)` is that for `F_i ^ k` times `q ^ (-(m,
α_i))`. -/
theorem seriesScalar_succ_zero (k : ℕ) :
    seriesScalar B α i l m (k + 1) 0 =
      seriesScalar B α i l m k 0 * (hadicPow (pairing B (m - 0 • α i) (-α i)) : ℂ⟦X⟧) := by
  simp only [seriesScalar, Finset.prod_range_zero, mul_one]
  rw [mul_assoc, ← Units.val_mul, ← hadicPow_add]
  congr 3
  simp only [zero_smul, add_zero, sub_zero, pairing_sub_left, pairing_nsmul_left,
    pairing_neg_right, pairing_comm B m (α i)]
  push_cast
  ring

/-- The recursion of the scalars, for `n ≤ k`: the scalar of index `n + 1` for `F_i ^ (k + 1)` is
the scalar of index `n` for `F_i ^ k`, minus `q ^ (-(l - k α_i, α_i))` times the scalar of index `n`
for `F_i ^ k` and the weight `m - α_i`, plus the scalar of index `n + 1` for `F_i ^ k` times `q ^
(-(m - (n + 1) α_i, α_i))`. -/
theorem seriesScalar_succ_succ (k n : ℕ) (hn : n ≤ k) :
    seriesScalar B α i l m (k + 1) (n + 1) =
      seriesScalar B α i l m k n -
        (hadicPow (pairing B (l - k • α i) (-α i)) : ℂ⟦X⟧) * seriesScalar B α i l (m - α i) k n +
        seriesScalar B α i l m k (n + 1) *
          (hadicPow (pairing B (m - (n + 1) • α i) (-α i)) : ℂ⟦X⟧) := by
  have hcore := seriesCoeff_succ_mul_lowerScalar_sub B α i l k n hn
  have hP1 : ∏ t ∈ Finset.range (n + 1), lowerScalar B α i l (k + 1 - t) =
      (∏ t ∈ Finset.range n, lowerScalar B α i l (k - t)) * lowerScalar B α i l (k + 1) := by
    rw [Finset.prod_range_succ']
    simp only [Nat.add_sub_add_right, Nat.sub_zero]
  have hP2 : ∏ t ∈ Finset.range (n + 1), lowerScalar B α i l (k - t) =
      (∏ t ∈ Finset.range n, lowerScalar B α i l (k - t)) * lowerScalar B α i l (k - n) :=
    Finset.prod_range_succ _ _
  set a := pairing B l (α i) with ha
  set b := pairing B (α i) m with hb
  set d := B (α i) (α i)
  set p := pairing B l m with hp
  have hb' : pairing B m (α i) = b := pairing_comm B m (α i)
  have hd' : pairing B (α i) (α i) = d := pairing_self B (α i)
  have e2 : (hadicPow (pairing B (l - k • α i + n • α i) (m - n • α i)) : ℂ⟦X⟧) =
      (hadicPow (pairing B (l - (k + 1) • α i + (n + 1) • α i) (m - (n + 1) • α i)) : ℂ⟦X⟧) *
        (hadicPow (a - ((k : ℂ) - n) * d) : ℂ⟦X⟧) := by
    rw [← Units.val_mul, ← hadicPow_add]
    congr 2
    simp only [pairing_sub_left, pairing_add_left, pairing_sub_right, pairing_nsmul_left,
      pairing_nsmul_right, hd', ← ha, ← hb, ← hp]
    push_cast
    ring
  have e3 : (hadicPow (pairing B (l - k • α i) (-α i)) : ℂ⟦X⟧) *
      (hadicPow (pairing B (l - k • α i + n • α i) (m - α i - n • α i)) : ℂ⟦X⟧) =
      (hadicPow (pairing B (l - (k + 1) • α i + (n + 1) • α i) (m - (n + 1) • α i)) : ℂ⟦X⟧) *
        (hadicPow (-a + k * d) : ℂ⟦X⟧) := by
    rw [← Units.val_mul, ← Units.val_mul, ← hadicPow_add, ← hadicPow_add]
    congr 2
    simp only [pairing_sub_left, pairing_add_left, pairing_sub_right, pairing_nsmul_left,
      pairing_nsmul_right, pairing_neg_right, hd', ← ha, ← hb, ← hp]
    push_cast
    ring
  have e4 : (hadicPow (pairing B (l - k • α i + (n + 1) • α i) (m - (n + 1) • α i)) : ℂ⟦X⟧) *
      (hadicPow (pairing B (m - (n + 1) • α i) (-α i)) : ℂ⟦X⟧) =
      (hadicPow (pairing B (l - (k + 1) • α i + (n + 1) • α i) (m - (n + 1) • α i)) : ℂ⟦X⟧) := by
    rw [← Units.val_mul, ← hadicPow_add]
    congr 2
    simp only [pairing_sub_left, pairing_add_left, pairing_sub_right, pairing_nsmul_left,
      pairing_nsmul_right, pairing_neg_right, hb', hd', ← ha, ← hb, ← hp]
    push_cast
    ring
  rw [seriesScalar, seriesScalar, seriesScalar, seriesScalar, hP1, hP2, e2]
  linear_combination
    ((∏ t ∈ Finset.range n, lowerScalar B α i l (k - t)) *
      (hadicPow (pairing B (l - (k + 1) • α i + (n + 1) • α i) (m - (n + 1) • α i)) : ℂ⟦X⟧)) *
        hcore +
    (seriesCoeff B α i n * ∏ t ∈ Finset.range n, lowerScalar B α i l (k - t)) * e3 -
    (seriesCoeff B α i (n + 1) * (∏ t ∈ Finset.range n, lowerScalar B α i l (k - t)) *
      lowerScalar B α i l (k - n)) * e4

end Scalars

variable {ι : Type*} [DecidableEq ι] {Λ : AddSubgroup (Module.Dual ℂ 𝔥)}
  {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)} {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

/-- The powers of `F i` lower the weight by multiples of the simple root `α i`. -/
theorem pow_F_mem_weightSpace (M : HadicWeightRep Λ B α) (i : ι) {l : Module.Dual ℂ 𝔥} {v : M.M}
    (hv : v ∈ weightSpace M.H l) (k : ℕ) : (M.F i ^ k) v ∈ weightSpace M.H (l - k • α i) := by
  induction k with
  | zero => simpa using hv
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, succ_nsmul, ← sub_sub]
    exact F_mem_weightSpace M i ih

/-- On a vector `v` of weight `l`, the commutator of `E_i` and `F_i` is given by `K_i - K_i⁻¹`:
`(q_i - q_i⁻¹) E_i F_i v = (q_i - q_i⁻¹) F_i E_i v + (q ^ (l, α_i) - q ^ (-(l, α_i))) v`. -/
theorem smul_E_F_apply (M : HadicWeightRep Λ B α) (i : ι) {l : Module.Dual ℂ 𝔥} {v : M.M}
    (hv : v ∈ weightSpace M.H l) :
    ((hadicPow (B (α i) (α i) / 2) : ℂ⟦X⟧) - (hadicPow (-(B (α i) (α i) / 2)) : ℂ⟦X⟧)) •
        M.E i (M.F i v) =
      ((hadicPow (B (α i) (α i) / 2) : ℂ⟦X⟧) - (hadicPow (-(B (α i) (α i) / 2)) : ℂ⟦X⟧)) •
        M.F i (M.E i v) + cartanScalar B α i l • v := by
  have h := congrArg (fun f => f v) (M.lie_E_F i i)
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, Module.End.mul_apply, if_true] at h
  rw [M.K_apply _ l v hv, M.K_apply _ l v hv, pairing_neg_right, ← sub_smul, smul_sub,
    sub_eq_iff_eq_add'] at h
  rw [h, cartanScalar]

/-- For a vector `v` of weight `l` killed by `E_i`:
`(q_i - q_i⁻¹) E_i F_i ^ (j + 1) v = s_(j + 1) F_i ^ j v`. -/
theorem smul_E_pow_F_succ_apply (M : HadicWeightRep Λ B α) (i : ι) {l : Module.Dual ℂ 𝔥}
    {v : M.M} (hv : v ∈ weightSpace M.H l) (hE : M.E i v = 0) (j : ℕ) :
    ((hadicPow (B (α i) (α i) / 2) : ℂ⟦X⟧) - (hadicPow (-(B (α i) (α i) / 2)) : ℂ⟦X⟧)) •
        M.E i ((M.F i ^ (j + 1)) v) = lowerScalar B α i l (j + 1) • (M.F i ^ j) v := by
  induction j with
  | zero =>
    rw [zero_add, pow_one, pow_zero, Module.End.one_apply, smul_E_F_apply M i hv, hE, map_zero,
      smul_zero, zero_add, lowerScalar, Finset.sum_range_one, zero_smul, sub_zero]
  | succ j ih =>
    rw [pow_succ' (M.F i) (j + 1), Module.End.mul_apply,
      smul_E_F_apply M i (pow_F_mem_weightSpace M i hv (j + 1)), ← map_smul, ih, map_smul,
      ← Module.End.mul_apply, ← pow_succ', ← add_smul, lowerScalar, lowerScalar,
      Finset.sum_range_succ _ (j + 1)]

/-- For a vector `v` of weight `l` killed by `E_i` and `n ≤ k`:
`(q_i - q_i⁻¹) ^ n E_i ^ n F_i ^ k v = s_k s_(k - 1) ⋯ s_(k - n + 1) F_i ^ (k - n) v`. -/
theorem smul_pow_E_pow_F_apply (M : HadicWeightRep Λ B α) (i : ι) {l : Module.Dual ℂ 𝔥}
    {v : M.M} (hv : v ∈ weightSpace M.H l) (hE : M.E i v = 0) (k n : ℕ) (hn : n ≤ k) :
    ((hadicPow (B (α i) (α i) / 2) : ℂ⟦X⟧) - (hadicPow (-(B (α i) (α i) / 2)) : ℂ⟦X⟧)) ^ n •
        (M.E i ^ n) ((M.F i ^ k) v) =
      (∏ t ∈ Finset.range n, lowerScalar B α i l (k - t)) • (M.F i ^ (k - n)) v := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hk : k - n = k - (n + 1) + 1 := by omega
    rw [pow_succ' (M.E i) n, Module.End.mul_apply, pow_succ', mul_smul,
      ← map_smul (M.E i) (_ ^ n), ih (by omega), map_smul, smul_comm, hk,
      smul_E_pow_F_succ_apply M i hv hE, ← hk, smul_smul, Finset.prod_range_succ]

/-- Let `f : M ⊗ N → N ⊗ M` be a linear map that commutes with the action of `F_i` through the
coproduct `Δ F_i = F_i ⊗ 1 + K_i⁻¹ ⊗ F_i` and sends `v ⊗ w` to `q ^ (l, m) • w ⊗ v` for a vector
`v` of weight `l` and every vector `w` of a weight `m`. Then `f` sends `F_i ^ k v ⊗ w` to the sum
over `n ≤ k` of the vectors `F_i ^ n w ⊗ F_i ^ (k - n) v` with the scalars `seriesScalar`. -/
theorem apply_pow_F_tmul_eq_sum_seriesScalar (M N : HadicWeightRep Λ B α)
    (f : M.M ⊗[ℂ⟦X⟧] N.M →ₗ[ℂ⟦X⟧] N.M ⊗[ℂ⟦X⟧] M.M) (i : ι)
    (hF : f ∘ₗ (TensorProduct.map (M.F i) LinearMap.id +
        TensorProduct.map (M.K (-α i)) (N.F i)) =
      (TensorProduct.map (N.F i) LinearMap.id + TensorProduct.map (N.K (-α i)) (M.F i)) ∘ₗ f)
    {l : Module.Dual ℂ 𝔥} {v : M.M} (hv : v ∈ weightSpace M.H l)
    (h : ∀ (m : Module.Dual ℂ 𝔥) (w : N.M), w ∈ weightSpace N.H m →
      f (v ⊗ₜ[ℂ⟦X⟧] w) = (hadicPow (pairing B l m) : ℂ⟦X⟧) • (w ⊗ₜ[ℂ⟦X⟧] v))
    (k : ℕ) : ∀ (m : Module.Dual ℂ 𝔥) (w : N.M), w ∈ weightSpace N.H m →
      f ((M.F i ^ k) v ⊗ₜ[ℂ⟦X⟧] w) = ∑ n ∈ Finset.range (k + 1),
        seriesScalar B α i l m k n • ((N.F i ^ n) w ⊗ₜ[ℂ⟦X⟧] (M.F i ^ (k - n)) v) := by
  induction k with
  | zero =>
    intro m w hw
    rw [pow_zero, Module.End.one_apply, h m w hw, Finset.sum_range_one]
    simp [seriesScalar, seriesCoeff, qFactorial]
  | succ k ih =>
    intro m w hw
    have hFw : N.F i w ∈ weightSpace N.H (m - α i) := F_mem_weightSpace N i hw
    have hk := pow_F_mem_weightSpace M i hv k
    have h1 := LinearMap.congr_fun hF ((M.F i ^ k) v ⊗ₜ[ℂ⟦X⟧] w)
    simp only [LinearMap.comp_apply, LinearMap.add_apply, TensorProduct.map_tmul,
      LinearMap.id_apply, map_add] at h1
    rw [M.K_apply _ _ _ hk, ← TensorProduct.smul_tmul', map_smul] at h1
    have s1 : TensorProduct.map (N.F i) LinearMap.id (f ((M.F i ^ k) v ⊗ₜ[ℂ⟦X⟧] w)) =
        ∑ n ∈ Finset.range (k + 1), seriesScalar B α i l m k n •
          ((N.F i ^ (n + 1)) w ⊗ₜ[ℂ⟦X⟧] (M.F i ^ (k + 1 - (n + 1))) v) := by
      rw [ih m w hw, map_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [map_smul, TensorProduct.map_tmul, LinearMap.id_apply, ← Module.End.mul_apply,
        ← pow_succ', Nat.add_sub_add_right]
    have s2 : TensorProduct.map (N.K (-α i)) (M.F i) (f ((M.F i ^ k) v ⊗ₜ[ℂ⟦X⟧] w)) =
        ∑ n ∈ Finset.range (k + 1), (seriesScalar B α i l m k n *
          (hadicPow (pairing B (m - n • α i) (-α i)) : ℂ⟦X⟧)) •
            ((N.F i ^ n) w ⊗ₜ[ℂ⟦X⟧] (M.F i ^ (k + 1 - n)) v) := by
      rw [ih m w hw, map_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hnk : n ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      rw [map_smul, TensorProduct.map_tmul, N.K_apply _ _ _ (pow_F_mem_weightSpace N i hw n),
        ← TensorProduct.smul_tmul', smul_smul, ← Module.End.mul_apply, ← pow_succ',
        Nat.succ_sub hnk]
    have s3 : f ((M.F i ^ k) v ⊗ₜ[ℂ⟦X⟧] N.F i w) =
        ∑ n ∈ Finset.range (k + 1), seriesScalar B α i l (m - α i) k n •
          ((N.F i ^ (n + 1)) w ⊗ₜ[ℂ⟦X⟧] (M.F i ^ (k + 1 - (n + 1))) v) := by
      rw [ih (m - α i) (N.F i w) hFw]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← Module.End.mul_apply, ← pow_succ, Nat.add_sub_add_right]
    have s2' : (∑ n ∈ Finset.range (k + 1), (seriesScalar B α i l m k n *
          (hadicPow (pairing B (m - n • α i) (-α i)) : ℂ⟦X⟧)) •
            ((N.F i ^ n) w ⊗ₜ[ℂ⟦X⟧] (M.F i ^ (k + 1 - n)) v)) =
        (∑ n ∈ Finset.range (k + 1), (seriesScalar B α i l m k (n + 1) *
          (hadicPow (pairing B (m - (n + 1) • α i) (-α i)) : ℂ⟦X⟧)) •
            ((N.F i ^ (n + 1)) w ⊗ₜ[ℂ⟦X⟧] (M.F i ^ (k + 1 - (n + 1))) v)) +
          seriesScalar B α i l m (k + 1) 0 •
            ((N.F i ^ 0) w ⊗ₜ[ℂ⟦X⟧] (M.F i ^ (k + 1 - 0)) v) := by
      rw [seriesScalar_succ_zero, ← Finset.sum_range_succ' (fun n =>
        (seriesScalar B α i l m k n * (hadicPow (pairing B (m - n • α i) (-α i)) : ℂ⟦X⟧)) •
          ((N.F i ^ n) w ⊗ₜ[ℂ⟦X⟧] (M.F i ^ (k + 1 - n)) v)), Finset.sum_range_succ _ (k + 1),
        seriesScalar_self_succ, zero_mul, zero_smul, add_zero]
    have aux : ∀ (a b c d : ℂ⟦X⟧) (z : N.M ⊗[ℂ⟦X⟧] M.M),
        a • z + d • z - b • c • z = (a - b * c + d) • z := fun a b c d z => by
      rw [add_smul, sub_smul, mul_smul, add_sub_right_comm]
    rw [pow_succ', Module.End.mul_apply, eq_sub_of_add_eq h1, s1, s2, s3, s2',
      Finset.sum_range_succ' _ (k + 1), Finset.smul_sum, ← add_assoc, ← Finset.sum_add_distrib,
      add_sub_right_comm, ← Finset.sum_sub_distrib]
    refine congrArg (· + _) (Finset.sum_congr rfl fun n hn => ?_)
    rw [seriesScalar_succ_succ B α i l m k n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))]
    exact aux _ _ _ _ _

/-- **The series of the R-matrix along a simple root.** Let `f : M ⊗ N → N ⊗ M` be a linear map
that commutes with the action of `F_i` through the coproduct `Δ F_i = F_i ⊗ 1 + K_i⁻¹ ⊗ F_i` and
sends `v ⊗ w` to `q ^ (l, m) • w ⊗ v` for a vector `v` of weight `l` killed by `E_i` and every
vector `w` of a weight `m`. Then `f` sends `F_i ^ k v ⊗ w` to the flip of the sum over `n ≤ k` of
`q_i ^ (n (n - 1) / 2) (q_i - q_i⁻¹) ^ n / [n]_{q_i}! q ^ (l - (k - n) α_i, m - n α_i)` times
`E_i ^ n F_i ^ k v ⊗ F_i ^ n w`, where `q_i = q ^ ((α_i, α_i) / 2)`: the value of the flip
composed with the R-matrix of quantum `sl₂`. -/
theorem apply_pow_F_tmul_eq_comm_sum (M N : HadicWeightRep Λ B α)
    (f : M.M ⊗[ℂ⟦X⟧] N.M →ₗ[ℂ⟦X⟧] N.M ⊗[ℂ⟦X⟧] M.M) (i : ι)
    (hF : f ∘ₗ (TensorProduct.map (M.F i) LinearMap.id +
        TensorProduct.map (M.K (-α i)) (N.F i)) =
      (TensorProduct.map (N.F i) LinearMap.id + TensorProduct.map (N.K (-α i)) (M.F i)) ∘ₗ f)
    {l : Module.Dual ℂ 𝔥} {v : M.M} (hv : v ∈ weightSpace M.H l) (hE : M.E i v = 0)
    (h : ∀ (m : Module.Dual ℂ 𝔥) (w : N.M), w ∈ weightSpace N.H m →
      f (v ⊗ₜ[ℂ⟦X⟧] w) = (hadicPow (pairing B l m) : ℂ⟦X⟧) • (w ⊗ₜ[ℂ⟦X⟧] v))
    (k : ℕ) {m : Module.Dual ℂ 𝔥} {w : N.M} (hw : w ∈ weightSpace N.H m) :
    f ((M.F i ^ k) v ⊗ₜ[ℂ⟦X⟧] w) =
      TensorProduct.comm ℂ⟦X⟧ M.M N.M (∑ n ∈ Finset.range (k + 1),
        ((hadicPow (B (α i) (α i) / 2) : ℂ⟦X⟧) ^ (n * (n - 1) / 2) *
            ((hadicPow (B (α i) (α i) / 2) : ℂ⟦X⟧) -
              (hadicPow (-(B (α i) (α i) / 2)) : ℂ⟦X⟧)) ^ n *
            (qFactorial (hadicPow (B (α i) (α i) / 2)) n)⁻¹ *
            (hadicPow (pairing B (l - k • α i + n • α i) (m - n • α i)) : ℂ⟦X⟧)) •
          ((M.E i ^ n) ((M.F i ^ k) v) ⊗ₜ[ℂ⟦X⟧] (N.F i ^ n) w)) := by
  rw [apply_pow_F_tmul_eq_sum_seriesScalar M N f i hF hv h k m w hw, map_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hP := smul_pow_E_pow_F_apply M i hv hE k n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
  rw [map_smul, TensorProduct.comm_tmul]
  calc seriesScalar B α i l m k n • ((N.F i ^ n) w ⊗ₜ[ℂ⟦X⟧] (M.F i ^ (k - n)) v)
      = (seriesCoeff B α i n *
          (hadicPow (pairing B (l - k • α i + n • α i) (m - n • α i)) : ℂ⟦X⟧)) •
            ((N.F i ^ n) w ⊗ₜ[ℂ⟦X⟧]
              ((∏ t ∈ Finset.range n, lowerScalar B α i l (k - t)) • (M.F i ^ (k - n)) v)) := by
        rw [TensorProduct.tmul_smul, smul_smul, seriesScalar]
        congr 1
        ring
    _ = _ := by
        rw [← hP, TensorProduct.tmul_smul, smul_smul, seriesCoeff]
        congr 1
        ring

end HadicWeightRep

end QuantumGroup
