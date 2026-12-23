/-
The higher quantum Serre relations with one linear entry, in the restricted quantum group.
-/
import Canon.Lemmas.QuantumGroup.RestrictedSerre
import Canon.Lemmas.QuantumGroup.RestrictedCommutation

/-!
# Higher Serre relations of degree one in the second index

For `N = 1 - a_ij` and `m ≥ N` the alternating sum
`∑ r, (-1)^r v^(r (N - m)) x^(r) y x^(m - r)` vanishes as soon as it vanishes for `m = N`, where
it is the quantum Serre relation: the sum for `m + 1` is, up to the invertible factor `[m + 1]`,
a `v`-commutator of the sum for `m` with `x`.  Hence the relation holds in Lusztig's integral
form and in the restricted quantum group at every value of the parameter.

* `QuantumGroup.sum_higherSerre_eq_zero`: the relation in an algebra over a field.
* `QuantumGroup.RestrictedUq.sum_higherSerre_E`, `QuantumGroup.RestrictedUq.sum_higherSerre_F`:
  the relation between the divided powers of the generators.
-/

namespace QuantumGroup

section Generic

variable {k U : Type*} [Field k] [Ring U] [Algebra k U] (v : kˣ)

/-- The alternating sum `∑ r, (-1)^r v^(r (N - m)) x^(r) y x^(m - r)`. -/
noncomputable def higherSerreSum (x y : U) (N m : ℕ) : U :=
  ∑ r ∈ Finset.range (m + 1),
    ((-1 : k) ^ r * ((v ^ ((r : ℤ) * ((N : ℤ) - m)) : kˣ) : k)) •
      (dividedPowerB v x r * y * dividedPowerB v x (m - r))

/-- The recursion `[m + 1] f (m + 1) = f m x - v^(N - 2 m - 1) x f m` of the alternating sums. -/
theorem qInt_smul_higherSerreSum_succ (hv : ∀ n : ℕ, qFactorial v n ≠ 0) (x y : U) (N m : ℕ) :
    qInt v ((m : ℤ) + 1) • higherSerreSum v x y N (m + 1) =
      higherSerreSum v x y N m * x -
        ((v ^ ((N : ℤ) - 2 * m - 1) : kˣ) : k) • (x * higherSerreSum v x y N m) := by
  have hx : ∀ n : ℕ, x * dividedPowerB v x n =
      qInt v ((n : ℤ) + 1) • dividedPowerB v x (n + 1) := fun n => mul_dividedPower v x (hv _)
  have hcomm : ∀ n : ℕ, dividedPowerB v x n * x = x * dividedPowerB v x n := fun n => by
    rw [dividedPowerB, smul_mul_assoc, mul_smul_comm, ← pow_succ, ← pow_succ']
  let T : ℕ → U := fun r => dividedPowerB v x r * y * dividedPowerB v x (m + 1 - r)
  let c : ℕ → k := fun r => (-1 : k) ^ r * ((v ^ ((r : ℤ) * ((N : ℤ) - m)) : kˣ) : k)
  have h1 : higherSerreSum v x y N m * x =
      ∑ r ∈ Finset.range (m + 2), (c r * qInt v ((m : ℤ) + 1 - r)) • T r := by
    rw [Finset.sum_range_succ _ (m + 1), higherSerreSum, Finset.sum_mul]
    have hz : qInt v ((m : ℤ) + 1 - ((m + 1 : ℕ) : ℤ)) = 0 := by
      rw [show (m : ℤ) + 1 - ((m + 1 : ℕ) : ℤ) = 0 by push_cast; ring, qInt_zero]
    rw [hz, mul_zero, zero_smul, add_zero]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [smul_mul_assoc, mul_assoc, hcomm, hx, mul_smul_comm, smul_smul]
    congr 2
    · congr 1
      rw [Nat.cast_sub hrm]
      ring
    · rw [show m - r + 1 = m + 1 - r by omega]
  have h2 : ((v ^ ((N : ℤ) - 2 * m - 1) : kˣ) : k) • (x * higherSerreSum v x y N m) =
      ∑ r ∈ Finset.range (m + 2),
        (-(((v ^ (-((m : ℤ) + 1 - r)) : kˣ) : k) * ((v ^ (-(r : ℤ)) : kˣ) : k) *
          ((-1 : k) ^ r * ((v ^ ((r : ℤ) * ((N : ℤ) - m)) : kˣ) : k)) * qInt v (r : ℤ))) •
          T r := by
    rw [Finset.sum_range_succ' _ (m + 1), higherSerreSum, Finset.mul_sum, Finset.smul_sum]
    rw [Nat.cast_zero, qInt_zero, mul_zero, neg_zero, zero_smul, add_zero]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [mul_smul_comm, ← mul_assoc, ← mul_assoc, hx, smul_mul_assoc, smul_mul_assoc, smul_smul,
      smul_smul]
    congr 2
    · rw [pow_succ]
      rw [Nat.cast_add, Nat.cast_one]
      simp only [mul_neg, mul_one, neg_mul, neg_neg]
      have he : ((v ^ (-((m : ℤ) + 1 - ((r : ℤ) + 1))) : kˣ) : k) *
            ((v ^ (-((r : ℤ) + 1)) : kˣ) : k) *
            ((v ^ (((r : ℤ) + 1) * ((N : ℤ) - m)) : kˣ) : k) =
          ((v ^ ((N : ℤ) - 2 * m - 1) : kˣ) : k) *
            ((v ^ ((r : ℤ) * ((N : ℤ) - m)) : kˣ) : k) := by
        rw [← Units.val_mul, ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add, ← zpow_add]
        congr 2
        ring
      linear_combination -((-1 : k) ^ r * qInt v ((r : ℤ) + 1)) * he
    · rw [show m - r = m + 1 - (r + 1) by omega]
  rw [h1, h2, higherSerreSum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [smul_smul, ← sub_smul]
  congr 1
  have hsplit := qInt_add v ((m : ℤ) + 1 - r) r
  rw [sub_add_cancel] at hsplit
  have hexp : ((v ^ ((r : ℤ) * ((N : ℤ) - ((m + 1 : ℕ) : ℤ))) : kˣ) : k) =
      ((v ^ ((r : ℤ) * ((N : ℤ) - m)) : kˣ) : k) * ((v ^ (-(r : ℤ)) : kˣ) : k) := by
    rw [← Units.val_mul, ← zpow_add]
    congr 2
    push_cast
    ring
  have hcancel := val_zpow_mul_neg v (r : ℤ)
  rw [hexp, hsplit]
  simp only [c]
  linear_combination ((-1 : k) ^ r * ((v ^ ((r : ℤ) * ((N : ℤ) - m)) : kˣ) : k) *
    qInt v ((m : ℤ) + 1 - r)) * hcancel

/-- If the quantum Serre element of `x` and `y` with exponent `N` vanishes, all the alternating
sums with `m ≥ N` vanish. -/
theorem sum_higherSerre_eq_zero (hv : ∀ n : ℕ, qFactorial v n ≠ 0) (x y : U) {N m : ℕ}
    (h : qSerre k v N x y = 0) (hm : N ≤ m) : higherSerreSum v x y N m = 0 := by
  induction m, hm using Nat.le_induction with
  | base =>
    refine Eq.trans (Finset.sum_congr rfl fun r _ => ?_)
      (sum_dividedPower_mul_mul_dividedPower v N (hv N) x y h)
    rw [sub_self, mul_zero, zpow_zero, Units.val_one, mul_one, Algebra.smul_def, map_pow, map_neg,
      map_one]
  | succ m _ ih =>
    have hq : qInt v ((m : ℤ) + 1) ≠ 0 := by
      intro h0
      exact hv (m + 1) (by rw [qFactorial_succ, h0, mul_zero])
    have := qInt_smul_higherSerreSum_succ v hv x y N m
    rw [ih, zero_mul, mul_zero, smul_zero, sub_zero] at this
    exact (smul_eq_zero.mp this).resolve_left hq

end Generic

namespace RestrictedUq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ)
  (B : Type*) [CommRing B] (ζ : Bˣ)

open Finset

/-- The higher Serre relation in the restricted quantum group, with `X` either `E` or `F`. -/
theorem sum_higherSerre_aux {i j : I} (N : ℕ)
    (X : I → Uq (RatFunc ℚ) (genericParameter ℚ) R)
    (hX : ∀ l n, dividedPowerB (genericParameter ℚ ^ C.d l) (X l) n ∈ Uq.lusztigForm ℤ ℚ R)
    (hS : qSerre (RatFunc ℚ) (genericParameter ℚ ^ C.d i) N (X i) (X j) = 0)
    {m : ℕ} (hm : N ≤ m) :
    ∑ r ∈ range (m + 1),
      ((-1 : B) ^ r * (((ζ ^ C.d i) ^ ((r : ℤ) * ((N : ℤ) - m)) : Bˣ) : B)) •
        (ofLusztigForm R B ζ ⟨_, hX i r⟩ * ofLusztigForm R B ζ ⟨_, hX j 1⟩ *
          ofLusztigForm R B ζ ⟨_, hX i (m - r)⟩) = 0 := by
  have hgen : ∀ n, qFactorial (genericParameter ℚ ^ C.d i) n ≠ 0 :=
    qFactorial_ne_zero _ (pow_zpow_eq_one (genericParameter ℚ) ratFuncX_zpow_eq_one
      (C.d_pos i).ne')
  let a : ℕ → laurentSubalgebra ℤ ℚ := fun r =>
    (-1) ^ r * (((parameterUnit ^ C.d i) ^ ((r : ℤ) * ((N : ℤ) - m)) :
      (laurentSubalgebra ℤ ℚ)ˣ) : laurentSubalgebra ℤ ℚ)
  have ha : ∀ r, ((a r : laurentSubalgebra ℤ ℚ) : RatFunc ℚ) = (-1) ^ r *
      (((genericParameter ℚ ^ C.d i) ^ ((r : ℤ) * ((N : ℤ) - m)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) := by
    intro r
    have h1 := map_val_zpow (parameterUnit ^ C.d i)
      (algebraMap (laurentSubalgebra ℤ ℚ) (RatFunc ℚ)) ((r : ℤ) * ((N : ℤ) - m))
    rw [map_pow, parameterUnit, map_unitOfMem] at h1
    change algebraMap (laurentSubalgebra ℤ ℚ) (RatFunc ℚ) (a r) = _
    rw [map_mul, map_pow, map_neg, map_one]
    exact congrArg (fun x => (-1 : RatFunc ℚ) ^ r * x) h1
  have key : ∑ r ∈ range (m + 1), a r •
      ((⟨_, hX i r⟩ : Uq.lusztigForm ℤ ℚ R) * ⟨_, hX j 1⟩ * ⟨_, hX i (m - r)⟩) = 0 := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    refine Eq.trans (sum_congr rfl fun r _ => ?_)
      (sum_higherSerre_eq_zero (genericParameter ℚ ^ C.d i) hgen (X i) (X j) hS hm)
    change ((a r : laurentSubalgebra ℤ ℚ) : RatFunc ℚ) •
      (dividedPowerB (genericParameter ℚ ^ C.d i) (X i) r *
        dividedPowerB (genericParameter ℚ ^ C.d j) (X j) 1 *
        dividedPowerB (genericParameter ℚ ^ C.d i) (X i) (m - r)) = _
    rw [ha r, dividedPower_one]
  have h := congrArg (ofLusztigForm R B ζ) key
  rw [map_sum, map_zero] at h
  refine Eq.trans (sum_congr rfl fun r _ => ?_) h
  have h3 : specializationHom B ζ (a r) =
      (-1) ^ r * (((ζ ^ C.d i) ^ ((r : ℤ) * ((N : ℤ) - m)) : Bˣ) : B) := by
    have h1 := map_val_zpow (parameterUnit ^ C.d i) (specializationHom B ζ)
      ((r : ℤ) * ((N : ℤ) - m))
    rw [map_pow, map_parameterUnit] at h1
    rw [map_mul, map_pow, map_neg, map_one]
    exact congrArg (fun x => (-1 : B) ^ r * x) h1
  rw [ofLusztigForm_smul, h3, map_mul, map_mul]

/-- The higher Serre relation between `E_i` and `E_j`, `i ≠ j`: for `m ≥ N = 1 - a_ij`,
`∑ r, (-1)^r ζ_i^(r (N - m)) E_i^(r) E_j E_i^(m - r) = 0` in the restricted quantum group. -/
theorem sum_higherSerre_E {i j : I} (hij : i ≠ j) {m : ℕ} (hm : C.serreExp i j ≤ m) :
    ∑ r ∈ range (m + 1),
      ((-1 : B) ^ r * (((ζ ^ C.d i) ^ ((r : ℤ) * ((C.serreExp i j : ℤ) - m)) : Bˣ) : B)) •
        (E R B ζ i r * E R B ζ j 1 * E R B ζ i (m - r)) = 0 :=
  sum_higherSerre_aux R B ζ (C.serreExp i j) (Uq.E (RatFunc ℚ) (genericParameter ℚ) R)
    (fun l n => Algebra.subset_adjoin (Or.inl (Or.inl ⟨l, n, rfl⟩))) (Uq.qSerre_E hij) hm

/-- The higher Serre relation between `F_i` and `F_j`, `i ≠ j`: for `m ≥ N = 1 - a_ij`,
`∑ r, (-1)^r ζ_i^(r (N - m)) F_i^(r) F_j F_i^(m - r) = 0` in the restricted quantum group. -/
theorem sum_higherSerre_F {i j : I} (hij : i ≠ j) {m : ℕ} (hm : C.serreExp i j ≤ m) :
    ∑ r ∈ range (m + 1),
      ((-1 : B) ^ r * (((ζ ^ C.d i) ^ ((r : ℤ) * ((C.serreExp i j : ℤ) - m)) : Bˣ) : B)) •
        (F R B ζ i r * F R B ζ j 1 * F R B ζ i (m - r)) = 0 :=
  sum_higherSerre_aux R B ζ (C.serreExp i j) (Uq.F (RatFunc ℚ) (genericParameter ℚ) R)
    (fun l n => Algebra.subset_adjoin (Or.inl (Or.inr ⟨l, n, rfl⟩))) (Uq.qSerre_F hij) hm

end RestrictedUq

end QuantumGroup
