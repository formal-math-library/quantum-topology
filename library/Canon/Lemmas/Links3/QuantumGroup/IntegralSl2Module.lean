/-
Weight modules of the integral form of quantum `sl₂`: the second commutation formula, the modules
of the group `SL₂` and the weight representations away from roots of unity.
-/
import Canon.Lemmas.QuantumGroup.IdempotentedCommutation
import Canon.Lemmas.QuantumGroup.LusztigRep.Examples
import Canon.Lemmas.QuantumGroup.ReductiveDatumExamples
import Canon.Lemmas.QuantumGroup.RestrictedCommutation
import Canon.Lemmas.QuantumGroup.SquareSwitch
import Canon.Published3.QuantumGroup.IntegralSl2Module

/-!
# Weight modules of the integral form of quantum `sl₂`

* `Published3.QuantumGroup.IntegralSl2Module.F_E`: the formula for `F^(a) E^(b)`.
* `Published3.QuantumGroup.IntegralSl2Module.ofLusztigRep`: the module of an object of
  `Rep_q(SL₂)`.
* `Published3.QuantumGroup.IntegralSl2Module.ofPair`: over a field, at a parameter that is not a
  root of unity, the module of a graded space with operators `E`, `F` such that `E F - F E` is the
  quantum integer of the weight.
-/

universe u

open Finset

namespace Published3.QuantumGroup

open _root_.QuantumGroup

/-- The products of the coefficients of two opposite upper arguments cancel:
`∑ j, [x choose j] [-x choose m - j]` is `1` for `m = 0` and `0` otherwise. -/
theorem sum_qBinomialInt_mul_neg {k : Type*} [CommRing k] (q : kˣ) (x : ℤ) (m : ℕ) :
    ∑ j ∈ range (m + 1), qBinomialInt q x j * qBinomialInt q (-x) (m - j) =
      if m = 0 then 1 else 0 := by
  have h := qBinomialInt_add q (-x) x m
  have e : ∀ j ∈ range (m + 1), ((q ^ (-x) : kˣ) : k) ^ j * qBinomialInt q (-x) (m - j) *
      ((((q ^ x)⁻¹ : kˣ) : k) ^ (m - j) * qBinomialInt q x j) =
        ((q ^ (-x) : kˣ) : k) ^ m * (qBinomialInt q x j * qBinomialInt q (-x) (m - j)) := by
    intro j hj
    have hjm : m = j + (m - j) := by have := mem_range.1 hj; omega
    rw [← zpow_neg]
    conv_rhs => rw [hjm, pow_add, ← hjm]
    ring
  rw [neg_add_cancel, sum_congr rfl e, ← mul_sum] at h
  have hu : ((q ^ (-x) : kˣ) : k) ^ m * ((q ^ x : kˣ) : k) ^ m = 1 := by
    rw [← mul_pow, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, one_pow]
  have h0 : qBinomialInt q 0 m = if m = 0 then 1 else 0 := by
    cases m <;> simp [qBinomialInt]
  rw [h0] at h
  split_ifs with hm
  · subst hm
    simp [qBinomialInt_zero_right]
  · rw [if_neg hm] at h
    have := congrArg (fun y => ((q ^ x : kˣ) : k) ^ m * y) h
    simp only [mul_zero] at this
    rw [← mul_assoc, mul_comm (((q ^ x : kˣ) : k) ^ m), hu, one_mul] at this
    exact this.symm

namespace IntegralSl2Module

variable {k : Type*} [CommRing k] {q : kˣ} {V : Type*} [AddCommGroup V] [Module k V]

/-- On the vectors of weight `n` the products of the divided powers in the other order are
`F^(a) E^(b) = ∑_j [a - b - n choose j] E^(b - j) F^(a - j)`, where `0 ≤ j ≤ min a b`. -/
theorem F_E (M : IntegralSl2Module q V) (a b : ℕ) {n : ℤ} {v : V} (hv : v ∈ M.weight n) :
    M.F a (M.E b v) = ∑ j ∈ range (min a b + 1),
      qBinomialInt q (a - b - n) j • M.E (b - j) (M.F (a - j) v) := by
  set x : ℤ := a - b - n with hx
  have h1 : ∀ j ∈ range (min a b + 1), qBinomialInt q x j • M.E (b - j) (M.F (a - j) v) =
      ∑ i ∈ range (min a b + 1 - j), (qBinomialInt q x j * qBinomialInt q (-x) i) •
        M.F (a - (j + i)) (M.E (b - (j + i)) v) := by
    intro j hj
    have hj' := mem_range.1 hj
    have hb : ((b - j : ℕ) : ℤ) - ((a - j : ℕ) : ℤ) + n = -x := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), hx]
      ring
    rw [M.E_F _ _ _ _ hv, hb, smul_sum, show min (b - j) (a - j) + 1 = min a b + 1 - j by omega]
    refine sum_congr rfl fun i _ => ?_
    rw [smul_smul, Nat.sub_sub, Nat.sub_sub]
  rw [sum_congr rfl h1, ← sum_range_diag_flip (min a b + 1) fun j i =>
    (qBinomialInt q x j * qBinomialInt q (-x) i) • M.F (a - (j + i)) (M.E (b - (j + i)) v)]
  have h2 : ∀ m ∈ range (min a b + 1), (∑ j ∈ range (m + 1),
      (qBinomialInt q x j * qBinomialInt q (-x) (m - j)) •
        M.F (a - (j + (m - j))) (M.E (b - (j + (m - j))) v)) =
      if m = 0 then M.F a (M.E b v) else 0 := by
    intro m _
    have h3 : ∀ j ∈ range (m + 1), (qBinomialInt q x j * qBinomialInt q (-x) (m - j)) •
        M.F (a - (j + (m - j))) (M.E (b - (j + (m - j))) v) =
        (qBinomialInt q x j * qBinomialInt q (-x) (m - j)) • M.F (a - m) (M.E (b - m) v) := by
      intro j hj
      rw [show j + (m - j) = m by have := mem_range.1 hj; omega]
    rw [sum_congr rfl h3, ← sum_smul, sum_qBinomialInt_mul_neg]
    split_ifs with hm
    · subst hm
      rw [one_smul, Nat.sub_zero, Nat.sub_zero]
    · rw [zero_smul]
  rw [sum_congr rfl h2, sum_ite_eq' (range (min a b + 1)) 0 fun _ => M.F a (M.E b v),
    if_pos (mem_range.2 (Nat.succ_pos _))]

/-- An object of the category `Rep_q(SL₂)` is a weight module of the integral form: the weight
spaces are the graded pieces, and `E^(a)`, `F^(a)` act through the quantum group of `SL₂`. -/
noncomputable def ofLusztigRep {k : Type u} [CommRing k] {q : kˣ} (M : LusztigRep ReductiveDatum.sl2 k q) :
    IntegralSl2Module q M.V where
  weight := M.weight
  iSupIndep_weight := M.iSupIndep_weight
  iSup_weight := M.iSup_weight
  E a := M.ρ (RestrictedUq.E ReductiveDatum.sl2.latticeDatum k q 0 a)
  F a := M.ρ (RestrictedUq.F ReductiveDatum.sl2.latticeDatum k q 0 a)
  E_mem a n v hv := by
    have h := M.E_mem 0 a n v hv
    rwa [nsmul_eq_mul, mul_comm] at h
  F_mem a n v hv := by
    have h := M.F_mem 0 a n v hv
    rwa [nsmul_eq_mul, mul_comm] at h
  E_zero := by rw [RestrictedUq.E_zero, map_one]
  F_zero := by rw [RestrictedUq.F_zero, map_one]
  E_mul_E a b := by
    rw [← map_mul, RestrictedUq.E_mul_E, map_smul]
    exact congrArg (fun p => qBinomial p (a + b) a • _) (pow_one q)
  F_mul_F a b := by
    rw [← map_mul, RestrictedUq.F_mul_F, map_smul]
    exact congrArg (fun p => qBinomial p (a + b) a • _) (pow_one q)
  E_F a b n v hv := by
    rw [← Module.End.mul_apply, ← map_mul, RestrictedUq.E_mul_F, map_sum, LinearMap.sum_apply]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.1 hj
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
      M.kBinomial_apply _ _ _ _ _ (M.E_mem 0 (a - j) n v hv), map_smul]
    have h1 : ReductiveDatum.sl2.coroot 0 (n + (a - j) • ReductiveDatum.sl2.root 0) +
        (2 * (j : ℤ) - a - b) = a - b + n := by
      change n + (a - j) • (2 : ℤ) + (2 * (j : ℤ) - a - b) = a - b + n
      rw [nsmul_eq_mul, Nat.cast_sub (by omega)]
      ring
    rw [h1]
    exact congrArg (fun p => qBinomialInt p (a - b + n) j • _) (pow_one q)

/-- The powers of `E^(1)` are `[a]!` times the divided powers. -/
theorem E_one_pow (M : IntegralSl2Module q V) (a : ℕ) : M.E 1 ^ a = qFactorial q a • M.E a := by
  induction a with
  | zero => rw [pow_zero, qFactorial_zero, one_smul, M.E_zero]
  | succ a ih =>
    rw [pow_succ', ih, mul_smul_comm, M.E_mul_E, smul_smul, add_comm 1 a, qBinomial_one_right,
      qFactorial_succ]
    push_cast
    rfl

/-- The powers of `F^(1)` are `[a]!` times the divided powers. -/
theorem F_one_pow (M : IntegralSl2Module q V) (a : ℕ) : M.F 1 ^ a = qFactorial q a • M.F a := by
  induction a with
  | zero => rw [pow_zero, qFactorial_zero, one_smul, M.F_zero]
  | succ a ih =>
    rw [pow_succ', ih, mul_smul_comm, M.F_mul_F, smul_smul, add_comm 1 a, qBinomial_one_right,
      qFactorial_succ]
    push_cast
    rfl

/-- On the vectors of weight `n` the commutator of `E^(1)` and `F^(1)` is the quantum integer
`[n]`. -/
theorem E_one_F_one (M : IntegralSl2Module q V) {n : ℤ} {v : V} (hv : v ∈ M.weight n) :
    M.E 1 (M.F 1 v) - M.F 1 (M.E 1 v) = qInt q n • v := by
  rw [M.E_F 1 1 n v hv, min_self, sum_range_succ, sum_range_one, qBinomialInt_zero_right, one_smul,
    Nat.sub_zero, Nat.sub_self, M.E_zero, M.F_zero, add_sub_cancel_left, sub_self, zero_add]
  rw [Module.End.one_apply, Module.End.one_apply, (qBinomialInt_zero_and_one q n).2]

section Generic

variable {K : Type*} [Field K] {p : Kˣ} (hp : ∀ n : ℤ, p ^ n = 1 → n = 0) {W : Type*}
  [AddCommGroup W] [Module K W] {weight : ℤ → Submodule K W} {e f : Module.End K W}

include hp

/-- Away from roots of unity the divided powers of two operators `e`, `f` that shift the weights by
`2` and `-2`, and whose commutator is the quantum integer of the weight, are those of quantum
`sl₂`. -/
theorem isDividedPair (he : ∀ n, ∀ v ∈ weight n, e v ∈ weight (n + 2))
    (hf : ∀ n, ∀ v ∈ weight n, f v ∈ weight (n - 2))
    (hef : ∀ n, ∀ v ∈ weight n, e (f v) - f (e v) = qInt p n • v) :
    SquareSwitch.IsDividedPair p (fun n => (weight n : Set W))
      (fun a => dividedPowerB p e a) (fun a => dividedPowerB p f a) where
  e_zero x := by rw [dividedPower_zero, Module.End.one_apply]
  f_zero x := by rw [dividedPower_zero, Module.End.one_apply]
  e_succ j x := by
    rw [dividedPower_one, ← Module.End.mul_apply, mul_dividedPower _ _ (qFactorial_ne_zero p hp _),
      LinearMap.smul_apply]
  f_succ j x := by
    rw [dividedPower_one, ← Module.End.mul_apply, mul_dividedPower _ _ (qFactorial_ne_zero p hp _),
      LinearMap.smul_apply]
  e_mem j c x hx := by
    rw [dividedPowerB, LinearMap.smul_apply]
    refine (weight _).smul_mem _ ?_
    induction j with
    | zero => simpa using hx
    | succ j ih =>
      rw [pow_succ', Module.End.mul_apply]
      have := he _ _ ih
      push_cast
      rwa [show c + 2 * ((j : ℤ) + 1) = c + 2 * j + 2 by ring]
  f_mem j c x hx := by
    rw [dividedPowerB, LinearMap.smul_apply]
    refine (weight _).smul_mem _ ?_
    induction j with
    | zero => simpa using hx
    | succ j ih =>
      rw [pow_succ', Module.End.mul_apply]
      have := hf _ _ ih
      push_cast
      rwa [show c - 2 * ((j : ℤ) + 1) = c - 2 * j - 2 by ring]
  commutator {c x} hx := by
    rw [dividedPower_one, dividedPower_one]
    exact eq_add_of_sub_eq' (hef c x hx)

/-- Over a field, at a parameter that is not a root of unity, two operators `e`, `f` on a graded
space that shift the weights by `2` and `-2`, and whose commutator is the quantum integer of the
weight, make it a weight module of the integral form: the divided powers are
`E^(a) = e ^ a / [a]!` and `F^(a) = f ^ a / [a]!`. -/
noncomputable def ofPair (hind : iSupIndep weight) (hsup : ⨆ n, weight n = ⊤)
    (he : ∀ n, ∀ v ∈ weight n, e v ∈ weight (n + 2))
    (hf : ∀ n, ∀ v ∈ weight n, f v ∈ weight (n - 2))
    (hef : ∀ n, ∀ v ∈ weight n, e (f v) - f (e v) = qInt p n • v) : IntegralSl2Module p W where
  weight := weight
  iSupIndep_weight := hind
  iSup_weight := hsup
  E a := dividedPowerB p e a
  F a := dividedPowerB p f a
  E_mem a n v hv := (isDividedPair hp he hf hef).e_mem a hv
  F_mem a n v hv := (isDividedPair hp he hf hef).f_mem a hv
  E_zero := dividedPower_zero p e
  F_zero := dividedPower_zero p f
  E_mul_E a b := dividedPower_mul_dividedPower p e (qFactorial_ne_zero p hp _)
  F_mul_F a b := dividedPower_mul_dividedPower p f (qFactorial_ne_zero p hp _)
  E_F a b n v hv := by
    have hreg (j : ℕ) : IsSMulRegular W (qInt p ((j : ℤ) + 1)) :=
      smul_right_injective W (qInt_ne_zero p hp (by omega))
    rw [(isDividedPair hp he hf hef).e_f hreg hv a b]
    refine sum_congr rfl fun j _ => ?_
    rw [show n + (a : ℤ) - b = a - b + n by ring]

end Generic

end IntegralSl2Module

end Published3.QuantumGroup
