/-
Modules of rank two over the currents of `sl₂`.
-/
import Canon.Lemmas.QuantumAffine.RankOne.Fibre
import Mathlib.Data.Complex.Basic

/-!
# Modules of rank two

The pairs of elements of a commutative algebra carry operators with the relations of the quantum
loop algebra of `sl₂`, for every unit `b` of the algebra as evaluation parameter and for suitable
units `l` and `m` as values of the zero mode.  Usually these are `q` and `q⁻¹`, up to a common sign.
For `q ^ 4 = 1` every unit `l` is possible, with `m = -l`.

## Main result

* `QuantumAffine.RankOne.slTwoRelations_pair`: the relations hold.
-/

open Module

namespace QuantumAffine.RankOne

variable {A : Type*} [CommRing A] [Algebra ℂ A]

/-- The operator on pairs with a given matrix. -/
noncomputable def pairOp (a b c d : A) : End ℂ (A × A) :=
  (LinearMap.mulLeft ℂ a ∘ₗ LinearMap.fst ℂ A A + LinearMap.mulLeft ℂ b ∘ₗ LinearMap.snd ℂ A A).prod
    (LinearMap.mulLeft ℂ c ∘ₗ LinearMap.fst ℂ A A + LinearMap.mulLeft ℂ d ∘ₗ LinearMap.snd ℂ A A)

@[simp]
theorem pairOp_apply (a b c d : A) (v : A × A) :
    pairOp a b c d v = (a * v.1 + b * v.2, c * v.1 + d * v.2) := rfl

/-- The operators multiply as their matrices. -/
theorem pairOp_mul (a b c d a' b' c' d' : A) : pairOp a b c d * pairOp a' b' c' d' =
    pairOp (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') := by
  refine LinearMap.ext fun v => Prod.ext ?_ ?_ <;> simp <;> ring

/-- A multiple of an operator. -/
theorem smul_pairOp (z : ℂ) (a b c d : A) :
    z • pairOp a b c d = pairOp (z • a) (z • b) (z • c) (z • d) := by
  refine LinearMap.ext fun v => Prod.ext ?_ ?_ <;> simp [smul_add]

/-- The difference of two operators. -/
theorem pairOp_sub (a b c d a' b' c' d' : A) : pairOp a b c d - pairOp a' b' c' d' =
    pairOp (a - a') (b - b') (c - c') (d - d') := by
  refine LinearMap.ext fun v => Prod.ext ?_ ?_ <;> simp <;> ring

/-- A sum of operators. -/
theorem sum_pairOp {ι : Type*} (s : Finset ι) (a b c d : ι → A) :
    ∑ i ∈ s, pairOp (a i) (b i) (c i) (d i) =
      pairOp (∑ i ∈ s, a i) (∑ i ∈ s, b i) (∑ i ∈ s, c i) (∑ i ∈ s, d i) := by
  refine LinearMap.ext fun v => Prod.ext ?_ ?_ <;>
    simp [LinearMap.sum_apply, Prod.fst_sum, Prod.snd_sum, Finset.sum_add_distrib, Finset.sum_mul]

/-- The modes of the series `(l - x b u) / (1 - b u)`. -/
def ratioMode (l x b : A) (s : ℕ) : A :=
  if s = 0 then l else (l - x) * b ^ s

omit [Algebra ℂ A] in
/-- The logarithmic derivative of the series, for `x` the inverse of `l`. -/
theorem natCast_mul_ratioMode {l x : A} (hl : l * x = 1) (b : A) (s : ℕ) :
    (s : A) * ratioMode l x b s = ∑ t ∈ Finset.range s,
      b ^ (t + 1) * (1 - x ^ (2 * (t + 1))) * ratioMode l x b (s - 1 - t) := by
  obtain _ | n := s
  · simp
  have h : ∀ n : ℕ, (l - x) * ∑ t ∈ Finset.range n, (1 - x ^ (2 * (t + 1))) +
      (1 - x ^ (2 * (n + 1))) * l = (n + 1) * (l - x) := fun n => by
    induction n with
    | zero => simp; linear_combination -x * hl
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add]
      push_cast
      linear_combination ih - x ^ (2 * n + 3) * hl
  rw [Finset.sum_range_succ]
  simp only [ratioMode, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, Nat.sub_self, if_true]
  have h1 : ∑ t ∈ Finset.range n, b ^ (t + 1) * (1 - x ^ (2 * (t + 1))) *
      (if n - t = 0 then l else (l - x) * b ^ (n - t)) =
        b ^ (n + 1) * ((l - x) * ∑ t ∈ Finset.range n, (1 - x ^ (2 * (t + 1)))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht' := Finset.mem_range.1 ht
    rw [if_neg (by omega), show n + 1 = (t + 1) + (n - t) by omega, pow_add b (t + 1)]
    ring
  rw [h1]
  push_cast
  linear_combination -b ^ (n + 1) * h n

/-- The logarithmic derivative of a diagonal series. -/
theorem natCast_smul_pairOp (l m b : Aˣ) (s : ℕ) :
    (s : ℂ) • pairOp (ratioMode (l : A) ↑l⁻¹ b s) 0 0 (ratioMode (m : A) ↑m⁻¹ b s) =
      ∑ t ∈ Finset.range s,
        pairOp (((b ^ (t + 1) : Aˣ) : A) * (1 - ((l⁻¹ ^ (2 * (t + 1)) : Aˣ) : A))) 0 0
            (((b ^ (t + 1) : Aˣ) : A) * (1 - ((m⁻¹ ^ (2 * (t + 1)) : Aˣ) : A))) *
          pairOp (ratioMode (l : A) ↑l⁻¹ b (s - 1 - t)) 0 0
            (ratioMode (m : A) ↑m⁻¹ b (s - 1 - t)) := by
  have h (t : ℕ) := pairOp_mul (((b ^ (t + 1) : Aˣ) : A) * (1 - ((l⁻¹ ^ (2 * (t + 1)) : Aˣ) : A)))
    0 0 (((b ^ (t + 1) : Aˣ) : A) * (1 - ((m⁻¹ ^ (2 * (t + 1)) : Aˣ) : A)))
    (ratioMode (l : A) ↑l⁻¹ b (s - 1 - t)) 0 0 (ratioMode (m : A) ↑m⁻¹ b (s - 1 - t))
  rw [Finset.sum_congr rfl fun t _ => h t, sum_pairOp, smul_pairOp]
  simp only [mul_zero, zero_mul, add_zero, zero_add, Finset.sum_const_zero, smul_zero,
    Units.val_pow_eq_pow_val, ← natCast_mul_ratioMode l.mul_inv, ← natCast_mul_ratioMode m.mul_inv,
    Nat.cast_smul_eq_nsmul, nsmul_eq_mul]

variable {q : ℂˣ} {l m b : Aˣ}

/-- **Modules of rank two.** Pairs of elements of an algebra, with a unit `b` as evaluation
parameter and units `l` and `m` as values of `K`. -/
theorem slTwoRelations_pair (hq : (q : ℂ) - (q : ℂ)⁻¹ ≠ 0)
    (hm : (m : A) = ((q : ℂ) ^ 2)⁻¹ • (l : A)) (hlm : (m : A) - ↑m⁻¹ = -(l - ↑l⁻¹))
    (hpow : ∀ n : ℤ, ((l ^ (-(2 * n)) : Aˣ) : A) - ((m ^ (-(2 * n)) : Aˣ) : A) =
      algebraMap ℂ A (((q : ℂ) ^ 2)⁻¹ ^ n - ((q : ℂ) ^ 2) ^ n)) :
    SlTwoRelations (q : ℂ)
      (fun n => pairOp 0 (((q : ℂ) - (q : ℂ)⁻¹)⁻¹ • ((l - ↑l⁻¹ : A) * ((b ^ n : Aˣ) : A))) 0 0)
      (fun n => pairOp 0 0 ((b ^ n : Aˣ) : A) 0)
      (fun n => (((q : ℂ) - (q : ℂ)⁻¹) * n)⁻¹ •
        pairOp (((b ^ n : Aˣ) : A) * (1 - ((l ^ (-(2 * n)) : Aˣ) : A))) 0 0
          (((b ^ n : Aˣ) : A) * (1 - ((m ^ (-(2 * n)) : Aˣ) : A))))
      (fun s => pairOp (ratioMode l ↑l⁻¹ b s) 0 0 (ratioMode m ↑m⁻¹ b s))
      (fun s => pairOp (ratioMode ↑l⁻¹ l ↑b⁻¹ s) 0 0 (ratioMode ↑m⁻¹ m ↑b⁻¹ s)) := by
  have hcomm : ∀ a d a' d' : A, Commute (pairOp a 0 0 d) (pairOp a' 0 0 d') := fun a d a' d' => by
    rw [commute_iff_eq, pairOp_mul, pairOp_mul]
    simp [mul_comm]
  have hz (u : Aˣ) (t : ℕ) : u ^ (-(2 * ((t + 1 : ℕ) : ℤ))) = u⁻¹ ^ (2 * (t + 1)) := by
    rw [inv_pow, ← zpow_natCast, ← zpow_neg]
    push_cast
    rfl
  refine ⟨fun _ _ => hcomm _ _ _ _, fun _ _ => hcomm _ _ _ _, fun _ _ => hcomm _ _ _ _,
    fun _ _ => ((hcomm _ _ _ _).smul_left _).smul_right _, fun _ _ => (hcomm _ _ _ _).smul_left _,
    fun _ _ => (hcomm _ _ _ _).smul_left _, ?_, fun n => ?_, fun n => ?_, fun s => ?_, fun s => ?_,
    fun r n hr => ?_, fun r n hr => ?_, fun a n => ?_, fun a n => ?_, fun a c => ?_⟩
  · rw [pairOp_mul]
    refine LinearMap.ext fun v => Prod.ext ?_ ?_ <;> simp [ratioMode]
  · rw [pairOp_mul, pairOp_mul, smul_pairOp]
    simp [ratioMode, hm, mul_comm]
  · rw [pairOp_mul, pairOp_mul, smul_pairOp]
    have hq2 : (q : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 q.ne_zero
    simp only [ratioMode, if_true, hm, mul_zero, zero_mul, add_zero, zero_add, smul_zero,
      mul_smul_comm, smul_mul_assoc, smul_smul]
    rw [mul_inv_cancel_left₀ hq2, mul_comm (l : A)]
  · refine (natCast_smul_pairOp l m b s).trans (Finset.sum_congr rfl fun t _ => ?_)
    have ht : ((q : ℂ) - (q : ℂ)⁻¹) * (t + 1 : ℕ) ≠ 0 :=
      mul_ne_zero hq (Nat.cast_ne_zero.2 t.succ_ne_zero)
    rw [smul_mul_assoc, smul_smul, Int.cast_natCast, mul_inv_cancel₀ ht, one_smul, zpow_natCast,
      hz, hz]
  · have h := natCast_smul_pairOp l⁻¹ m⁻¹ b⁻¹ s
    rw [inv_inv, inv_inv] at h
    refine h.trans (Finset.sum_congr rfl fun t _ => ?_)
    have ht : ((q : ℂ)⁻¹ - q) * (t + 1 : ℕ) ≠ 0 :=
      mul_ne_zero (fun e => hq (by linear_combination -e)) (Nat.cast_ne_zero.2 t.succ_ne_zero)
    have he : ((q : ℂ) - (q : ℂ)⁻¹) * ((-(t + 1 : ℕ) : ℤ) : ℂ) = ((q : ℂ)⁻¹ - q) * (t + 1 : ℕ) := by
      push_cast
      ring
    have hz' : ∀ u : Aˣ, u ^ (-(2 * -((t + 1 : ℕ) : ℤ))) = u ^ (2 * (t + 1)) := fun u => by
      rw [← zpow_natCast]
      push_cast
      ring_nf
    rw [smul_mul_assoc, smul_smul, he, mul_inv_cancel₀ ht, one_smul, hz', hz', zpow_neg,
      zpow_natCast, inv_pow]
  · rw [smul_pairOp, pairOp_mul, pairOp_mul, pairOp_sub, smul_pairOp]
    simp only [smul_zero, mul_zero, zero_mul, add_zero, zero_add, sub_self, smul_mul_assoc,
      mul_smul_comm, zpow_add, Units.val_mul]
    congr 1
    rw [← smul_sub, show ((b ^ r : Aˣ) : A) * (1 - ((m ^ (-(2 * r)) : Aˣ) : A)) *
      ((b ^ n : Aˣ) : A) - ((b ^ n : Aˣ) : A) * (((b ^ r : Aˣ) : A) *
        (1 - ((l ^ (-(2 * r)) : Aˣ) : A))) = (((l ^ (-(2 * r)) : Aˣ) : A) -
          ((m ^ (-(2 * r)) : Aˣ) : A)) * (((b ^ n : Aˣ) : A) * ((b ^ r : Aˣ) : A)) by ring, hpow,
      ← Algebra.smul_def, smul_smul]
    congr 1
    ring
  · rw [smul_pairOp, pairOp_mul, pairOp_mul, pairOp_sub, smul_pairOp]
    simp only [smul_zero, mul_zero, zero_mul, add_zero, zero_add, sub_self, smul_mul_assoc,
      mul_smul_comm, zpow_add, Units.val_mul]
    congr 1
    rw [smul_comm (((q : ℂ) - (q : ℂ)⁻¹) * r)⁻¹, ← smul_sub, ← smul_sub,
      show ((b ^ r : Aˣ) : A) * (1 - ((l ^ (-(2 * r)) : Aˣ) : A)) *
        ((l - ↑l⁻¹) * ((b ^ n : Aˣ) : A)) - (l - ↑l⁻¹) * ((b ^ n : Aˣ) : A) *
          (((b ^ r : Aˣ) : A) * (1 - ((m ^ (-(2 * r)) : Aˣ) : A))) =
            -((((l ^ (-(2 * r)) : Aˣ) : A) - ((m ^ (-(2 * r)) : Aˣ) : A)) *
              ((l - ↑l⁻¹) * (((b ^ n : Aˣ) : A) * ((b ^ r : Aˣ) : A)))) by ring, hpow,
      ← Algebra.smul_def, ← neg_smul, smul_comm, smul_smul, smul_smul, smul_smul]
    congr 1
    ring
  · simp [pairOp_mul, smul_pairOp]
  · simp [pairOp_mul, smul_pairOp]
  · rw [pairOp_mul, pairOp_mul, pairOp_sub]
    simp only [smul_zero, mul_zero, zero_mul, add_zero, zero_add, sub_self, smul_mul_assoc,
      mul_smul_comm, sub_zero, zero_sub]
    have hlm' : (↑m⁻¹ : A) - m = l - ↑l⁻¹ := by linear_combination -hlm
    have hac : ((b ^ a : Aˣ) : A) * ((b ^ c : Aˣ) : A) = ((b ^ (a + c) : Aˣ) : A) := by
      rw [zpow_add, Units.val_mul]
    rw [mul_assoc, mul_left_comm ((b ^ c : Aˣ) : A), mul_comm ((b ^ c : Aˣ) : A), hac]
    generalize a + c = N
    rcases lt_trichotomy N 0 with h | rfl | h
    · obtain ⟨s, rfl⟩ : ∃ s : ℕ, N = -((s + 1 : ℕ) : ℤ) := ⟨(-N).toNat - 1, by omega⟩
      rw [if_neg (not_le.2 h), if_pos h.le, neg_neg, Int.toNat_natCast]
      have hb : ((b ^ (-((s + 1 : ℕ) : ℤ)) : Aˣ) : A) = (↑b⁻¹ : A) ^ (s + 1) := by
        rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
      simp only [ratioMode, Nat.succ_ne_zero, if_false]
      rw [zero_sub, ← neg_one_smul ℂ (pairOp _ _ _ _), smul_pairOp, smul_pairOp, hlm', hb]
      simp only [smul_zero, neg_smul, one_smul, smul_neg]
      congr 1
      rw [← smul_neg, ← neg_mul, neg_sub]
    · simp only [le_refl, if_true, ratioMode, Int.toNat_zero, neg_zero, zpow_zero, Units.val_one,
        mul_one, pairOp_sub, smul_pairOp, hlm, sub_self, smul_zero, smul_neg]
    · obtain ⟨s, rfl⟩ : ∃ s : ℕ, N = ((s + 1 : ℕ) : ℤ) := ⟨N.toNat - 1, by omega⟩
      rw [if_neg (not_le.2 h), if_pos h.le, Int.toNat_natCast]
      simp only [ratioMode, Nat.succ_ne_zero, if_false]
      rw [sub_zero, smul_pairOp, smul_zero, hlm, zpow_natCast, Units.val_pow_eq_pow_val, neg_mul,
        smul_neg]

end QuantumAffine.RankOne
