/-
The mode operators of a local spectral curve and their commutators.
-/
import Canon.Lemmas.TopologicalRecursion.Local.ModeSeries

/-!
# Mode operators at a ramification point

With a series `S` the twisted derivatives are `P k = ħ ∂ k + ∂ k S`, which stand for `ħ ∂ k`
conjugated by `exp (S / ħ)`.  Write `T i = P i` for `i ≥ 0` and `T (-1 - d) = (-1) ^ d q d`.
The operator `quad s C` is the normally ordered sum of `C i • T i T (s - i)` over all integers
`i`, for `C` symmetric about `s / 2`, and `gen l` is half of `quad (l - 1) (fun i => (-1) ^ i)`,
the operator of the Chern character of degree `l` of the Hodge bundle.  For odd `l` it moves
every mode `T i` to `T (i + l)`.

## Main definitions

* `TopologicalRecursion.Local.twist`, `TopologicalRecursion.Local.gen`,
  `TopologicalRecursion.Local.quad`.

## Main results

* `TopologicalRecursion.Local.gen_quad`: the commutator of `gen l` and `quad s C`.
-/

noncomputable section

namespace TopologicalRecursion.Local

open MvPowerSeries Finsupp

variable (S : Series)

/-- The derivative in the time `t k` twisted by `exp (S / ħ)`, times `ħ`. -/
def twist (k : ℕ) (F : Series) : Series :=
  hbar * dT k F + dT k S * F

variable {S}

theorem twist_one (k : ℕ) : twist S k 1 = dT k S := by
  simp [twist, Derivation.map_one_eq_zero]

theorem twist_zero (k : ℕ) : twist S k 0 = 0 := by
  simp [twist]

theorem twist_add (k : ℕ) (F G : Series) : twist S k (F + G) = twist S k F + twist S k G := by
  simp only [twist, map_add]
  ring

theorem twist_smul (k : ℕ) (c : ℂ) (F : Series) : twist S k (c • F) = c • twist S k F := by
  simp only [twist, Derivation.map_smul, mul_smul_comm, smul_add]

theorem twist_sum {ι : Type*} (k : ℕ) (s : Finset ι) (F : ι → Series) :
    twist S k (∑ i ∈ s, F i) = ∑ i ∈ s, twist S k (F i) := by
  simp only [twist, map_sum, Finset.mul_sum, Finset.sum_add_distrib]

theorem twist_comm (j k : ℕ) (F : Series) :
    twist S j (twist S k F) = twist S k (twist S j F) := by
  simp only [twist, map_add, dT_hbar_mul]
  simp only [Derivation.leibniz, smul_eq_mul, dT]
  rw [pderiv_comm (timeVar j) (timeVar k) F, pderiv_comm (timeVar j) (timeVar k) S]
  ring

theorem twist_hbar_mul (k : ℕ) (F : Series) : twist S k (hbar * F) = hbar * twist S k F := by
  simp only [twist, dT_hbar_mul]
  ring

theorem twist_qSum (k : ℕ) (Y : ℕ → Series) :
    twist S k (qSum Y) = qSum (fun d => twist S k (Y d)) + hbar * Y k := by
  simp only [twist, pderiv_qSum, qSum_add, qSum_mul_left]
  ring

theorem twist_shiftedTime_mul (k d : ℕ) (F : Series) :
    twist S k (shiftedTime d * F) =
      shiftedTime d * twist S k F + if d = k then hbar * F else 0 := by
  simp only [twist, Derivation.leibniz, smul_eq_mul, dT_shiftedTime]
  split_ifs <;> ring

theorem twist_uSum (k : ℕ) (Y : ℕ → Series) :
    twist S k (uSum Y) = uSum fun M => twist S k (Y M) := by
  simp only [twist, pderiv_uSum, uSum_add, uSum_mul_left]

/-! ### The generators -/

variable (S)

/-- The operator of the Chern character of degree `l`:
`- ∑ d, q d P (d + l) + 1/2 ∑_{i < l} (-1) ^ i P i P (l - 1 - i)`. -/
def gen (l : ℕ) (F : Series) : Series :=
  -(qSum fun i => twist S (i + l) F) +
    (1 / 2 : ℂ) • ∑ i ∈ Finset.range l, ((-1 : ℂ) ^ i) • twist S i (twist S (l - 1 - i) F)

variable {S}

theorem gen_zero (l : ℕ) : gen S l 0 = 0 := by
  simp [gen, twist_zero, qSum_zero]

theorem gen_add (l : ℕ) (F G : Series) : gen S l (F + G) = gen S l F + gen S l G := by
  simp only [gen, twist_add, qSum_add, smul_add, Finset.sum_add_distrib]
  abel

theorem gen_smul (l : ℕ) (c : ℂ) (F : Series) : gen S l (c • F) = c • gen S l F := by
  simp only [gen, twist_smul, qSum_smul, smul_comm _ c, ← Finset.smul_sum, smul_add, smul_neg]

theorem gen_sum {ι : Type*} (l : ℕ) (s : Finset ι) (F : ι → Series) :
    gen S l (∑ i ∈ s, F i) = ∑ i ∈ s, gen S l (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gen_zero]
  | insert i s hi ih => simp only [Finset.sum_insert hi, gen_add, ih]

theorem gen_hbar_mul (l : ℕ) (F : Series) : gen S l (hbar * F) = hbar * gen S l F := by
  simp only [gen, twist_hbar_mul, qSum_mul_left, ← mul_smul_comm, ← Finset.mul_sum, mul_add,
    mul_neg]

theorem neg_one_pow_sub_one_sub {l i : ℕ} (hl : Odd l) (hi : i < l) :
    (-1 : ℂ) ^ (l - 1 - i) = (-1) ^ i := by
  obtain ⟨p, rfl⟩ := hl
  refine (neg_one_pow_eq_pow_mod_two ..).trans ((congrArg _ ?_).trans
    (neg_one_pow_eq_pow_mod_two ..).symm)
  omega

/-- The generator moves the twisted derivative. -/
theorem gen_twist (l k : ℕ) (F : Series) :
    gen S l (twist S k F) = twist S k (gen S l F) + hbar * twist S (k + l) F := by
  have h : twist S k (gen S l F) =
      -(qSum (fun i => twist S k (twist S (i + l) F)) + hbar * twist S (k + l) F) +
        (1 / 2 : ℂ) • ∑ i ∈ Finset.range l,
          ((-1 : ℂ) ^ i) • twist S i (twist S (l - 1 - i) (twist S k F)) := by
    have hneg : ∀ G : Series, twist S k (-G) = -twist S k G := fun G => by
      rw [← neg_one_smul ℂ G, twist_smul, neg_one_smul]
    rw [gen, twist_add, hneg, twist_qSum, twist_smul, twist_sum]
    rw [Finset.sum_congr rfl fun i _ => ?_]
    rw [twist_smul, twist_comm k i, twist_comm k (l - 1 - i) F]
  have e : (fun i => twist S (i + l) (twist S k F)) = fun i => twist S k (twist S (i + l) F) :=
    funext fun i => twist_comm _ _ _
  rw [h, gen, e]
  abel

/-- The generator moves the sum over the shifted times. -/
theorem gen_qSum {l : ℕ} (hl : Odd l) (Y : ℕ → Series) :
    gen S l (qSum Y) = qSum (fun d => gen S l (Y d)) +
      hbar * ((∑ d ∈ Finset.range l, ((-1 : ℂ) ^ d) • twist S (l - 1 - d) (Y d)) -
        qSum fun d => Y (d + l)) := by
  have e1 : qSum (fun i => twist S (i + l) (qSum Y)) =
      qSum (fun d => qSum fun i => twist S (i + l) (Y d)) + hbar * qSum fun d => Y (d + l) := by
    simp only [twist_qSum, qSum_add, qSum_mul_left]
    rw [qSum_comm]
  have e2 : ∀ i j, twist S i (twist S j (qSum Y)) =
      qSum (fun d => twist S i (twist S j (Y d))) +
        hbar * (twist S j (Y i) + twist S i (Y j)) := by
    intro i j
    rw [twist_qSum, twist_add, twist_qSum, twist_hbar_mul]
    ring
  have e3 : ∑ i ∈ Finset.range l,
        ((-1 : ℂ) ^ i) • (twist S (l - 1 - i) (Y i) + twist S i (Y (l - 1 - i))) =
      (2 : ℂ) • ∑ d ∈ Finset.range l, ((-1 : ℂ) ^ d) • twist S (l - 1 - d) (Y d) := by
    simp only [smul_add, Finset.sum_add_distrib, two_smul]
    congr 1
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    rw [neg_one_pow_sub_one_sub hl hi', Nat.sub_sub_self (by omega : i ≤ l - 1)]
  have e4 : qSum (fun d => gen S l (Y d)) = -(qSum fun d => qSum fun i => twist S (i + l) (Y d)) +
      (1 / 2 : ℂ) • ∑ i ∈ Finset.range l,
        ((-1 : ℂ) ^ i) • qSum fun d => twist S i (twist S (l - 1 - i) (Y d)) := by
    have hneg : ∀ Z : ℕ → Series, qSum (fun d => -Z d) = -qSum Z := fun Z => by
      rw [← neg_one_smul ℂ (qSum Z), ← qSum_smul]
      exact congrArg qSum (funext fun d => (neg_one_smul ℂ (Z d)).symm)
    simp only [gen, qSum_add, hneg, qSum_smul, qSum_finset_sum]
  have e5 : (1 / 2 : ℂ) • ∑ i ∈ Finset.range l,
      ((-1 : ℂ) ^ i) • (hbar * (twist S (l - 1 - i) (Y i) + twist S i (Y (l - 1 - i)))) =
      hbar * ∑ d ∈ Finset.range l, ((-1 : ℂ) ^ d) • twist S (l - 1 - d) (Y d) := by
    simp only [← mul_smul_comm, ← Finset.mul_sum]
    rw [e3, smul_smul]
    norm_num
  rw [gen, e1, e4]
  simp only [e2, smul_add, Finset.sum_add_distrib]
  rw [e5]
  ring

/-- A single shifted time as a sum over all of them. -/
theorem shiftedTime_mul_eq_qSum (d : ℕ) (F : Series) :
    shiftedTime d * F = qSum fun e => if e = d then F else 0 := by
  classical
  ext n
  obtain ⟨s, hs, h1⟩ := exists_timeSupport_subset n
  rw [coeff_qSum_eq_sum _ (hs.trans (Finset.subset_insert d s)) (Finset.mem_insert_of_mem h1)]
  simp [mul_ite, Finset.sum_ite_eq']

/-- The generator moves the time `t 0` shifted. -/
theorem gen_shiftedTime_zero_mul {l : ℕ} (hl : Odd l) (F : Series) :
    gen S l (shiftedTime 0 * F) = shiftedTime 0 * gen S l F + hbar * twist S (l - 1) F := by
  rw [shiftedTime_mul_eq_qSum, gen_qSum hl, shiftedTime_mul_eq_qSum]
  have h0 : l ≠ 0 := fun h => by simp [h] at hl
  have e1 : (fun d => gen S l (if d = 0 then F else 0)) =
      fun d => if d = 0 then gen S l F else 0 := by
    funext d
    split_ifs <;> simp [gen_zero]
  have e2 : qSum (fun d => if d + l = 0 then F else 0) = 0 := by
    simp [h0, qSum_zero]
  rw [e1, e2, sub_zero, Finset.sum_eq_single 0]
  · simp
  · intro d _ hd
    simp [hd, twist_zero]
  · intro h
    exact absurd (Finset.mem_range.2 (Nat.pos_of_ne_zero h0)) h

/-! ### Quadratic operators -/

variable (S)

/-- The normally ordered sum of `C i • T i T (s - i)` over all integers `i`. -/
def quad (s : ℤ) (C : ℤ → ℂ) (F : Series) : Series :=
  (∑ i ∈ Finset.range (s + 1).toNat, C i • twist S i (twist S ((s + 1).toNat - 1 - i) F)) +
    qSum (fun d => if 0 ≤ s + 1 + d then
      (2 * (-1) ^ d * C (-1 - d)) • twist S (s + 1 + d).toNat F else 0) +
    if s = -2 then C (-1) • (shiftedTime 0 * (shiftedTime 0 * F)) else 0

variable {S}

theorem quad_add_coeff (s : ℤ) (C C' : ℤ → ℂ) (F : Series) :
    quad S s (fun i => C i + C' i) F = quad S s C F + quad S s C' F := by
  have h : (fun d : ℕ => if 0 ≤ s + 1 + d then
      (2 * (-1 : ℂ) ^ d * (C (-1 - d) + C' (-1 - d))) • twist S (s + 1 + d).toNat F else 0) =
      fun d : ℕ => (if 0 ≤ s + 1 + d then
        (2 * (-1 : ℂ) ^ d * C (-1 - d)) • twist S (s + 1 + d).toNat F else 0) +
      if 0 ≤ s + 1 + d then
        (2 * (-1 : ℂ) ^ d * C' (-1 - d)) • twist S (s + 1 + d).toNat F else 0 := by
    funext d
    split_ifs <;> simp [mul_add, add_smul]
  simp only [quad, h, qSum_add, add_smul, Finset.sum_add_distrib]
  split_ifs <;> abel

theorem quad_const_mul_coeff (s : ℤ) (c : ℂ) (C : ℤ → ℂ) (F : Series) :
    quad S s (fun i => c * C i) F = c • quad S s C F := by
  have h : (fun d : ℕ => if 0 ≤ s + 1 + d then
      (2 * (-1 : ℂ) ^ d * (c * C (-1 - d))) • twist S (s + 1 + d).toNat F else 0) =
      fun d : ℕ => c • if 0 ≤ s + 1 + d then
        (2 * (-1 : ℂ) ^ d * C (-1 - d)) • twist S (s + 1 + d).toNat F else 0 := by
    funext d
    split_ifs <;> simp [smul_smul]
    ring_nf
  simp only [quad]
  rw [h, qSum_smul]
  simp only [mul_smul, ← Finset.smul_sum, smul_add]
  split_ifs <;> simp

theorem quad_sum_coeff {ι : Type*} (t : Finset ι) (s : ℤ) (C : ι → ℤ → ℂ) (F : Series) :
    quad S s (fun i => ∑ j ∈ t, C j i) F = ∑ j ∈ t, quad S s (C j) F := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using quad_const_mul_coeff s 0 (fun _ => 0) F
  | insert j t hj ih => simp only [Finset.sum_insert hj, quad_add_coeff, ih]

/-- **The commutator**: the generator moves each of the two modes. -/
theorem gen_quad {l : ℕ} (hl : Odd l) {s : ℤ} (hs : -2 ≤ s) (C : ℤ → ℂ)
    (hC : ∀ i, C (s - i) = C i) (F : Series) :
    gen S l (quad S s C F) = quad S s C (gen S l F) +
      hbar * (quad S (s + l) (fun i => C (i - l) + C i) F +
        if s = -2 ∧ l = 1 then C (-1) • (hbar * F) else 0) := by
  set c : ℕ → ℂ := fun d => if 0 ≤ s + 1 + d then 2 * (-1) ^ d * C (-1 - d) else 0 with hc
  have hl0 : 1 ≤ l := hl.pos
  have hneg : ∀ d, (-1 : ℂ) ^ (d + l) = -(-1) ^ d := fun d => by
    rw [pow_add, hl.neg_one_pow, mul_neg, mul_one]
  have hq : ∀ G : Series, qSum (fun d => if 0 ≤ s + 1 + d then
      (2 * (-1 : ℂ) ^ d * C (-1 - d)) • twist S (s + 1 + d).toNat G else 0) =
      qSum fun d => c d • twist S (s + 1 + d).toNat G := fun G => by
    congr 1
    funext d
    simp only [hc]
    split_ifs <;> simp
  -- the part quadratic in the derivatives
  have hpp : gen S l (∑ i ∈ Finset.range (s + 1).toNat,
      C i • twist S i (twist S ((s + 1).toNat - 1 - i) F)) =
      (∑ i ∈ Finset.range (s + 1).toNat,
        C i • twist S i (twist S ((s + 1).toNat - 1 - i) (gen S l F))) +
      hbar * ∑ i ∈ Finset.range (s + 1).toNat,
        C i • (twist S (i + l) (twist S ((s + 1).toNat - 1 - i) F) +
          twist S i (twist S ((s + 1).toNat - 1 - i + l) F)) := by
    rw [gen_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [gen_smul, gen_twist, gen_twist, twist_add, twist_hbar_mul, mul_smul_comm, ← smul_add]
    congr 1
    ring
  -- the part linear in the derivatives
  have hqp : gen S l (qSum fun d => c d • twist S (s + 1 + d).toNat F) =
      qSum (fun d => c d • twist S (s + 1 + d).toNat (gen S l F)) +
      hbar * ((∑ d ∈ Finset.range l,
          (((-1 : ℂ) ^ d) * c d) • twist S (l - 1 - d) (twist S (s + 1 + d).toNat F)) +
        qSum fun d => (c d - c (d + l)) • twist S (s + l + 1 + d).toNat F) := by
    rw [gen_qSum hl]
    have e1 : (fun d => gen S l (c d • twist S (s + 1 + d).toNat F)) = fun d =>
        c d • twist S (s + 1 + d).toNat (gen S l F) +
          hbar * c d • twist S (s + l + 1 + d).toNat F := by
      funext d
      rw [gen_smul, gen_twist, smul_add, mul_smul_comm]
      congr 1
      simp only [hc]
      split_ifs with h
      · rw [show (s + 1 + d).toNat + l = (s + l + 1 + d).toNat by omega]
      · simp
    have e2 : (fun d : ℕ => c (d + l) • twist S (s + 1 + ((d + l : ℕ) : ℤ)).toNat F) = fun d =>
        c (d + l) • twist S (s + l + 1 + d).toNat F := by
      funext d
      rw [show (s + 1 + ((d + l : ℕ) : ℤ)) = s + l + 1 + d by push_cast; ring]
    have e3 : (fun d : ℕ => (c d - c (d + l)) • twist S (s + l + 1 + d).toNat F) = fun d =>
        c d • twist S (s + l + 1 + d).toNat F - c (d + l) • twist S (s + l + 1 + d).toNat F :=
      funext fun d => sub_smul _ _ _
    rw [e1, e2, e3, qSum_add, qSum_mul_left, qSum_sub]
    simp only [twist_smul, smul_smul]
    ring
  have hcd : ∀ d : ℕ, 0 ≤ s + 1 + d →
      c d - c (d + l) = 2 * (-1) ^ d * (C (-1 - d - l) + C (-1 - d)) := by
    intro d hd
    simp only [hc]
    rw [if_pos hd, if_pos (by push_cast; omega), hneg]
    rw [show (-1 - ((d + l : ℕ) : ℤ)) = -1 - (d : ℤ) - l by push_cast; ring]
    ring
  have hsq : ∀ d : ℕ, ((-1 : ℂ) ^ d) * (2 * (-1) ^ d * C (-1 - d)) = 2 * C (-1 - d) := fun d => by
    rw [show ((-1 : ℂ) ^ d) * (2 * (-1) ^ d * C (-1 - d)) =
      2 * (((-1) ^ d) * (-1) ^ d) * C (-1 - d) by ring, ← pow_add,
      Even.neg_one_pow ⟨d, rfl⟩, mul_one]
  simp only [quad, hq]
  rw [gen_add, gen_add, hpp, hqp]
  rcases (show s = -2 ∨ -1 ≤ s by omega) with rfl | hs1
  · -- the square of the time `t 0`
    obtain ⟨p, rfl⟩ : ∃ p, l = p + 1 := ⟨l - 1, by omega⟩
    have n1 : ((-2 : ℤ) + 1).toNat = 0 := by omega
    have n2 : ((-2 : ℤ) + ((p + 1 : ℕ) : ℤ) + 1).toNat = p := by omega
    have n3 : (-2 : ℤ) + ((p + 1 : ℕ) : ℤ) ≠ -2 := by omega
    simp only [if_pos, if_neg n3, n1, n2, Finset.range_zero, Finset.sum_empty, mul_zero, zero_add,
      true_and]
    rw [gen_smul, gen_shiftedTime_zero_mul hl, gen_shiftedTime_zero_mul hl, twist_shiftedTime_mul,
      Nat.add_sub_cancel, Finset.sum_range_succ']
    have hc0 : c 0 = 0 := by simp [hc]
    simp only [hc0, mul_zero, zero_smul, add_zero]
    have hsum : ∑ d ∈ Finset.range p, (((-1 : ℂ) ^ (d + 1)) * c (d + 1)) •
          twist S (p - (d + 1)) (twist S ((-2 : ℤ) + 1 + ((d + 1 : ℕ) : ℤ)).toNat F) =
        ∑ i ∈ Finset.range p,
          (C ((i : ℤ) - ((p + 1 : ℕ) : ℤ)) + C i) • twist S i (twist S (p - 1 - i) F) := by
      have hd : ∀ d : ℕ, ((-1 : ℂ) ^ (d + 1)) * c (d + 1) = C (-2 - d) + C (-2 - d) := by
        intro d
        simp only [hc]
        rw [if_pos (by push_cast; omega), hsq, show (-1 - ((d + 1 : ℕ) : ℤ)) = -2 - d by
          push_cast; ring]
        ring
      simp only [hd, add_smul, Finset.sum_add_distrib]
      congr 1
      · rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' := Finset.mem_range.1 hi
        rw [show p - (p - 1 - i + 1) = i by omega,
          show ((-2 : ℤ) + 1 + ((p - 1 - i + 1 : ℕ) : ℤ)).toNat = p - 1 - i by omega,
          show (-2 : ℤ) - ((p - 1 - i : ℕ) : ℤ) = (i : ℤ) - ((p + 1 : ℕ) : ℤ) by omega]
      · refine Finset.sum_congr rfl fun i hi => ?_
        rw [show ((-2 : ℤ) + 1 + ((i + 1 : ℕ) : ℤ)).toNat = i by omega, twist_comm,
          show p - (i + 1) = p - 1 - i by omega, ← hC i]
    rw [hsum]
    set A := shiftedTime 0 * twist S p F with hA
    have hq2 : qSum (fun d : ℕ => if 0 ≤ (-2 : ℤ) + ((p + 1 : ℕ) : ℤ) + 1 + d then
        (2 * (-1 : ℂ) ^ d * (C (-1 - (d : ℤ) - ((p + 1 : ℕ) : ℤ)) + C (-1 - d))) •
          twist S ((-2 : ℤ) + ((p + 1 : ℕ) : ℤ) + 1 + d).toNat F else 0) =
        qSum (fun d : ℕ => (c d - c (d + (p + 1))) •
          twist S ((-2 : ℤ) + ((p + 1 : ℕ) : ℤ) + 1 + d).toNat F) + (2 * C (-1)) • A := by
      rw [hA, shiftedTime_mul_eq_qSum, ← qSum_smul, ← qSum_add]
      congr 1
      funext d
      rw [if_pos (by push_cast; omega)]
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · rw [if_pos rfl, show ((-2 : ℤ) + ((p + 1 : ℕ) : ℤ) + 1 + ((0 : ℕ) : ℤ)).toNat = p by omega,
          ← add_smul]
        congr 1
        simp only [hc, zero_add]
        rw [if_neg (by norm_num), if_pos (by push_cast; omega), hl.neg_one_pow]
        rw [show (-1 - (((0 : ℕ) : ℤ)) - ((p + 1 : ℕ) : ℤ)) = -1 - ((p + 1 : ℕ) : ℤ) by simp]
        simp only [Nat.cast_zero, sub_zero, pow_zero]
        ring
      · rw [if_neg hd.ne', smul_zero, add_zero, hcd d (by omega)]
    rw [hq2]
    have hone : (if 0 = p then hbar * F else 0) = (if p + 1 = 1 then (1 : ℂ) else 0) •
        (hbar * F) := by
      split_ifs <;> first | (exfalso; omega) | simp
    have hone' : (if p + 1 = 1 then C (-1) • (hbar * F) else 0) =
        C (-1) • (if p + 1 = 1 then (1 : ℂ) else 0) • (hbar * F) := by
      split_ifs <;> simp
    rw [hone, hone']
    simp only [smul_eq_C_mul, map_mul, map_ofNat]
    ring
  · have hsne : s ≠ -2 := by omega
    have hsne' : s + l ≠ -2 := by omega
    obtain ⟨n, hn⟩ : ∃ n : ℕ, s + 1 = n := ⟨(s + 1).toNat, by omega⟩
    simp only [if_neg hsne', hsne, false_and, if_false, add_zero, gen_zero, hn,
      Int.toNat_natCast]
    rw [show (s + l + 1).toNat = n + l by omega]
    have hsum : (∑ i ∈ Finset.range n,
        C i • (twist S (i + l) (twist S (n - 1 - i) F) + twist S i (twist S (n - 1 - i + l) F))) +
        ∑ d ∈ Finset.range l,
          (((-1 : ℂ) ^ d) * c d) • twist S (l - 1 - d) (twist S ((n : ℤ) + d).toNat F) =
        ∑ i ∈ Finset.range (n + l),
          (C ((i : ℤ) - l) + C i) • twist S i (twist S (n + l - 1 - i) F) := by
      have hd : ∀ d : ℕ, ((-1 : ℂ) ^ d) * c d = C (-1 - d) + C (-1 - d) := fun d => by
        simp only [hc]
        rw [if_pos (by omega), hsq]
        ring
      simp only [hd, add_smul, smul_add, Finset.sum_add_distrib]
      rw [Finset.sum_range_add (fun i => C (i : ℤ) • twist S i (twist S (n + l - 1 - i) F))]
      conv_rhs => rw [add_comm n l, Finset.sum_range_add
        (fun i => C ((i : ℤ) - l) • twist S i (twist S (l + n - 1 - i) F))]
      have a1 : ∀ i ∈ Finset.range n, C (i : ℤ) • twist S (i + l) (twist S (n - 1 - i) F) =
          C (((l + i : ℕ) : ℤ) - l) • twist S (l + i) (twist S (l + n - 1 - (l + i)) F) := by
        intro i hi
        rw [show ((l + i : ℕ) : ℤ) - l = i by omega, add_comm i l,
          show l + n - 1 - (l + i) = n - 1 - i by omega]
      have a2 : ∀ i ∈ Finset.range n, C (i : ℤ) • twist S i (twist S (n - 1 - i + l) F) =
          C (i : ℤ) • twist S i (twist S (n + l - 1 - i) F) := by
        intro i hi
        have := Finset.mem_range.1 hi
        rw [show n - 1 - i + l = n + l - 1 - i by omega]
      have a3 : ∑ d ∈ Finset.range l,
          C (-1 - d) • twist S (l - 1 - d) (twist S ((n : ℤ) + d).toNat F) =
          ∑ i ∈ Finset.range l, C ((i : ℤ) - l) • twist S i (twist S (l + n - 1 - i) F) := by
        rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun i hi => ?_
        have := Finset.mem_range.1 hi
        rw [show l - 1 - (l - 1 - i) = i by omega,
          show ((n : ℤ) + ((l - 1 - i : ℕ) : ℤ)).toNat = l + n - 1 - i by omega,
          show -1 - ((l - 1 - i : ℕ) : ℤ) = (i : ℤ) - l by omega]
      have a4 : ∑ d ∈ Finset.range l,
          C (-1 - d) • twist S (l - 1 - d) (twist S ((n : ℤ) + d).toNat F) =
          ∑ d ∈ Finset.range l,
            C ((n + d : ℕ) : ℤ) • twist S (n + d) (twist S (n + l - 1 - (n + d)) F) := by
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [twist_comm, show ((n : ℤ) + d).toNat = n + d by omega,
          show n + l - 1 - (n + d) = l - 1 - d by omega,
          ← hC ((n + d : ℕ) : ℤ), show s - ((n + d : ℕ) : ℤ) = -1 - (d : ℤ) by omega]
      rw [Finset.sum_congr rfl a1, Finset.sum_congr rfl a2]
      conv_lhs => arg 2; arg 1; rw [a3]
      conv_lhs => arg 2; arg 2; rw [a4]
      simp only [add_comm n l]
      ac_rfl
    have hq2 : qSum (fun d : ℕ => (c d - c (d + l)) • twist S (s + l + 1 + d).toNat F) =
        qSum (fun d : ℕ => if 0 ≤ s + l + 1 + d then
          (2 * (-1 : ℂ) ^ d * (C (-1 - d - l) + C (-1 - d))) • twist S (s + l + 1 + d).toNat F
          else 0) := by
      congr 1
      funext d
      rw [if_pos (by omega), hcd d (by omega)]
    rw [← hsum, ← hq2]
    ring

end TopologicalRecursion.Local
