import Canon.Algebra.BigOperators.QPochhammer
import Canon.Lemmas.QuiverSeries.RationalForm.Pochhammer
import Canon.Lemmas.QuiverSeries.RationalForm.QuiverForm
import Canon.Lemmas.QuiverSeries.RibbonSkein.BlockCrossing
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-!
# The crossing of two symmetrised cables

In an algebra with units `T i` that satisfy the braid relations and `T i - (T i)⁻¹ = q - q⁻¹`,
the crossing of two cables between elements that absorb the generators of the cables with the
eigenvalue `q` is a combination of the negative crossings of parts of the cables. The coefficient
is a monomial times a q-binomial coefficient times a q-Pochhammer symbol.
-/

open Finset

namespace QuiverSeries.RibbonSkein

variable {K : Type*} [Field K] {A : Type*} [Ring A] [Algebra K A] {T : ℕ → Aˣ} {q : K}

/-- The element absorbs, from the right, the generators inside the block from `s` to `t`. -/
def AbsorbsRight (T : ℕ → Aˣ) (q : K) (E : A) (s t : ℕ) : Prop :=
  ∀ i, s ≤ i → i + 1 < t → E * T i = q • E

/-- The element absorbs, from the left, the generators inside the block from `s` to `t`. -/
def AbsorbsLeft (T : ℕ → Aˣ) (q : K) (E : A) (s t : ℕ) : Prop :=
  ∀ i, s ≤ i → i + 1 < t → (T i : A) * E = q • E

/-- Absorption in a block gives absorption in a smaller one. -/
theorem AbsorbsLeft.mono {E : A} {s t s' t' : ℕ} (h : AbsorbsLeft T q E s t) (hs : s ≤ s')
    (ht : t' ≤ t) : AbsorbsLeft T q E s' t' :=
  fun i hi hi' => h i (hs.trans hi) (lt_of_lt_of_le hi' ht)

/-- An absorbed generator has an absorbed inverse. -/
theorem AbsorbsRight.inv (hq : q ≠ 0) {E : A} {s t : ℕ} (h : AbsorbsRight T q E s t) :
    AbsorbsRight (fun i => (T i)⁻¹) q⁻¹ E s t := fun i hi hi' => by
  have := congrArg (fun y => q⁻¹ • (y * (((T i)⁻¹ : Aˣ) : A))) (h i hi hi')
  simpa [mul_assoc, smul_smul, hq] using this.symm

/-- An absorbed generator has an absorbed inverse. -/
theorem AbsorbsLeft.inv (hq : q ≠ 0) {E : A} {s t : ℕ} (h : AbsorbsLeft T q E s t) :
    AbsorbsLeft (fun i => (T i)⁻¹) q⁻¹ E s t := fun i hi hi' => by
  have := congrArg (fun y => q⁻¹ • ((((T i)⁻¹ : Aˣ) : A) * y)) (h i hi hi')
  simpa [← mul_assoc, smul_smul, hq] using this.symm

/-- An element absorbs ascending words in its block from the right. -/
theorem AbsorbsRight.mul_asc {E : A} {s t : ℕ} (h : AbsorbsRight T q E s t) {r k : ℕ}
    (hr : s ≤ r) (hk : r + k < t ∨ k = 0) : E * asc T r k = q ^ k • E := by
  induction k with
  | zero => simp [asc]
  | succ k ih =>
    rw [asc, Units.val_mul, ← mul_assoc, ih (by omega), smul_mul_assoc, h _ (by omega) (by omega),
      smul_smul, pow_succ]

/-- An element absorbs ascending words in its block from the left. -/
theorem AbsorbsLeft.asc_mul {E : A} {s t : ℕ} (h : AbsorbsLeft T q E s t) {r k : ℕ}
    (hr : s ≤ r) (hk : r + k < t ∨ k = 0) : (asc T r k : A) * E = q ^ k • E := by
  induction k with
  | zero => simp [asc]
  | succ k ih =>
    rw [asc, Units.val_mul, mul_assoc, h _ (by omega) (by omega), mul_smul_comm, ih (by omega),
      smul_smul, pow_succ, mul_comm]

/-- An element absorbs crossings of blocks inside its block from the right. -/
theorem AbsorbsRight.mul_blockCross {E : A} {s t : ℕ} (h : AbsorbsRight T q E s t) {r a b : ℕ}
    (hr : s ≤ r) (hk : r + a + b ≤ t) : E * blockCross T r a b = q ^ (a * b) • E := by
  induction b with
  | zero => simp [blockCross]
  | succ b ih =>
    rw [blockCross, Units.val_mul, ← mul_assoc, h.mul_asc (by omega) (by omega), smul_mul_assoc,
      ih (by omega), smul_smul, ← pow_add, Nat.mul_succ, add_comm]

/-- An element absorbs crossings of blocks inside its block from the left. -/
theorem AbsorbsLeft.blockCross_mul {E : A} {s t : ℕ} (h : AbsorbsLeft T q E s t) {r a b : ℕ}
    (hr : s ≤ r) (hk : r + a + b ≤ t) : (blockCross T r a b : A) * E = q ^ (a * b) • E := by
  induction b with
  | zero => simp [blockCross]
  | succ b ih =>
    rw [blockCross, Units.val_mul, mul_assoc, ih (by omega), mul_smul_comm,
      h.asc_mul (by omega) (by omega), smul_smul, ← pow_add, Nat.mul_succ]

/-- The difference of an ascending word and the one of inverse generators: at each place the
generator is dropped. -/
theorem asc_sub_asc_inv {N t k : ℕ} (hk : t + k < N ∨ k = 0)
    (hz : ∀ i, i + 1 < N → (T i : A) - ((T i)⁻¹ : Aˣ) = (q - q⁻¹) • (1 : A)) :
    (asc T t k : A) - asc (fun i => (T i)⁻¹) t k = (q - q⁻¹) • ∑ p ∈ range k,
      (asc T t p : A) * asc (fun i => (T i)⁻¹) (t + p + 1) (k - p - 1) := by
  induction k with
  | zero => simp [asc]
  | succ k ih =>
    have ih' := ih (by omega)
    have hsum : ∑ p ∈ range k, (asc T t p : A) *
          asc (fun i => (T i)⁻¹) (t + p + 1) (k + 1 - p - 1) =
        (∑ p ∈ range k, (asc T t p : A) * asc (fun i => (T i)⁻¹) (t + p + 1) (k - p - 1)) *
          ((T (t + k))⁻¹ : Aˣ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      have := Finset.mem_range.1 hp
      rw [show k + 1 - p - 1 = k - p - 1 + 1 by omega, asc, Units.val_mul, mul_assoc,
        show t + p + 1 + (k - p - 1) = t + k by omega]
    have hlast : asc (fun i => (T i)⁻¹) (t + k + 1) (k + 1 - k - 1) = 1 := by
      rw [show k + 1 - k - 1 = 0 by omega, asc]
    rw [Finset.sum_range_succ, hsum, hlast, Units.val_one, mul_one, smul_add, ← smul_mul_assoc,
      ← ih', asc, asc, Units.val_mul, Units.val_mul,
      show (q - q⁻¹) • (asc T t k : A) = (asc T t k : A) * ((q - q⁻¹) • (1 : A)) by simp,
      ← hz (t + k) (by omega), mul_sub, sub_mul]
    abel

/-- The geometric sum that turns a dropped generator into `q ^ k - q ^ (-k)`. -/
theorem mul_sum_zpow_eq_sub (q : K) (k : ℕ) :
    (q - q⁻¹) * ∑ p ∈ range k, q ^ p * q⁻¹ ^ (k - p - 1) = q ^ k - q⁻¹ ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsum : ∑ p ∈ range k, q ^ p * q⁻¹ ^ (k + 1 - p - 1) =
        (∑ p ∈ range k, q ^ p * q⁻¹ ^ (k - p - 1)) * q⁻¹ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      have := Finset.mem_range.1 hp
      rw [show k + 1 - p - 1 = k - p - 1 + 1 by omega, pow_succ, mul_assoc]
    rw [Finset.sum_range_succ, hsum, show k + 1 - k - 1 = 0 by omega, pow_zero, mul_one, mul_add,
      ← mul_assoc, ih]
    ring

/-- The coefficient of the crossing of `a` strands over `b` strands at `u` strands that stay. -/
noncomputable def crossCoeff (q : K) (a b u : ℕ) : K :=
  if u ≤ b then (-1) ^ u * q ^ (2 * (u : ℤ) * u - u - a * u - b * u) *
    (∏ l ∈ range u, (1 - q ^ (2 * ((a : ℤ) - l)))) *
    (qPochhammerSelf (q ^ 2) b /
      (qPochhammerSelf (q ^ 2) u * qPochhammerSelf (q ^ 2) (b - u))) else 0

/-- With no strand staying the coefficient is one. -/
theorem crossCoeff_zero (hp : ∀ n, 0 < n → (q ^ 2) ^ n ≠ 1) (a b : ℕ) :
    crossCoeff q a b 0 = 1 := by
  simp [crossCoeff, qPochhammerSelf_ne_zero hp b]

/-- At most `a` strands can stay. -/
theorem crossCoeff_eq_zero {a u : ℕ} (b : ℕ) (h : a < u) : crossCoeff q a b u = 0 := by
  unfold crossCoeff
  split_ifs with hu
  · rw [Finset.prod_eq_zero (Finset.mem_range.2 h) (by simp)]
    simp
  · rfl

/-- The recursion of the coefficients in the number of strands below. -/
theorem crossCoeff_succ (hp : ∀ n, 0 < n → (q ^ 2) ^ n ≠ 1) (hq : q ≠ 0) (a b u : ℕ) :
    crossCoeff q a (b + 1) (u + 1) = q ^ ((u : ℤ) + 1) * crossCoeff q a b (u + 1) +
      q ^ (2 * (u : ℤ) - b) * (q ^ ((a : ℤ) - u) - q ^ ((u : ℤ) - a)) * crossCoeff q a b u := by
  rcases lt_trichotomy b u with hb | rfl | hb
  · simp [crossCoeff, show ¬u + 1 ≤ b + 1 by omega, show ¬u + 1 ≤ b by omega,
      show ¬u ≤ b by omega]
  · have hne := qPochhammerSelf_ne_zero hp b
    have hne' := qPochhammerSelf_ne_zero hp (b + 1)
    simp only [crossCoeff, le_refl, if_true, if_neg (Nat.not_succ_le_self b), mul_zero, zero_add,
      Nat.sub_self, qPochhammerSelf_zero', mul_one, div_self hne, div_self hne',
      Finset.prod_range_succ, pow_succ (-1 : K)]
    have h1 : q ^ (2 * ((b + 1 : ℕ) : ℤ) * (b + 1 : ℕ) - (b + 1 : ℕ) - a * (b + 1 : ℕ) -
        (b + 1 : ℕ) * (b + 1 : ℕ)) =
        q ^ (2 * (b : ℤ) * b - b - a * b - b * b) * q ^ ((b : ℤ)) * q ^ ((b : ℤ) - a) := by
      rw [← zpow_add₀ hq, ← zpow_add₀ hq]; congr 1; push_cast; ring
    have h2 : q ^ ((a : ℤ) - b) = q ^ ((b : ℤ) - a) * q ^ (2 * ((a : ℤ) - b)) := by
      rw [← zpow_add₀ hq]; congr 1; ring
    have h3 : q ^ (2 * (b : ℤ) - b) = q ^ (b : ℤ) := by congr 1; ring
    rw [h1, h2, h3]
    generalize q ^ (2 * (b : ℤ) * b - b - a * b - b * b) = V
    generalize q ^ (b : ℤ) = U
    generalize q ^ ((b : ℤ) - a) = Y
    generalize q ^ (2 * ((a : ℤ) - b)) = Z
    ring
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hb
    simp only [crossCoeff, show u + 1 ≤ u + d + 1 + 1 by omega, show u + 1 ≤ u + d + 1 by omega,
      show u ≤ u + d + 1 by omega, if_true, show u + d + 1 + 1 - (u + 1) = d + 1 by omega,
      show u + d + 1 - (u + 1) = d by omega, show u + d + 1 - u = d + 1 by omega,
      Finset.prod_range_succ, pow_succ (-1 : K)]
    rw [qPochhammerSelf_succ' (q ^ 2) (u + d + 1), qPochhammerSelf_succ' (q ^ 2) u,
      qPochhammerSelf_succ' (q ^ 2) d]
    generalize hM : q ^ (2 * ((u + 1 : ℕ) : ℤ) * (u + 1 : ℕ) - (u + 1 : ℕ) - a * (u + 1 : ℕ) -
        ((u + d + 1 + 1 : ℕ) : ℤ) * (u + 1 : ℕ)) = M
    have h1 : q ^ ((u : ℤ) + 1) * q ^ (2 * ((u + 1 : ℕ) : ℤ) * (u + 1 : ℕ) - (u + 1 : ℕ) -
        a * (u + 1 : ℕ) - ((u + d + 1 : ℕ) : ℤ) * (u + 1 : ℕ)) = M * (q ^ 2) ^ (u + 1) := by
      rw [← hM, ← pow_mul, ← zpow_natCast q (2 * (u + 1)), ← zpow_add₀ hq, ← zpow_add₀ hq]
      congr 1; push_cast; ring
    have h2 : q ^ (2 * (u : ℤ) - (u + d + 1 : ℕ)) * q ^ ((u : ℤ) - a) *
        q ^ (2 * (u : ℤ) * u - u - a * u - ((u + d + 1 : ℕ) : ℤ) * u) = M := by
      rw [← hM, ← zpow_add₀ hq, ← zpow_add₀ hq]
      congr 1; push_cast; ring
    have h3 : q ^ ((a : ℤ) - u) = q ^ ((u : ℤ) - a) * q ^ (2 * ((a : ℤ) - u)) := by
      rw [← zpow_add₀ hq]; congr 1; ring
    have n1 := qPochhammerSelf_ne_zero hp u
    have n2 := qPochhammerSelf_ne_zero hp d
    have n3 : (1 : K) - (q ^ 2) ^ (u + 1) ≠ 0 := sub_ne_zero.2 (hp _ (by omega)).symm
    have n4 : (1 : K) - (q ^ 2) ^ (d + 1) ≠ 0 := sub_ne_zero.2 (hp _ (by omega)).symm
    generalize hP : ∏ l ∈ range u, (1 - q ^ (2 * ((a : ℤ) - l))) = P
    generalize hW : q ^ (2 * ((u + 1 : ℕ) : ℤ) * (u + 1 : ℕ) - (u + 1 : ℕ) - a * (u + 1 : ℕ) -
      ((u + d + 1 : ℕ) : ℤ) * (u + 1 : ℕ)) = W at h1
    generalize hV : q ^ (2 * (u : ℤ) * u - u - a * u - ((u + d + 1 : ℕ) : ℤ) * u) = V at h2
    rw [h3]
    generalize q ^ ((u : ℤ) - a) = Y at h2 ⊢
    generalize q ^ (2 * ((a : ℤ) - u)) = Z
    generalize q ^ ((u : ℤ) + 1) = X at h1 ⊢
    generalize q ^ (2 * (u : ℤ) - (u + d + 1 : ℕ)) = U at h2 ⊢
    field_simp
    have h4 : (q ^ 2) ^ (u + d + 1 + 1) = (q ^ 2) ^ (u + 1) * (q ^ 2) ^ (d + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [h4]
    linear_combination P * qPochhammerSelf (q ^ 2) (u + d + 1) *
      ((1 - Z) * (1 - (q ^ 2) ^ (d + 1)) * h1 + (1 - Z) * (1 - (q ^ 2) ^ (u + 1)) * h2)

variable (hp : ∀ n, 0 < n → (q ^ 2) ^ n ≠ 1) (hq : q ≠ 0) {N : ℕ} (hT : IsBraidSeq T N)
  (hz : ∀ i, i + 1 < N → (T i : A) - ((T i)⁻¹ : Aˣ) = (q - q⁻¹) • (1 : A))
include hp hq hT hz

omit hp in
/-- One more strand below: what a crossing past it does to one term of the expansion. -/
theorem mul_asc_mul_blockCross_inv {s a b u : ℕ} (hN : s + a + b < N) (hua : u ≤ a) (hub : u ≤ b)
    {E' E : A} (h₁ : AbsorbsRight T q E' s (s + b + 1))
    (h₂ : AbsorbsRight T q E' (s + b + 1) (s + a + b + 1))
    (h₃ : AbsorbsLeft T q E s (s + a)) (h₄ : AbsorbsLeft T q E (s + a) (s + a + b + 1)) :
    E' * asc T (s + b) a * blockCross (fun i => (T i)⁻¹) (s + u) (a - u) (b - u) * E =
      q ^ (u : ℤ) • (E' * blockCross (fun i => (T i)⁻¹) (s + u) (a - u) (b + 1 - u) * E) +
      (q ^ (2 * (u : ℤ) - b) * (q ^ ((a : ℤ) - u) - q ^ ((u : ℤ) - a))) •
        (E' * blockCross (fun i => (T i)⁻¹) (s + (u + 1)) (a - (u + 1)) (b + 1 - (u + 1)) * E) := by
  have hT' := hT.inv
  set X := blockCross (fun i => (T i)⁻¹) (s + u) (a - u) (b - u) with hX
  set k := a - u with hk
  have htail : (asc T (s + b + k) u : A) * ((X : A) * E) = q ^ u • ((X : A) * E) := by
    have hc : Commute (asc T (s + b + k) u) X :=
      commute_blockCross fun i hi hi' => (commute_asc fun j hj hj' =>
        (hT.commute (.inl (by omega)) (by omega) (by omega)).inv_left).symm
    rw [← mul_assoc, ← Units.val_mul, hc.eq, Units.val_mul, mul_assoc,
      h₄.asc_mul (by omega) (by omega), mul_smul_comm]
  have hsplit : asc T (s + b) a = asc T (s + b) k * asc T (s + b + k) u := by
    rw [← asc_add]; congr 1; omega
  have hneg : asc (fun i => (T i)⁻¹) (s + b) k * X =
      blockCross (fun i => (T i)⁻¹) (s + u) k (b + 1 - u) := by
    rw [show b + 1 - u = b - u + 1 by omega, blockCross, show s + u + (b - u) = s + b by omega]
  have hshift : ∀ p < k, asc T (s + b) p * X = X * asc T (s + u) p := by
    intro p hp'
    induction p with
    | zero => simp [asc]
    | succ p ih =>
      have hinv : X * (T (s + u + p))⁻¹ = (T (s + b + p))⁻¹ * X := by
        have := blockCross_mul_gen_left hT' (s := s + u) (a := a - u) (b := b - u)
          (l := s + u + p) (by omega) (by omega) (by omega)
        rwa [show s + u + p + (b - u) = s + b + p by omega] at this
      have hgen : T (s + b + p) * X = X * T (s + u + p) := by
        rw [← mul_inv_eq_iff_eq_mul, mul_assoc, hinv, ← mul_assoc, mul_inv_cancel, one_mul]
      rw [asc, asc, mul_assoc, hgen, ← mul_assoc, ih (by omega), mul_assoc]
  have hterm : ∀ p ∈ range k,
      E' * ((asc T (s + b) p : A) * asc (fun i => (T i)⁻¹) (s + b + p + 1) (k - p - 1)) *
        ((X : A) * E) = (q ^ p * q⁻¹ ^ (k - p - 1)) • (E' * (X : A) * E) := by
    intro p hp'
    have hp'' := Finset.mem_range.1 hp'
    have hc : Commute (asc T (s + b) p) (asc (fun i => (T i)⁻¹) (s + b + p + 1) (k - p - 1)) :=
      commute_asc fun i hi hi' => (commute_asc fun j hj hj' =>
        (hT.commute (.inr (by omega)) (by omega) (by omega)).inv_left).symm
    rw [← Units.val_mul, hc.eq, Units.val_mul, ← mul_assoc E',
      (h₂.inv hq).mul_asc (by omega) (by omega), smul_mul_assoc, smul_mul_assoc, mul_assoc E',
      ← mul_assoc (asc T (s + b) p : A), ← Units.val_mul, hshift p hp'', Units.val_mul,
      mul_assoc (X : A), h₃.asc_mul (by omega) (by omega), mul_smul_comm, mul_smul_comm,
      smul_smul, mul_comm (q⁻¹ ^ (k - p - 1)), ← mul_assoc]
  have hpos : (asc T (s + b) k : A) = asc (fun i => (T i)⁻¹) (s + b) k + (q - q⁻¹) •
      ∑ p ∈ range k, (asc T (s + b) p : A) *
        asc (fun i => (T i)⁻¹) (s + b + p + 1) (k - p - 1) := by
    rw [← asc_sub_asc_inv (N := N) (by omega) hz]; abel
  have hlast : E' * (X : A) * E = q⁻¹ ^ (b - u) • (if u < a then
      E' * blockCross (fun i => (T i)⁻¹) (s + (u + 1)) (a - (u + 1)) (b + 1 - (u + 1)) * E
      else q ^ (b - u) • (E' * (X : A) * E)) := by
    split_ifs with h
    · have hone : E' * blockCross (fun i => (T i)⁻¹) (s + u) 1 (b - u) = q⁻¹ ^ (b - u) • E' := by
        rw [(h₁.inv hq).mul_blockCross (by omega) (by omega), one_mul]
      rw [hX, show k = 1 + (a - (u + 1)) by omega,
        blockCross_add_left hT' _ _ _ _ (by omega), Units.val_mul, ← mul_assoc, hone,
        smul_mul_assoc, smul_mul_assoc, show b + 1 - (u + 1) = b - u by omega, Nat.add_assoc]
    · rw [smul_smul, ← mul_pow, inv_mul_cancel₀ hq, one_pow, one_smul]
  calc E' * asc T (s + b) a * (X : A) * E
      = E' * (asc T (s + b) k : A) * ((asc T (s + b + k) u : A) * ((X : A) * E)) := by
        rw [hsplit, Units.val_mul]; simp only [mul_assoc]
    _ = q ^ u • (E' * (asc (fun i => (T i)⁻¹) (s + b) k : A) * ((X : A) * E) +
        ((q - q⁻¹) * ∑ p ∈ range k, q ^ p * q⁻¹ ^ (k - p - 1)) • (E' * (X : A) * E)) := by
        rw [htail, mul_smul_comm, hpos, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
          Finset.mul_sum, Finset.sum_mul, Finset.sum_congr rfl hterm, ← Finset.sum_smul,
          smul_smul]
    _ = _ := by
        rw [mul_sum_zpow_eq_sub, mul_assoc E' _ ((X : A) * E), ← mul_assoc _ (X : A),
          ← Units.val_mul, hneg, ← mul_assoc, smul_add, ← zpow_natCast q u, smul_smul]
        congr 1
        conv_lhs => rw [hlast]
        rw [smul_smul]
        by_cases h : u < a
        · rw [if_pos h]
          congr 1
          rw [inv_pow, inv_pow, ← zpow_natCast q k, ← zpow_natCast q (b - u), ← zpow_neg,
            ← zpow_neg, Nat.cast_sub hub, hk, Nat.cast_sub hua, neg_sub,
            show (2 * (u : ℤ) - b) = u + -((b : ℤ) - u) by ring, zpow_add₀ hq, neg_sub]
          ring
        · rw [if_neg h]
          obtain rfl : u = a := by omega
          simp [hk]

/-- **The crossing of two cables in negative crossings of their parts.** -/
theorem mul_blockCross_mul_eq_sum {E : A} (s a : ℕ) :
    ∀ b, s + a + b ≤ N → ∀ E' : A, AbsorbsRight T q E' s (s + b) →
      AbsorbsRight T q E' (s + b) (s + a + b) → AbsorbsLeft T q E s (s + a) →
      AbsorbsLeft T q E (s + a) (s + a + b) →
      E' * blockCross T s a b * E = ∑ u ∈ range (b + 1), crossCoeff q a b u •
        (E' * blockCross (fun i => (T i)⁻¹) (s + u) (a - u) (b - u) * E) := by
  intro b
  induction b with
  | zero =>
    intro hN E' h₁ h₂ h₃ h₄
    simp [crossCoeff_zero hp, blockCross]
  | succ b ih =>
    intro hN E' h₁ h₂ h₃ h₄
    have hF₁ : AbsorbsRight T q (E' * asc T (s + b) a) s (s + b) := fun i hi hi' => by
      have hc : Commute (T i) (asc T (s + b) a) :=
        commute_asc fun j hj hj' => hT.commute (.inl (by omega)) (by omega) (by omega)
      rw [mul_assoc, ← Units.val_mul, ← hc.eq, Units.val_mul, ← mul_assoc,
        h₁ i hi (by omega), smul_mul_assoc]
    have hF₂ : AbsorbsRight T q (E' * asc T (s + b) a) (s + b) (s + a + b) := fun i hi hi' => by
      rw [mul_assoc, ← Units.val_mul, asc_mul_gen hT hi (by omega) (by omega), Units.val_mul,
        ← mul_assoc, h₂ (i + 1) (by omega) (by omega), smul_mul_assoc]
    rw [blockCross, Units.val_mul, ← mul_assoc, ih (by omega) _ hF₁ hF₂ h₃
      (h₄.mono le_rfl (by omega))]
    rw [← Nat.add_assoc] at h₁
    rw [show s + (b + 1) = s + b + 1 by omega, show s + a + (b + 1) = s + a + b + 1 by omega] at h₂
    rw [show s + a + (b + 1) = s + a + b + 1 by omega] at h₄
    set D : ℕ → A := fun u =>
      E' * blockCross (fun i => (T i)⁻¹) (s + u) (a - u) (b + 1 - u) * E with hD
    have hterm : ∀ u ∈ range (b + 1), crossCoeff q a b u • (E' * asc T (s + b) a *
          blockCross (fun i => (T i)⁻¹) (s + u) (a - u) (b - u) * E) =
        (q ^ (u : ℤ) * crossCoeff q a b u) • D u +
          (q ^ (2 * (u : ℤ) - b) * (q ^ ((a : ℤ) - u) - q ^ ((u : ℤ) - a)) *
            crossCoeff q a b u) • D (u + 1) := by
      intro u hu
      have hu' := Finset.mem_range.1 hu
      by_cases hua : u ≤ a
      · rw [mul_asc_mul_blockCross_inv hq hT hz (by omega) hua (by omega) h₁ h₂ h₃ h₄, smul_add,
          smul_smul, smul_smul, mul_comm (crossCoeff q a b u), mul_comm (crossCoeff q a b u)]
      · simp [crossCoeff_eq_zero b (show a < u by omega)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_range_succ' _ (b + 1),
      Finset.sum_range_succ' _ b]
    simp only [crossCoeff_succ hp hq, crossCoeff_zero hp, add_smul, Finset.sum_add_distrib,
      Nat.cast_zero, zpow_zero, one_mul, Nat.cast_add, Nat.cast_one]
    have htop : ∑ u ∈ range (b + 1), (q ^ ((u : ℤ) + 1) * crossCoeff q a b (u + 1)) • D (u + 1) =
        ∑ u ∈ range b, (q ^ ((u : ℤ) + 1) * crossCoeff q a b (u + 1)) • D (u + 1) := by
      rw [Finset.sum_range_succ, show crossCoeff q a b (b + 1) = 0 by simp [crossCoeff]]
      simp
    rw [htop]
    abel

end QuiverSeries.RibbonSkein
