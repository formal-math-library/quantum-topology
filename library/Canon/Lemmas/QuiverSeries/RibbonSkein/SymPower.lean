import Canon.Lemmas.QuiverSeries.RibbonSkein.CrossingExpansion
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Ring.GeomSum

/-!
# The idempotent of a symmetric power

For units `T i` of an algebra that satisfy the braid relations and `T i - (T i)⁻¹ = q - q⁻¹`,
`sym T q s n` is the idempotent on the strands from `s` to `s + n` that absorbs their generators
with the eigenvalue `q` from both sides. It is defined by recursion on the number of strands; the
file proves that it is the only such element fixed by the recursion, and gives the recursion in
which only one generator appears between two smaller idempotents.
-/

open Finset MulOpposite

namespace QuiverSeries.RibbonSkein

variable {K : Type*} [Field K] {A : Type*} [Ring A] [Algebra K A] {T : ℕ → Aˣ} {q : K}

/-- The sum `1 + q² + ⋯ + q ^ (2 (n - 1))`. -/
def sqGeom (q : K) (n : ℕ) : K := ∑ p ∈ range n, (q ^ 2) ^ p

/-- These sums are not zero when `q` is no root of unity. -/
theorem sqGeom_ne_zero (hp : ∀ n, 0 < n → (q ^ 2) ^ n ≠ 1) {n : ℕ} (hn : 0 < n) :
    sqGeom q n ≠ 0 := fun h => by
  have := geom_sum_mul (q ^ 2) n
  rw [show ∑ i ∈ range n, (q ^ 2) ^ i = 0 from h, zero_mul, eq_comm, sub_eq_zero] at this
  exact hp n hn this

/-- The symmetrising idempotent of the `n` strands that start at `s`. -/
def sym (T : ℕ → Aˣ) (q : K) (s : ℕ) : ℕ → A
  | 0 => 1
  | n + 1 =>
    (sqGeom q (n + 1))⁻¹ • ((∑ p ∈ range (n + 1), q ^ p • (asc T (s + n - p) p : A)) * sym T q s n)

/-- The idempotent of one strand is one. -/
theorem sym_one (s : ℕ) : sym T q s 1 = 1 := by simp [sym, sqGeom, asc]

/-- What commutes with the generators of the strands commutes with their idempotent. -/
theorem commute_sym {x : A} {s n : ℕ} (h : ∀ i, s ≤ i → i + 1 < s + n → Commute x (T i)) :
    Commute x (sym T q s n) := by
  induction n with
  | zero => exact Commute.one_right x
  | succ n ih =>
    refine ((Commute.sum_right _ _ _ fun p hp' => ?_).mul_right
      (ih fun i hi hi' => h i hi (by omega))).smul_right _
    have hp'' := mem_range.1 hp'
    have key : ∀ k, k ≤ p → Commute x (asc T (s + n - p) k : A) := fun k hk => by
      induction k with
      | zero => simp [asc]
      | succ k ih' =>
        rw [asc, Units.val_mul]
        exact (ih' (by omega)).mul_right (h _ (by omega) (by omega))
    exact (key p le_rfl).smul_right _

/-- A homomorphism that carries the generators of one block of strands to those of another
carries the idempotent to the idempotent. -/
theorem map_sym {B : Type*} [Ring B] [Algebra K B] (φ : A →ₐ[K] B) {U : ℕ → Bˣ} {s s' n : ℕ}
    (h : ∀ i, i + 1 < n → φ (T (s + i)) = U (s' + i)) :
    φ (sym T q s n) = sym U q s' n := by
  induction n with
  | zero => simp [sym]
  | succ n ih =>
    rw [sym, sym, map_smul, map_mul, ih fun i hi => h i (by omega), map_sum]
    congr 2
    refine Finset.sum_congr rfl fun p hp' => ?_
    have hp'' := mem_range.1 hp'
    rw [map_smul]
    congr 1
    have key : ∀ k, k ≤ p → φ (asc T (s + n - p) k : A) = (asc U (s' + n - p) k : B) :=
        fun k hk => by
      induction k with
      | zero => simp [asc]
      | succ k ih' =>
        rw [asc, asc, Units.val_mul, Units.val_mul, map_mul, ih' (by omega),
          show s + n - p + k = s + (n - p + k) by omega, h _ (by omega),
          show s' + (n - p + k) = s' + n - p + k by omega]
    exact key p le_rfl

/-- What absorbs the generators from the right is fixed by the idempotent from the right. -/
theorem AbsorbsRight.mul_sym (hp : ∀ n, 0 < n → (q ^ 2) ^ n ≠ 1) {E : A} {s t : ℕ}
    (h : AbsorbsRight T q E s t) {r n : ℕ} (hr : s ≤ r) (hn : r + n ≤ t) :
    E * sym T q r n = E := by
  induction n with
  | zero => simp [sym]
  | succ n ih =>
    have hterm : ∀ p ∈ range (n + 1),
        E * (q ^ p • (asc T (r + n - p) p : A)) = (q ^ 2) ^ p • E := fun p hp' => by
      have := mem_range.1 hp'
      rw [mul_smul_comm, h.mul_asc (by omega) (by omega), smul_smul, ← pow_mul, ← pow_add, two_mul]
    rw [sym, mul_smul_comm, ← mul_assoc, Finset.mul_sum, Finset.sum_congr rfl hterm,
      ← Finset.sum_smul, smul_mul_assoc, ih (by omega), smul_smul]
    exact (congrArg (· • E) (inv_mul_cancel₀ (sqGeom_ne_zero hp n.succ_pos))).trans (one_smul K E)

/-- The generators in the opposite algebra. -/
def opSeq (T : ℕ → Aˣ) (i : ℕ) : Aᵐᵒᵖˣ :=
  ⟨op (T i : A), op (((T i)⁻¹ : Aˣ) : A), by rw [← op_mul, Units.inv_mul, op_one],
    by rw [← op_mul, Units.mul_inv, op_one]⟩

/-- The generator in the opposite algebra is the opposite of the generator. -/
theorem val_opSeq (T : ℕ → Aˣ) (i : ℕ) : (opSeq T i : Aᵐᵒᵖ) = op (T i : A) := rfl

/-- The inverse generator in the opposite algebra. -/
theorem val_opSeq_inv (T : ℕ → Aˣ) (i : ℕ) :
    (((opSeq T i)⁻¹ : Aᵐᵒᵖˣ) : Aᵐᵒᵖ) = op (((T i)⁻¹ : Aˣ) : A) := rfl

/-- The opposite generators satisfy the braid relations. -/
theorem IsBraidSeq.op {N : ℕ} (hT : IsBraidSeq T N) : IsBraidSeq (opSeq T) N where
  comm i j hij hj := Units.ext (by
    simp only [Units.val_mul, val_opSeq, ← MulOpposite.op_mul]
    exact congrArg MulOpposite.op (congrArg Units.val (hT.comm i j hij hj)).symm)
  braid i hi := Units.ext (by
    simp only [Units.val_mul, val_opSeq, ← MulOpposite.op_mul, ← mul_assoc]
    exact congrArg MulOpposite.op (congrArg Units.val (hT.braid i hi)))

variable (hp : ∀ n, 0 < n → (q ^ 2) ^ n ≠ 1) (hq : q ≠ 0) {N : ℕ} (hT : IsBraidSeq T N)
  (hz : ∀ i, i + 1 < N → (T i : A) - ((T i)⁻¹ : Aˣ) = (q - q⁻¹) • (1 : A))
include hp hq hT hz

omit hp in
/-- The idempotent absorbs its generators from the left. -/
theorem absorbsLeft_sym {s n : ℕ} (hN : s + n ≤ N) :
    AbsorbsLeft T q (sym T q s n) s (s + n) := by
  induction n with
  | zero => intro i hi hi'; omega
  | succ n ih =>
    intro i hi hi'
    obtain ⟨t, ht⟩ : ∃ t, s + n = i + (t + 1) := ⟨s + n - i - 1, by omega⟩
    have hn : t < n := by omega
    set E := sym T q s n
    set D : ℕ → A := fun p => asc T (s + n - p) p with hD
    have hrel : (T i : A) * T i = (q - q⁻¹) • (T i : A) + 1 := by
      have h1 := congrArg (fun y => (T i : A) * y) (hz i (by omega))
      simp only [mul_sub, mul_smul_comm, mul_one, Units.mul_inv] at h1
      rw [← h1, sub_add_cancel]
    have hup : (T i : A) * D t = D (t + 1) := by
      simp only [hD, show s + n - (t + 1) = i by omega, show s + n - t = i + 1 by omega]
      rw [asc_succ', Units.val_mul]
    have hstay : ∀ p ∈ range (n + 1), p ≠ t ∧ p ≠ t + 1 →
        ((T i : A) * D p - q • D p) * E = 0 := by
      intro p hp' hne
      have hp'' := mem_range.1 hp'
      rcases Nat.lt_or_ge p t with h | h
      · have hc : Commute (T i) (asc T (s + n - p) p) := commute_asc fun j hj hj' =>
          hT.commute (.inl (by omega)) (by omega) (by omega)
        simp only [hD, sub_mul, smul_mul_assoc]
        rw [← Units.val_mul, hc.eq, Units.val_mul, mul_assoc, ih (by omega) i hi (by omega),
          mul_smul_comm, sub_self]
      · have h1 := asc_mul_gen hT (t := s + n - p) (a := p) (l := i - 1) (by omega) (by omega)
          (by omega)
        rw [show i - 1 + 1 = i by omega] at h1
        simp only [hD, sub_mul, smul_mul_assoc]
        rw [← Units.val_mul, ← h1, Units.val_mul, mul_assoc,
          ih (by omega) (i - 1) (by omega) (by omega), mul_smul_comm, sub_self]
    have hsum : ∑ p ∈ range (n + 1), q ^ p • (((T i : A) * D p - q • D p) * E) = 0 := by
      rw [Finset.sum_eq_add t (t + 1) (by omega)
        (fun p hp' hne => by rw [hstay p hp' hne, smul_zero])
        (fun h => absurd (mem_range.2 (by omega)) h) (fun h => absurd (mem_range.2 (by omega)) h),
        ← hup, ← mul_assoc (T i : A), hrel]
      simp only [sub_mul, add_mul, smul_mul_assoc, one_mul]
      match_scalars <;> field_simp <;> ring
    rw [sym, mul_smul_comm, smul_comm q, ← mul_assoc, ← sub_eq_zero, ← smul_sub]
    refine (congrArg _ ?_).trans (smul_zero _)
    rw [← hsum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.smul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [hD, E, mul_smul_comm, smul_mul_assoc, sub_mul, smul_sub, smul_comm q]

omit hp in
/-- The opposite of the idempotent of the opposite generators absorbs from the right. -/
theorem absorbsRight_unop_sym {s n : ℕ} (hN : s + n ≤ N) :
    AbsorbsRight T q (unop (sym (opSeq T) q s n)) s (s + n) := fun i hi hi' => by
  have hz' : ∀ i, i + 1 < N →
      (opSeq T i : Aᵐᵒᵖ) - ((opSeq T i)⁻¹ : Aᵐᵒᵖˣ) = (q - q⁻¹) • (1 : Aᵐᵒᵖ) := fun i hi => by
    rw [val_opSeq, val_opSeq_inv, ← op_sub, hz i hi, op_smul, op_one]
  have := congrArg unop (absorbsLeft_sym hq hT.op hz' hN i hi hi')
  simpa [val_opSeq] using this

/-- The idempotents of the generators and of the opposite generators are opposite. -/
theorem unop_sym_opSeq {s n : ℕ} (hN : s + n ≤ N) :
    unop (sym (opSeq T) q s n) = sym T q s n := by
  have hL : AbsorbsRight (opSeq T) q (op (sym T q s n)) s (s + n) := fun i hi hi' => by
    have := congrArg op (absorbsLeft_sym hq hT hz hN i hi hi')
    simpa [val_opSeq] using this
  have h2 := congrArg unop (hL.mul_sym hp le_rfl le_rfl)
  rwa [unop_mul, unop_op, (absorbsRight_unop_sym hq hT hz hN).mul_sym hp le_rfl le_rfl] at h2

/-- The idempotent absorbs its generators from the right. -/
theorem absorbsRight_sym {s n : ℕ} (hN : s + n ≤ N) :
    AbsorbsRight T q (sym T q s n) s (s + n) := by
  rw [← unop_sym_opSeq hp hq hT hz hN]
  exact absorbsRight_unop_sym hq hT hz hN

/-- What absorbs the generators from the left is fixed by the idempotent from the left. -/
theorem AbsorbsLeft.sym_mul {E : A} {s t : ℕ} (h : AbsorbsLeft T q E s t) {r n : ℕ} (hr : s ≤ r)
    (hn : r + n ≤ t) (hN : r + n ≤ N) : sym T q r n * E = E := by
  have hE : AbsorbsRight (opSeq T) q (op E) s t := fun i hi hi' => by
    have := congrArg op (h i hi hi')
    simpa [val_opSeq] using this
  have h3 := congrArg unop (hE.mul_sym hp hr hn)
  rwa [unop_mul, unop_op, unop_sym_opSeq hp hq hT hz hN] at h3

/-- The idempotent of some strands absorbs that of fewer strands from the left. -/
theorem sym_mul_sym_right {s n r m : ℕ} (hN : s + n ≤ N) (hr : s ≤ r) (hm : r + m ≤ s + n) :
    sym T q s n * sym T q r m = sym T q s n :=
  (absorbsRight_sym hp hq hT hz hN).mul_sym hp hr hm

/-- The idempotent of some strands absorbs that of fewer strands from the right. -/
theorem sym_mul_sym_left {s n r m : ℕ} (hN : s + n ≤ N) (hr : s ≤ r) (hm : r + m ≤ s + n) :
    sym T q r m * sym T q s n = sym T q s n :=
  (absorbsLeft_sym hq hT hz hN).sym_mul hp hq hT hz hr hm (by omega)

/-- One generator between two idempotents of one strand fewer. -/
theorem sym_add_two {s n : ℕ} (hN : s + (n + 2) ≤ N) :
    sym T q s (n + 2) = (sqGeom q (n + 2))⁻¹ • sym T q s (n + 1) +
      ((sqGeom q (n + 2))⁻¹ * (q * sqGeom q (n + 1))) •
        (sym T q s (n + 1) * (T (s + n) : A) * sym T q s (n + 1)) := by
  have hE := absorbsRight_sym hp hq hT hz (s := s) (n := n + 1) (by omega)
  have hterm : ∀ p ∈ range (n + 1),
      sym T q s (n + 1) * (q ^ (p + 1) • (asc T (s + (n + 1) - (p + 1)) (p + 1) : A)) =
        (q * (q ^ 2) ^ p) • (sym T q s (n + 1) * (T (s + n) : A)) := fun p hp' => by
    have := mem_range.1 hp'
    rw [asc, Units.val_mul, mul_smul_comm, ← mul_assoc, hE.mul_asc (by omega) (by omega),
      smul_mul_assoc, smul_smul, show s + (n + 1) - (p + 1) + p = s + n by omega]
    congr 1
    ring
  have h0 := sym_mul_sym_left hp hq hT hz hN le_rfl (show s + (n + 1) ≤ s + (n + 2) by omega)
  conv_lhs =>
    rw [← h0, show sym T q s (n + 2) = (sqGeom q (n + 2))⁻¹ •
      ((∑ p ∈ range (n + 2), q ^ p • (asc T (s + (n + 1) - p) p : A)) * sym T q s (n + 1)) from rfl]
  rw [mul_smul_comm, ← mul_assoc, Finset.mul_sum, Finset.sum_range_succ',
    Finset.sum_congr rfl hterm, ← Finset.sum_smul, add_mul, smul_add, smul_mul_assoc, smul_smul,
    add_comm, ← Finset.mul_sum, Nat.sub_zero]
  simp only [asc, pow_zero, one_smul, Units.val_one, mul_one]
  rw [sym_mul_sym_right hp hq hT hz (by omega) le_rfl le_rfl]
  rfl

end QuiverSeries.RibbonSkein
