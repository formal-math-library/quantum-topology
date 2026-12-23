import Canon.Other.Proofs.Lemmas.KnotPolynomial.Kashaev.Equality
import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.Rationality.Gauge
import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.FiveTwo.Growth
import Canon.Other.Proofs.Lemmas.QuantumGroup.QBinomial

/-!
# The coloured Jones polynomial of `5₂` at a root of unity

The cut state sum of the closure of `σ₁ σ₂ σ₁⁻¹ σ₂ σ₁ σ₁` at `q = exp (2π i / N)` is a triple sum;
the q-binomial theorem collapses it to `q` times the conjugate of Kashaev's double sum.

## Main results

* `Canon.FiveTwo.reducedColoredJonesValue_word`
-/

noncomputable section

open Finset

namespace Canon.FiveTwo

open QuantumDilog (root)
open MelvinMorton BraidWord
open Kashaev (quarterRoot squareRoot)

/-- The braid word `σ₁ σ₂ σ₁⁻¹ σ₂ σ₁ σ₁`. -/
abbrev word : BraidWord 3 :=
  [(⟨0, by omega⟩, true), (⟨1, by omega⟩, true), (⟨0, by omega⟩, false), (⟨1, by omega⟩, true),
    (⟨0, by omega⟩, true), (⟨0, by omega⟩, true)]

/-- The closure is a knot diagram. -/
theorem word_isKnotDiagram : word.closureDiagram.IsKnotDiagram := by
  refine (numComponents_closureDiagram word).trans (Nat.card_eq_one_iff_unique.2 ⟨⟨?_⟩, ⟨⟦0⟧⟩⟩)
  have h : ∀ p : Fin 3, ∃ k : Fin 3,
      (BraidGroup.toPerm (BraidGroup.ofWord word) ^ (k : ℕ)) 0 = p := by decide +kernel
  refine Quotient.ind₂ fun p q => Quotient.sound ?_
  obtain ⟨k, rfl⟩ := h p
  obtain ⟨j, rfl⟩ := h q
  exact Equiv.Perm.sameCycle_pow_left.2 (Equiv.Perm.sameCycle_pow_right.2 (.refl _ _))

/-- The crossing of a letter. -/
abbrev cr (c : Fin 6) : Fin word.closureDiagram.numCrossings := ⟨c, c.isLt⟩

/-- The labelling of the summand `(n, y, k)`: `n` enters the fourth crossing below, `y` the third
one, and the lower strand loses `k` there. -/
def label (n y k : ℕ) (v : Fin word.closureDiagram.numCrossings × Bool) : ℕ :=
  if v.2 then ![n - k, y, n - k, 0, n - y, 0] ⟨v.1, v.1.isLt⟩
  else ![0, 0, y, n, y - k, n - k] ⟨v.1, v.1.isLt⟩

/-- The order of the visits along the closure. -/
theorem nextVisit_word :
    word.closureDiagram.nextVisit (cr 0, false) = (cr 1, false) ∧
      word.closureDiagram.nextVisit (cr 0, true) = (cr 2, true) ∧
      word.closureDiagram.nextVisit (cr 1, false) = (cr 3, true) ∧
      word.closureDiagram.nextVisit (cr 1, true) = (cr 2, false) ∧
      word.closureDiagram.nextVisit (cr 2, false) = (cr 4, false) ∧
      word.closureDiagram.nextVisit (cr 2, true) = (cr 3, false) ∧
      word.closureDiagram.nextVisit (cr 3, false) = (cr 1, true) ∧
      word.closureDiagram.nextVisit (cr 3, true) = (cr 4, true) ∧
      word.closureDiagram.nextVisit (cr 4, false) = (cr 5, true) ∧
      word.closureDiagram.nextVisit (cr 4, true) = (cr 5, false) ∧
      word.closureDiagram.nextVisit (cr 5, false) = (cr 0, true) ∧
      word.closureDiagram.nextVisit (cr 5, true) = (cr 0, false) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact (nextVisit_closureDiagram word _).trans
      (Prod.ext (Fin.ext (by decide +kernel)) (by decide +kernel))

/-- The labels of a summand. -/
theorem label_values (n y k : ℕ) :
    label n y k (cr 0, false) = 0 ∧ label n y k (cr 0, true) = n - k ∧
      label n y k (cr 1, false) = 0 ∧ label n y k (cr 1, true) = y ∧
      label n y k (cr 2, false) = y ∧ label n y k (cr 2, true) = n - k ∧
      label n y k (cr 3, false) = n ∧ label n y k (cr 3, true) = 0 ∧
      label n y k (cr 4, false) = y - k ∧ label n y k (cr 4, true) = n - y ∧
      label n y k (cr 5, false) = n - k ∧ label n y k (cr 5, true) = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The labels of a summand are at most its first index. -/
theorem label_le {n y k : ℕ} (hy : y ≤ n) (v : Fin word.closureDiagram.numCrossings × Bool) :
    label n y k v ≤ n := by
  obtain ⟨c, o⟩ := v
  obtain ⟨i, rfl⟩ : ∃ i, c = cr i := ⟨⟨c, c.isLt⟩, rfl⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := label_values n y k
  match i, o with
  | 0, false => exact a1.trans_le (Nat.zero_le _)
  | 0, true => exact a2.trans_le (Nat.sub_le _ _)
  | 1, false => exact a3.trans_le (Nat.zero_le _)
  | 1, true => exact a4.trans_le hy
  | 2, false => exact a5.trans_le hy
  | 2, true => exact a6.trans_le (Nat.sub_le _ _)
  | 3, false => exact a7.le
  | 3, true => exact a8.trans_le (Nat.zero_le _)
  | 4, false => exact a9.trans_le ((Nat.sub_le _ _).trans hy)
  | 4, true => exact a10.trans_le (Nat.sub_le _ _)
  | 5, false => exact a11.trans_le (Nat.sub_le _ _)
  | 5, true => exact a12.trans_le (Nat.zero_le _)

/-- The turning of the edges of the closure. -/
theorem axisTurning_word :
    axisTurning word (cr 0, true) = -1 ∧ axisTurning word (cr 1, false) = 0 ∧
      axisTurning word (cr 1, true) = -1 ∧ axisTurning word (cr 2, false) = 0 ∧
      axisTurning word (cr 2, true) = 0 ∧ axisTurning word (cr 3, false) = 0 ∧
      axisTurning word (cr 3, true) = 0 ∧ axisTurning word (cr 4, false) = 0 ∧
      axisTurning word (cr 4, true) = 0 ∧ axisTurning word (cr 5, false) = 0 ∧
      axisTurning word (cr 5, true) = 0 := by
  unfold axisTurning IsFirst
  refine ⟨if_pos ?_, if_neg ?_, if_pos ?_, if_neg ?_, if_neg ?_, if_neg ?_, if_neg ?_, if_neg ?_,
    if_neg ?_, if_neg ?_, if_neg ?_⟩ <;>
    (unfold BraidWord.Touches visitPos; decide +kernel)

/-- The cut edge is the lower one entering the first crossing. -/
theorem edgeAt_word (hw : ∀ p, word.IsTouched p) : edgeAt hw 0 0 = (cr 0, false) := by
  have ht : Touches word (cr 0) 0 := by
    unfold BraidWord.Touches
    decide
  rw [edgeAt, crossingFrom_eq hw (c := cr 0) (Nat.zero_le _) ht fun j _ hj =>
    absurd hj (Nat.not_lt_zero _)]
  rfl

/-- A flow that is zero on the cut edge is the labelling of a summand. -/
theorem eq_label {l : Fin word.closureDiagram.numCrossings × Bool → ℕ}
    (hl : IsFlow word.closureDiagram l) (h0 : l (cr 0, false) = 0) :
    l (cr 2, false) - l (cr 4, false) ≤ l (cr 2, false) ∧ l (cr 2, false) ≤ l (cr 3, false) ∧
      l = label (l (cr 3, false)) (l (cr 2, false)) (l (cr 2, false) - l (cr 4, false)) := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ := nextVisit_word
  have h1 := hl (cr 0)
  have h2 := hl (cr 1)
  have h3 := hl (cr 2)
  have h4 := hl (cr 3)
  have h5 := hl (cr 4)
  have h6 := hl (cr 5)
  rw [e1, e2] at h1
  rw [e3, e4] at h2
  rw [e5, e6] at h3
  rw [e7, e8] at h4
  rw [e9, e10] at h5
  rw [e11, e12] at h6
  have key : l (cr 1, false) = 0 ∧ l (cr 3, true) = 0 ∧ l (cr 5, true) = 0 ∧
      l (cr 5, false) = l (cr 0, true) ∧ l (cr 2, true) = l (cr 0, true) ∧
      l (cr 1, true) = l (cr 2, false) ∧ l (cr 4, false) ≤ l (cr 2, false) ∧
      l (cr 0, true) + l (cr 2, false) = l (cr 3, false) + l (cr 4, false) ∧
      l (cr 4, true) + l (cr 2, false) = l (cr 3, false) := by omega
  clear h1 h2 h3 h4 h5 h6
  refine ⟨Nat.sub_le _ _, by omega, funext fun ⟨c, o⟩ => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, c = cr i := ⟨⟨c, c.isLt⟩, rfl⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := label_values (l (cr 3, false))
    (l (cr 2, false)) (l (cr 2, false) - l (cr 4, false))
  match i, o with
  | 0, false => refine Eq.trans ?_ a1.symm; omega
  | 0, true => refine Eq.trans ?_ a2.symm; omega
  | 1, false => refine Eq.trans ?_ a3.symm; omega
  | 1, true => refine Eq.trans ?_ a4.symm; omega
  | 2, false => exact a5.symm
  | 2, true => refine Eq.trans ?_ a6.symm; omega
  | 3, false => exact a7.symm
  | 3, true => refine Eq.trans ?_ a8.symm; omega
  | 4, false => refine Eq.trans ?_ a9.symm; omega
  | 4, true => refine Eq.trans ?_ a10.symm; omega
  | 5, false => refine Eq.trans ?_ a11.symm; omega
  | 5, true => refine Eq.trans ?_ a12.symm; omega

section Entries

/-- An entry of a negative crossing is one of a positive crossing in the inverse variables, up to
a power. -/
theorem colourEntry_false_eq_inv {R : Type*} [CommRing R] (A Z : Rˣ) (a b k : ℕ) :
    colourEntry A Z false a b k =
      colourEntry A⁻¹ Z⁻¹ true a b k * ((A ^ (-4 * (k : ℤ) * ((a : ℤ) - b - k)) : Rˣ) : R) := by
  have h : ∀ i, loweringFactor A⁻¹ Z⁻¹ true a i = loweringFactor A Z false a i := fun i => by
    simp only [loweringFactor, if_true, Bool.false_eq_true, if_false, inv_zpow', neg_neg]
    ring
  rw [colourEntry, colourEntry, inv_pow, qBinom_inv, prod_congr rfl fun i _ => h i]
  have hu : leadingUnit Z false ^ ((a : ℤ) + b + 1) * A ^ entryShift false a b k =
      leadingUnit Z⁻¹ true ^ ((a : ℤ) + b + 1) * A⁻¹ ^ entryShift true a b k *
        A ^ (-4 * (k : ℤ) * ((a : ℤ) - b - k)) := by
    rw [mul_assoc, inv_zpow' A, ← zpow_add]
    simp only [leadingUnit, entryShift, if_true, Bool.false_eq_true, if_false, inv_zpow', neg_neg]
    ring_nf
  rw [hu, Units.val_mul]
  ring

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- The two notations for the root of unity agree. -/
theorem squareRoot_eq_root : squareRoot N = root N := by
  rw [squareRoot, Kashaev.root, root, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- An entry of a positive crossing at the root of unity. -/
theorem colourEntry_true_eq {a b k : ℕ} (ha : a < N) (hk : k ≤ a) :
    colourEntry (quarterRoot N) (quarterRoot N ^ (N : ℤ)) true a b k =
      (-Kashaev.root N) ^ ((a : ℤ) + b + 1 - k) * squareRoot N ^ ((a : ℤ) * b - k * ((a : ℤ) - k)) *
        (qPochhammer (squareRoot N) a ^ 2 /
          (qPochhammer (squareRoot N) k * qPochhammer (squareRoot N) (a - k) ^ 2)) := by
  have hA : (quarterRoot N : ℂ) ≠ 0 := (quarterRoot N).ne_zero
  rw [Kashaev.colourEntry_true_eq ha hk, neg_eq_neg_one_mul (Kashaev.root N), mul_zpow,
    ← Kashaev.quarterRoot_sq, Kashaev.squareRoot_eq_zpow, ← zpow_mul, ← zpow_mul, mul_assoc _ _
      ((quarterRoot N : ℂ) ^ _), ← zpow_add₀ hA,
    show ((a : ℤ) + b + 1 - k) = ((a + b + 1 + k : ℕ) : ℤ) + 2 * (-(k : ℤ)) by push_cast; ring,
    zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_natCast, zpow_mul (-1 : ℂ)]
  norm_num
  left
  congr 1
  ring

/-- An entry of a negative crossing at the root of unity. -/
theorem colourEntry_false_eq {a b k : ℕ} (ha : a < N) (hk : k ≤ a) :
    colourEntry (quarterRoot N) (quarterRoot N ^ (N : ℤ)) false a b k =
      (-1) ^ k * (-Kashaev.root N) ^ (-((a : ℤ) + b + 1 - k)) *
          squareRoot N ^ (-(b : ℤ) * ((a : ℤ) - k) + ((k + 1).choose 2 : ℕ) - (a : ℤ) * (a + 1) +
            ((a : ℤ) - k) * ((a : ℤ) - k + 1)) *
        (qPochhammer (squareRoot N) a ^ 2 /
          (qPochhammer (squareRoot N) k * qPochhammer (squareRoot N) (a - k) ^ 2)) := by
  have hq := Kashaev.isPrimitiveRoot_squareRoot (N := N)
  have hq0 := Kashaev.root_ne_zero hq
  set q := squareRoot N with hqdef
  set φ := starRingEnd ℂ
  have hAc : Units.map φ.toMonoidHom (quarterRoot N) = (quarterRoot N)⁻¹ := by
    refine Units.ext ?_
    simp [φ, quarterRoot, ← Complex.exp_conj, ← Complex.exp_neg, neg_div, map_ofNat]
  have hsc : φ (-Kashaev.root N) = (-Kashaev.root N)⁻¹ := by
    rw [map_neg, inv_neg, Kashaev.root, ← Complex.exp_conj, ← Complex.exp_neg]
    simp [neg_div]
  have hqc : φ q = q⁻¹ := by
    rw [hqdef, squareRoot, map_pow, ← neg_sq (Kashaev.root N), ← inv_pow, ← hsc, map_neg, neg_sq]
  have hpc : ∀ m, φ (qPochhammer q m) = qPochhammer q⁻¹ m := fun m => by
    simp [qPochhammer, map_prod, hqc]
  rw [colourEntry_false_eq_inv, ← inv_zpow, ← hAc, ← map_zpow, ← map_colourEntry,
    colourEntry_true_eq ha hk, map_mul, map_mul, map_zpow₀, map_zpow₀, hsc, ← hqdef, hqc,
    map_div₀, map_mul, map_pow, map_pow, hpc, hpc, hpc,
    Kashaev.qPochhammer_inv hq0, Kashaev.qPochhammer_inv hq0, Kashaev.qPochhammer_inv hq0,
    Units.val_zpow_eq_zpow_val, show -4 * (k : ℤ) * ((a : ℤ) - b - k) =
      4 * (-(k : ℤ) * ((a : ℤ) - b - k)) by ring, zpow_mul, ← Kashaev.squareRoot_eq_zpow, ← hqdef,
    inv_zpow', inv_zpow']
  have hc : ∀ m : ℕ, (((m + 1).choose 2 : ℕ) : ℤ) * 2 = (m : ℤ) * (m + 1) := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.choose_succ_succ' (m + 1), Nat.choose_one_right]
      push_cast
      linear_combination ih
  have key : ∀ (u P Q R : ℂ) (c₁ c₂ c₃ : ℕ) (e₁ e₂ e₃ : ℤ),
      e₃ = e₁ + e₂ + (c₂ : ℤ) - 2 * c₁ + 2 * c₃ →
      u * q ^ e₁ * (((-1) ^ a * (q ^ c₁)⁻¹ * P) ^ 2 /
          ((-1) ^ k * (q ^ c₂)⁻¹ * Q * ((-1) ^ (a - k) * (q ^ c₃)⁻¹ * R) ^ 2)) * q ^ e₂ =
        (-1) ^ k * u * q ^ e₃ * (P ^ 2 / (Q * R ^ 2)) := by
    intro u P Q R c₁ c₂ c₃ e₁ e₂ e₃ h
    rw [h, zpow_add₀ hq0, zpow_sub₀ hq0, zpow_add₀ hq0, zpow_add₀ hq0, mul_comm 2 (c₁ : ℤ),
      mul_comm 2 (c₃ : ℤ), zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, zpow_natCast,
      zpow_ofNat, zpow_ofNat]
    have h1 : ((-1 : ℂ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    have h2 : ((-1 : ℂ) ^ a) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    have h3 : ((-1 : ℂ) ^ (a - k)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    have h4 : ((-1 : ℂ) ^ k)⁻¹ = (-1) ^ k := by rw [← inv_pow]; norm_num
    simp only [div_eq_mul_inv, mul_pow, mul_inv, inv_pow, inv_inv, h2, h3, h4, inv_one]
    ring
  refine key _ _ _ _ _ _ _ _ _ _ ?_
  have h₃ := hc (a - k)
  rw [Nat.cast_sub hk] at h₃
  linear_combination hc a - h₃

/-- The weight of an edge round the axis at the root of unity. -/
theorem edgeWeight_eq (a : ℕ) :
    edgeWeight (quarterRoot N) (quarterRoot N ^ (N : ℤ)) (-1) a =
      (-Kashaev.root N) ^ (-1 : ℤ) * squareRoot N ^ (-(a : ℤ)) := by
  have hA : (quarterRoot N : ℂ) ≠ 0 := (quarterRoot N).ne_zero
  simp only [edgeWeight, Units.val_mul, Units.val_zpow_eq_zpow_val, ← zpow_mul,
    Kashaev.squareRoot_eq_zpow, ← Kashaev.quarterRoot_sq, zpow_neg_one]
  rw [show (N : ℤ) * -(2 * -1) = 2 * N by ring, Kashaev.quarterRoot_zpow_two_mul, inv_neg,
    ← zpow_neg, neg_one_mul, neg_mul, ← zpow_add₀ hA]
  ring_nf

end Entries

/-- The inner sum, by the q-binomial theorem. -/
theorem sum_neg_one_pow_mul_div {K : Type*} [Field K] {q : K} {N : ℕ}
    (hq : IsPrimitiveRoot q N) {y : ℕ} (hy : y < N) :
    ∑ k ∈ range (y + 1), (-1) ^ k * q ^ (k + 1).choose 2 /
      (qPochhammer q k * qPochhammer q (y - k)) = 1 := by
  have h : ∀ k ∈ range (y + 1), (-1) ^ k * q ^ (k + 1).choose 2 /
      (qPochhammer q k * qPochhammer q (y - k)) =
      gaussian q y k * q ^ k.choose 2 * (-q) ^ k / qPochhammer q y := fun k hk => by
    have hky : k ≤ y := Nat.lt_succ_iff.1 (mem_range.1 hk)
    rw [div_eq_div_iff (mul_ne_zero (Kashaev.qPochhammer_ne_zero hq (by omega))
      (Kashaev.qPochhammer_ne_zero hq (by omega))) (Kashaev.qPochhammer_ne_zero hq hy),
      ← Kashaev.gaussian_mul_qPochhammer q y k hky, Nat.choose_succ_succ' k, Nat.choose_one_right,
      pow_add, neg_pow]
    ring
  rw [sum_congr rfl h, ← sum_div, Kashaev.sum_gaussian_mul_pow,
    div_eq_one_iff_eq (Kashaev.qPochhammer_ne_zero hq hy), qPochhammer]
  exact prod_congr rfl fun r _ => by ring

variable {N : ℕ} [NeZero N]

/-- The weight of the summand `(n, y, k)`. -/
theorem colourStateWeight_label (hw : ∀ p, word.IsTouched p) {n y k : ℕ} (hn : n < N)
    (hy : y ≤ n) (hk : k ≤ y) :
    colourStateWeight word.closureDiagram (quarterRoot N) (quarterRoot N ^ (N : ℤ))
        (axisTurning word) (edgeAt hw 0 0) (label n y k) =
      squareRoot N ^ (1 - (y : ℤ) * (n + 1)) *
        (qPochhammer (squareRoot N) n ^ 2 / qPochhammer (squareRoot N) (n - y)) *
          ((-1) ^ k * squareRoot N ^ (k + 1).choose 2 /
            (qPochhammer (squareRoot N) k * qPochhammer (squareRoot N) (y - k))) := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ := nextVisit_word
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11⟩ := axisTurning_word
  have hpos : ∀ c, word.closureDiagram.isPositive (cr c) = ![true, true, false, true, true,
      true] c := by
    decide +kernel
  rw [edgeAt_word hw]
  unfold colourStateWeight LinkDiagram.stateWeight
  have hu : ∀ g : Fin word.closureDiagram.numCrossings → ℂ,
      ∏ c, g c = g (cr 0) * g (cr 1) * g (cr 2) * g (cr 3) * g (cr 4) * g (cr 5) :=
    fun g => Fin.prod_univ_six g
  have hu' : ∀ g : Fin word.closureDiagram.numCrossings × Bool → ℂ, ∏ v, g v =
      g (cr 0, true) * g (cr 0, false) * (g (cr 1, true) * g (cr 1, false)) *
        (g (cr 2, true) * g (cr 2, false)) * (g (cr 3, true) * g (cr 3, false)) *
        (g (cr 4, true) * g (cr 4, false)) * (g (cr 5, true) * g (cr 5, false)) := fun g => by
    rw [Fintype.prod_prod_type, hu]
    simp only [Fintype.prod_bool]
  rw [hu]
  erw [hu']
  have hne : ∀ c o, (c ≠ 0 ∨ o = true) →
      ((cr c, o) : Fin word.closureDiagram.numCrossings × Bool) ≠ (cr 0, false) := by decide
  simp only [hpos, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, Function.update_self,
    Function.update_of_ne, hne 0 true (.inr rfl), hne 1 true (.inr rfl), hne 2 true (.inr rfl),
    hne 3 true (.inr rfl), hne 4 true (.inr rfl), hne 5 true (.inr rfl),
    hne 1 false (.inl (by decide)), hne 2 false (.inl (by decide)),
    hne 3 false (.inl (by decide)), hne 4 false (.inl (by decide)),
    hne 5 false (.inl (by decide)), ne_eq, not_false_eq_true, Pi.one_apply]
  erw [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11]
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := label_values n y k
  simp only [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12]
  have h0 : ∀ s, edgeWeight (quarterRoot N) (quarterRoot N ^ (N : ℤ)) 0 s = 1 := fun s => by
    simp [edgeWeight]
  simp only [h0, edgeWeight_eq, mul_one, colourWeight, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Nat.sub_self, Nat.sub_zero, le_refl, Nat.zero_le, zero_add,
    add_zero, and_self, if_true]
  clear a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  rw [if_pos ⟨Nat.sub_le _ _, by omega⟩, if_pos ⟨hy, by omega⟩, if_pos ⟨trivial, by omega⟩,
    Nat.sub_sub_self hk, colourEntry_true_eq (b := n - k) (Nat.pos_of_ne_zero (NeZero.ne N)) le_rfl,
    colourEntry_true_eq (b := y) (Nat.pos_of_ne_zero (NeZero.ne N)) le_rfl,
    colourEntry_false_eq (show y < N by omega) hk,
    colourEntry_true_eq hn (Nat.sub_le n y),
    colourEntry_true_eq (show y - k < N by omega) le_rfl,
    colourEntry_true_eq (show n - k < N by omega) (Nat.zero_le _)]
  have hq := Kashaev.isPrimitiveRoot_squareRoot (N := N)
  have hq0 := Kashaev.root_ne_zero hq
  have hs0 : -Kashaev.root N ≠ 0 := neg_ne_zero.2 (Complex.exp_ne_zero _)
  have hp0 : ∀ m, m < N → qPochhammer (squareRoot N) m ≠ 0 :=
    fun m hm => Kashaev.qPochhammer_ne_zero hq hm
  simp only [show n - (n - y) = y by omega, Nat.sub_self, Nat.sub_zero,
    show qPochhammer (squareRoot N) 0 = 1 from rfl]
  push_cast [Nat.cast_sub hy, Nat.cast_sub hk, Nat.cast_sub (hk.trans hy)]
  set ν := -Kashaev.root N
  set q := squareRoot N
  have key : ∀ (a₀ a₁ a₂ a₃ a₄ a₅ b₀ b₁ b₂ b₃ b₄ b₅ c₀ c₁ d₀ d₁ E : ℤ) (s P₂ P₃ P₄ P₅ R : ℂ),
      a₀ + a₁ + a₂ + a₃ + a₄ + a₅ + c₀ + c₁ = 2 * ((n : ℤ) + 1) →
      (n : ℤ) + 1 + (b₀ + b₁ + b₂ + b₃ + b₄ + b₅ + d₀ + d₁) = E → P₂ * P₃ * P₄ * P₅ = R →
      ν ^ a₀ * q ^ b₀ * 1 * (ν ^ a₁ * q ^ b₁ * 1) * (s * ν ^ a₂ * q ^ b₂ * P₂) *
          (ν ^ a₃ * q ^ b₃ * P₃) * (ν ^ a₄ * q ^ b₄ * P₄) * (ν ^ a₅ * q ^ b₅ * P₅) *
        (ν ^ c₀ * q ^ d₀ * (ν ^ c₁ * q ^ d₁)) = q ^ E * (s * R) := by
    intro a₀ a₁ a₂ a₃ a₄ a₅ b₀ b₁ b₂ b₃ b₄ b₅ c₀ c₁ d₀ d₁ E s P₂ P₃ P₄ P₅ R hν hE hP
    have hν2 : ν ^ (2 * ((n : ℤ) + 1)) = q ^ ((n : ℤ) + 1) := by
      rw [zpow_mul, show ν ^ (2 : ℤ) = q from neg_sq (Kashaev.root N)]
    rw [← hν] at hν2
    simp only [zpow_add₀ hs0] at hν2
    rw [← hE, ← hP, zpow_add₀ hq0 ((n : ℤ) + 1), ← hν2]
    simp only [zpow_add₀ hq0]
    ring
  simp only [one_pow, mul_one, div_one, one_mul] at key ⊢
  refine (key _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (1 - (y : ℤ) * (n + 1) + (k + 1).choose 2) _ _ _ _ _
    (qPochhammer q n ^ 2 / (qPochhammer q (n - y) * (qPochhammer q k * qPochhammer q (y - k))))
    ?_ ?_ ?_).trans ?_
  · ring
  · ring
  · have := hp0 k (by omega)
    have := hp0 (n - y) (by omega)
    have := hp0 (n - k) (by omega)
    have := hp0 (y - k) (by omega)
    have := hp0 y (by omega)
    field_simp
  · rw [zpow_add₀ hq0, zpow_natCast]
    field_simp

/-- The reduced coloured Jones value of the closed word is `q` times the conjugate of Kashaev's
sum. -/
theorem reducedColoredJonesValue_word :
    word.closureDiagram.reducedColoredJonesValue N (2 * Real.pi * Complex.I / N) =
      root N * starRingEnd ℂ (kashaevSum N) := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  set hw := isTouched_of_isKnotDiagram (by norm_num : 2 ≤ 3) word_isKnotDiagram
  have hq := Kashaev.isPrimitiveRoot_squareRoot (N := N)
  have hq0 := Kashaev.root_ne_zero hq
  rw [LinkDiagram.reducedColoredJonesValue, LinkDiagram.reducedColoredJones,
    coloredJones_closureDiagram_of_isKnotDiagram (by norm_num : 2 ≤ 3) word_isKnotDiagram
      (⟨0, hN⟩ : Fin N), map_mul,
    mul_div_cancel_left₀ _ (Kashaev.intLaurentToRatFunc_bracketQInt_ne_zero hN),
    word_isKnotDiagram,
    show Complex.exp (2 * Real.pi * Complex.I / N / 4) = (quarterRoot N : ℂ) by
      rw [quarterRoot, Units.val_mk0]; congr 1; ring,
    eval_intLaurentToRatFunc]
  simp only [Nat.cast_one, sub_self, mul_zero, Int.negOnePow_zero, Units.val_one, Int.cast_one,
    one_mul]
  refine (map_sum_colourStateWeight _ word.closureDiagram _ _ _ _
    (Units.ext (by simp [laurentVariable]) : _ = quarterRoot N)).trans ?_
  have hsum : ∑ l ∈ cutBox word.closureDiagram (edgeAt hw 0 0) N,
      colourStateWeight word.closureDiagram (quarterRoot N) (quarterRoot N ^ (N : ℤ))
        (axisTurning word) (edgeAt hw 0 0) l =
      ∑ p ∈ (range N).sigma fun n => (range (n + 1)).sigma fun y => range (y + 1),
        colourStateWeight word.closureDiagram (quarterRoot N) (quarterRoot N ^ (N : ℤ))
          (axisTurning word) (edgeAt hw 0 0) (label p.1 p.2.1 p.2.2) := by
    refine (sum_of_injOn (fun p : (_ : ℕ) × (_ : ℕ) × ℕ => label p.1 p.2.1 p.2.2)
      (fun p hp r hr h => ?_) (fun p hp => ?_) (fun l hl hl' => ?_) fun _ _ => rfl).symm
    · obtain ⟨n, y, k⟩ := p
      obtain ⟨n', y', k'⟩ := r
      obtain ⟨-, -, -, -, a5, -, a7, -, a9, -⟩ := label_values n y k
      obtain ⟨-, -, -, -, b5, -, b7, -, b9, -⟩ := label_values n' y' k'
      simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_range] at hp hr
      obtain rfl : n = n' := a7.symm.trans ((congrFun h _).trans b7)
      obtain rfl : y = y' := a5.symm.trans ((congrFun h _).trans b5)
      obtain rfl : k = k' := by
        have := a9.symm.trans ((congrFun h _).trans b9)
        omega
      rfl
    · simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_range] at hp
      refine mem_cutBox.2 ⟨fun v => ?_, ?_⟩
      · exact lt_of_le_of_lt (label_le (by omega) v) hp.1
      · exact (congrArg (label p.1 p.2.1 p.2.2) (edgeAt_word hw)).trans (label_values _ _ _).1
    · refine colourStateWeight_eq_zero _ _ _ fun hflow => hl' ?_
      obtain ⟨h1, h2⟩ := mem_cutBox.1 hl
      obtain ⟨hk, hy, he⟩ := eq_label hflow ((congrArg l (edgeAt_word hw)).symm.trans h2)
      exact ⟨⟨l (cr 3, false), l (cr 2, false), l (cr 2, false) - l (cr 4, false)⟩,
        mem_sigma.2 ⟨mem_range.2 (h1 _), mem_sigma.2 ⟨mem_range.2 (Nat.lt_succ_of_le hy),
          mem_range.2 (Nat.lt_succ_of_le hk)⟩⟩, he.symm⟩
  refine hsum.trans ?_
  rw [sum_sigma, kashaevSum, map_sum, mul_sum]
  refine sum_congr rfl fun n hn => ?_
  rw [mem_range] at hn
  rw [sum_sigma, map_sum, mul_sum]
  refine (sum_congr rfl fun y hy => ?_).trans (sum_range_reflect _ (n + 1))
  have hyn : y ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hy)
  rw [sum_congr rfl fun k hk => colourStateWeight_label hw hn hyn
      (Nat.lt_succ_iff.1 (mem_range.1 hk)), ← mul_sum,
    sum_neg_one_pow_mul_div hq (show y < N by omega), mul_one, Nat.add_sub_cancel]
  have hc : starRingEnd ℂ (root N) = (root N)⁻¹ := by
    rw [root, ← Complex.exp_conj, ← Complex.exp_neg]
    simp [neg_div, map_ofNat]
  have hp : ∀ m, starRingEnd ℂ (qPochhammer (root N) m) = qPochhammer (root N)⁻¹ m := fun m => by
    simp [qPochhammer, map_prod, hc]
  have hp' : starRingEnd ℂ (qPochhammer (root N)⁻¹ (n - y)) = qPochhammer (root N) (n - y) := by
    simp [qPochhammer, map_prod, hc]
  rw [summand, map_mul, map_div₀, map_pow, map_inv₀, map_pow, hc, hp, hp', inv_pow, inv_inv,
    squareRoot_eq_root, Kashaev.qPochhammer_inv (squareRoot_eq_root (N := N) ▸ hq0)]
  rw [squareRoot_eq_root] at hq0
  have hsq : ((-1 : ℂ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  rw [mul_pow, mul_pow, hsq, one_mul, inv_pow, ← pow_mul,
      ← zpow_natCast (root N) ((n - y) * (n + 1)),
    ← zpow_natCast (root N) ((n + 1).choose 2 * 2), ← zpow_neg]
  have hch : (n + 1).choose 2 * 2 = n * (n + 1) := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm n,
      Nat.div_mul_cancel (by simpa [mul_comm] using (Nat.even_mul_succ_self n).two_dvd)]
  rw [hch, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hyn, Nat.cast_succ,
    show 1 - (y : ℤ) * (n + 1) = 1 + (-(n * ((n : ℤ) + 1)) + ((n : ℤ) - y) * (n + 1)) by ring,
    zpow_add₀ hq0, zpow_add₀ hq0, zpow_one]
  ring

end Canon.FiveTwo

end
