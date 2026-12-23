import Canon.Other.Proofs.Lemmas.KnotPolynomial.DiagramNetwork
import Canon.Other.Proofs.Lemmas.KnotPolynomial.QHolonomicity.IrreducibleEntry

/-!
# The entries of a crossing in a variable colour

The entry of a crossing on two irreducible modules of dimension `n`, divided by the framing factor
`A ^ (± (n ^ 2 - 1))`, is a polynomial in powers of `A` and of `Z = A ^ n`. Labels count raisings
from the lowest weight; the lower strand loses what the upper one gains. In these labels the entry
is, up to a gauge, `irreducibleEntry` with the roles of the two strands exchanged.
-/

noncomputable section

open Finset

namespace Canon.MelvinMorton

variable {R S : Type*} [CommRing R] [CommRing S] (A Z : Rˣ)

/-- A product of powers of one unit. -/
theorem prod_val_zpow {α : Type*} (t : Finset α) (u : Rˣ) (f : α → ℤ) :
    ∏ i ∈ t, ((u ^ f i : Rˣ) : R) = ((u ^ (∑ i ∈ t, f i) : Rˣ) : R) := by
  induction t using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih => rw [prod_cons, sum_cons, ih, zpow_add, Units.val_mul]

/-- The power of `Z` in the diagonal part of an entry, as a unit. -/
def leadingUnit (pos : Bool) : Rˣ := Z ^ (if pos then -2 else 2 : ℤ)

/-- The power of `A` that an entry has besides the powers of the leading unit. -/
def entryShift (pos : Bool) (a b k : ℕ) : ℤ :=
  if pos then 2 * (a + b + 1) + 4 * a * b + k * (k - 1)
  else -2 * (a + b + 1) - 4 * ((a : ℤ) - k) * (b + k) - k * (k - 1)

/-- The factor of an entry contributed by the `i`-th step down of the lower strand from `a`. -/
def loweringFactor (pos : Bool) (a i : ℕ) : R :=
  (if pos then 1 else -1) *
    (((Z ^ (2 : ℤ) * A ^ (2 * ((i : ℤ) - a)) : Rˣ) : R) -
      ((Z ^ (-2 : ℤ) * A ^ (-(2 * ((i : ℤ) - a))) : Rˣ) : R))

/-- The entry from lower `a` and upper `b` to lower `a - k` and upper `b + k`. -/
def colourEntry (pos : Bool) (a b k : ℕ) : R :=
  ((leadingUnit Z pos ^ ((a : ℤ) + b + 1) * A ^ entryShift pos a b k : Rˣ) : R) *
    qBinom (A ^ 2) a k * ∏ i ∈ range k, loweringFactor A Z pos a i

/-- The weight of the labels before and after a crossing. -/
def colourWeight (pos : Bool) (u l u' l' : ℕ) : R :=
  if l' ≤ l ∧ l' + u' = l + u then colourEntry A Z pos l u (l - l') else 0

/-- The power of `A` with which an edge of rotation `s` weighs its label. -/
def edgeWeight (s : ℤ) (a : ℕ) : R :=
  ((Z ^ (-(2 * s)) * A ^ (2 * s * (2 * a + 1)) : Rˣ) : R)

section Map

variable (φ : R →+* S)

/-- A ring map takes the leading unit to the one at the image of `Z`. -/
theorem map_leadingUnit (pos : Bool) :
    Units.map φ.toMonoidHom (leadingUnit Z pos) =
      leadingUnit (Units.map φ.toMonoidHom Z) pos :=
  map_zpow _ _ _

/-- A ring map takes a factor of a step to the one at the images. -/
theorem map_loweringFactor (pos : Bool) (u i : ℕ) :
    φ (loweringFactor A Z pos u i) =
      loweringFactor (Units.map φ.toMonoidHom A) (Units.map φ.toMonoidHom Z) pos u i := by
  cases pos <;> simp [loweringFactor, ← map_zpow, map_mul]

/-- A ring map takes an entry to the entry at the images. -/
theorem map_colourEntry (pos : Bool) (u l k : ℕ) :
    φ (colourEntry A Z pos u l k) =
      colourEntry (Units.map φ.toMonoidHom A) (Units.map φ.toMonoidHom Z) pos u l k := by
  simp only [colourEntry, map_mul, map_prod, map_loweringFactor, map_qBinom, map_pow,
    Units.val_mul, ← map_leadingUnit, ← map_zpow]
  rfl

/-- A ring map takes the weight of a crossing to that at the images. -/
theorem map_colourWeight (pos : Bool) (u l u' l' : ℕ) :
    φ (colourWeight A Z pos u l u' l') =
      colourWeight (Units.map φ.toMonoidHom A) (Units.map φ.toMonoidHom Z) pos u l u' l' := by
  rw [colourWeight, colourWeight]
  split_ifs
  · exact map_colourEntry A Z φ _ _ _ _
  · exact map_zero φ

/-- A ring map takes the weight of an edge to that at the images. -/
theorem map_edgeWeight (s : ℤ) (a : ℕ) :
    φ (edgeWeight A Z s a) =
      edgeWeight (Units.map φ.toMonoidHom A) (Units.map φ.toMonoidHom Z) s a := by
  simp [edgeWeight, ← map_zpow]

end Map

/-- In colour `n` a strand cannot drop from a label `≥ n` below `n`. -/
theorem colourEntry_eq_zero {n u k : ℕ} (hu : n ≤ u) (hk : u - n < k) (pos : Bool) (l : ℕ) :
    colourEntry A (A ^ (n : ℤ)) pos u l k = 0 := by
  rw [colourEntry, prod_eq_zero (mem_range.2 hk), mul_zero]
  have h₁ : ∀ e : ℤ, ((A ^ (n : ℤ)) ^ e * A ^ (e * (((u - n : ℕ) : ℤ) - u)) : Rˣ) = 1 :=
    fun e => by
    rw [← zpow_mul, ← zpow_add, Nat.cast_sub hu]
    exact (congrArg (A ^ ·) (by ring)).trans (zpow_zero A)
  have h₂ := h₁ (-2)
  rw [neg_mul] at h₂
  rw [loweringFactor, h₁ 2, h₂, sub_self, mul_zero]

/-- In colour `n` a crossing at which the lower strand drops below `n` has weight zero. -/
theorem colourWeight_eq_zero {n l l' : ℕ} (hl : n ≤ l) (hl' : l' < n) (pos : Bool) (u u' : ℕ) :
    colourWeight A (A ^ (n : ℤ)) pos u l u' l' = 0 := by
  rw [colourWeight]
  split_ifs
  · exact colourEntry_eq_zero A hl (by omega) pos u
  · rfl

/-- At `A = 1` an entry is a binomial coefficient times powers of the leading unit. -/
theorem colourEntry_one (pos : Bool) (u l k : ℕ) :
    colourEntry (1 : Rˣ) Z pos u l k = (leadingUnit Z pos : R) *
      ((leadingUnit Z pos : R) ^ (u + l) * (u.choose k : R) *
        (((leadingUnit Z pos)⁻¹ : Rˣ) - (leadingUnit Z pos : R)) ^ k) := by
  have hb : ∀ n j : ℕ, qBinom (1 : Rˣ) n j = (n.choose j : R) := by
    intro n
    induction n with
    | zero => rintro (_ | j) <;> simp [qBinom]
    | succ n ih =>
      rintro (_ | j)
      · simp
      · simp [qBinom_succ_succ, ih, Nat.choose_succ_succ, add_comm]
  have hf : ∀ i, loweringFactor (1 : Rˣ) Z pos u i =
      (((leadingUnit Z pos)⁻¹ : Rˣ) : R) - (leadingUnit Z pos : R) := fun i => by
    cases pos <;> simp [loweringFactor, leadingUnit, zpow_neg]
  rw [colourEntry, one_pow, hb, prod_congr rfl fun i _ => hf i, prod_const, card_range,
    one_zpow, mul_one, show ((u : ℤ) + l + 1) = ((u + l + 1 : ℕ) : ℤ) by push_cast; ring,
    zpow_natCast, pow_succ', Units.val_mul, Units.val_pow_eq_pow_val]
  ring

/-- At `A = 1` an edge weighs a power of `Z`, whatever its label. -/
theorem edgeWeight_one (s : ℤ) (a : ℕ) :
    edgeWeight (1 : Rˣ) Z s a = ((Z ^ (-(2 * s)) : Rˣ) : R) := by simp [edgeWeight]

section Field

open QHolonomicity

variable {K : Type*} [Field K] {A : Kˣ} (hA : ∀ k : ℤ, A ^ k = 1 → k = 0)
include hA

/-- The entry is the one of two `n`-dimensional modules with the framing factor taken away. -/
theorem colourWeight_eq_irreducibleEntry {n u l u' l' : ℕ} (hl : l < n) (hu' : u' < n)
    (h : l' + u' = l + u) (pos : Bool) :
    colourWeight A (A ^ (n : ℤ)) pos u l u' l' =
      ((A ^ ((if pos then -1 else 1 : ℤ) * ((n : ℤ) ^ 2 - 1)) : Kˣ) : K) *
        irreducibleEntry A pos ((n : ℤ) - 1) ((n : ℤ) - 1) l u ((l : ℤ) - l') := by
  rcases lt_or_ge l l' with hlt | hle
  · rw [colourWeight, if_neg (by omega), irreducibleEntry,
      cutOff_of_neg (fun j => raisingScalar A pos ^ j) (x := (l : ℤ) - l') (by omega)]
    simp
  obtain ⟨k, rfl⟩ : ∃ k, l = l' + k := ⟨l - l', by omega⟩
  obtain rfl : u' = u + k := by omega
  obtain ⟨m, rfl⟩ : ∃ m, n = l' + k + m + 1 := ⟨n - (l' + k) - 1, by omega⟩
  rw [colourWeight, if_pos ⟨hle, h⟩, Nat.add_sub_cancel_left,
    show ((l' + k + m + 1 : ℕ) : ℤ) - 1 = ((l' + k + m : ℕ) : ℤ) by push_cast; ring,
    show ((l' + k : ℕ) : ℤ) - l' = (k : ℤ) by push_cast; ring,
    irreducibleEntry_natCast A (N := l' + k + m) (M := l' + k + m) (by omega) (by omega)
      (by omega), Nat.add_sub_cancel, show l' + k + m - (l' + k) + k = m + k by omega,
    show l' + k + m - (l' + k) = m by omega]
  have hF := qFactorial_quantumUnit_ne_zero hA
  have hbin : qBinom (A ^ 2) (l' + k) k =
      qFactorial (quantumUnit A) (l' + k) * (qFactorial (quantumUnit A) l')⁻¹ *
        (qFactorial (quantumUnit A) k)⁻¹ := by
    have e := qBinom_mul_qFactorial (quantumUnit A) k l'
    rw [add_comm k l'] at e
    rw [← e]
    field_simp [hF k, hF l']
  have hprod : ∀ j, ∏ i ∈ range j,
      loweringFactor A (A ^ ((l' + k + m + 1 : ℕ) : ℤ)) pos (l' + k) i =
        raisingScalar A pos ^ j *
          (qFactorial (quantumUnit A) (m + j) * (qFactorial (quantumUnit A) m)⁻¹) := by
    intro j
    induction j with
    | zero => simp [mul_inv_cancel₀ (hF m)]
    | succ j ih =>
      have hfac : loweringFactor A (A ^ ((l' + k + m + 1 : ℕ) : ℤ)) pos (l' + k) j =
          raisingScalar A pos * qNat (quantumUnit A) (m + j + 1) := by
        have e := sub_inv_mul_qNat (quantumUnit A) (m + j + 1)
        have e' : ∀ z : ℤ, (A ^ ((l' + k + m + 1 : ℕ) : ℤ)) ^ z *
            A ^ (z * ((j : ℤ) - (l' + k : ℕ))) = A ^ (z * (m + j + 1 : ℕ)) := fun z => by
          rw [← zpow_mul, ← zpow_add]
          congr 1
          push_cast
          ring
        have q : ∀ z : ℤ, quantumUnit A ^ z = A ^ (2 * z) := fun z => by
          rw [zpow_mul]; rfl
        have e₂ := e' (-2)
        rw [neg_mul] at e₂
        rw [loweringFactor, e' 2, e₂, show (-2 : ℤ) * ((m + j + 1 : ℕ) : ℤ) =
          2 * -((m + j + 1 : ℕ) : ℤ) by ring, ← q, ← q, ← e]
        cases pos <;> simp [raisingScalar]; ring
      rw [prod_range_succ, ih, hfac, ← Nat.add_assoc, qFactorial_succ, pow_succ]
      ring
  rw [colourEntry, hprod, hbin, leadingUnit, ← zpow_mul, ← zpow_mul, ← zpow_add]
  have hexp : ((l' + k + m + 1 : ℕ) : ℤ) *
      ((if pos then -2 else 2 : ℤ) * (((l' + k : ℕ) : ℤ) + u + 1)) + entryShift pos (l' + k) u k =
        (if pos then -1 else 1 : ℤ) * (((l' + k + m + 1 : ℕ) : ℤ) ^ 2 - 1) +
          entryExponent pos (l' + k + m : ℕ) (l' + k + m : ℕ) (l' + k : ℕ) u k := by
    cases pos <;> simp [entryShift, entryExponent] <;> ring
  rw [hexp, zpow_add, Units.val_mul]
  ring

end Field

end Canon.MelvinMorton

end
