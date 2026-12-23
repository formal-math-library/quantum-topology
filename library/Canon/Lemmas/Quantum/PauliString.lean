import Canon.Quantum.Pauli
import Canon.Quantum.PauliString
import Mathlib.Algebra.Module.ZMod
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Strings of Pauli operators

For a bit pattern `a : ι → ZMod 2` the operators `pauliXString a` and `pauliZString a` are the
products of the Pauli operators `σˣ`, respectively `σᶻ`, over the qubits `i` with `a i = 1`. Their
closed formulas turn all their relations into statements about functions on bit strings: products
of strings of the same kind add the patterns, the two kinds commute up to the sign given by the
mod 2 dot product of the patterns, and both are Hermitian and preserve the norm.

The Pauli operators `σˣ` and `σᶻ` on one qubit of a register are the strings of the bit pattern
with a single `1`, at that qubit, so products of single-qubit operators of one kind are strings.
-/

namespace Quantum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- In a vector space over `ZMod 2`, `x = y + a` if and only if `y = x + a`. -/
theorem eq_add_iff_eq_add {x y a : ι → ZMod 2} : x = y + a ↔ y = x + a := by
  constructor
  · rintro rfl
    rw [add_assoc, ZModModule.add_self, add_zero]
  · rintro rfl
    rw [add_assoc, ZModModule.add_self, add_zero]

/-- The value of `pauliXString a ψ` at the bit string `x` is the value of `ψ` at `x + a`. -/
theorem pauliXString_apply (a : ι → ZMod 2) (ψ : EuclideanSpace ℂ (ι → ZMod 2))
    (x : ι → ZMod 2) : (pauliXString a ψ).ofLp x = ψ.ofLp (x + a) := by
  simp only [pauliXString, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [Finset.sum_eq_single (x + a)]
  · simp [add_assoc, ZModModule.add_self]
  · intro y _ hy
    rw [if_neg, zero_mul]
    intro h
    exact hy (eq_add_iff_eq_add.mp h)
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The value of `pauliZString b ψ` at the bit string `x` is the value of `ψ` at `x`, times the
sign given by the mod 2 dot product of `b` and `x`. -/
theorem pauliZString_apply (b : ι → ZMod 2) (ψ : EuclideanSpace ℂ (ι → ZMod 2))
    (x : ι → ZMod 2) :
    (pauliZString b ψ).ofLp x = (if b ⬝ᵥ x = 0 then 1 else -1) * ψ.ofLp x := by
  simp only [pauliZString, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal]

/-- `pauliXString a` sends the basis vector of the bit string `x` to that of `x + a`. -/
theorem pauliXString_apply_single (a x : ι → ZMod 2) (c : ℂ) :
    pauliXString a (EuclideanSpace.single x c) = EuclideanSpace.single (x + a) c := by
  ext y
  rw [pauliXString_apply]
  simp only [PiLp.single_apply]
  exact if_congr (eq_comm.trans eq_add_iff_eq_add) rfl rfl

/-- `pauliZString b` multiplies the basis vector of the bit string `x` by the sign given by the
mod 2 dot product of `b` and `x`. -/
theorem pauliZString_apply_single (b x : ι → ZMod 2) (c : ℂ) :
    pauliZString b (EuclideanSpace.single x c) =
      (if b ⬝ᵥ x = 0 then 1 else -1 : ℂ) • EuclideanSpace.single x c := by
  ext y
  rw [pauliZString_apply]
  simp only [PiLp.single_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases h : y = x
  · rw [h]
  · simp [h]

/-- The `x`-string of a sum of bit patterns is the product of their `x`-strings. -/
theorem pauliXString_mul (a a' : ι → ZMod 2) :
    pauliXString a * pauliXString a' = pauliXString (a + a') := by
  ext ψ x
  simp only [mul_apply_eq_comp, pauliXString_apply]
  rw [add_assoc]

/-- The `z`-string of a sum of bit patterns is the product of their `z`-strings. -/
theorem pauliZString_mul (b b' : ι → ZMod 2) :
    pauliZString b * pauliZString b' = pauliZString (b + b') := by
  ext ψ x
  simp only [mul_apply_eq_comp, pauliZString_apply, add_dotProduct]
  rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (b ⬝ᵥ x) with h | h <;>
    rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (b' ⬝ᵥ x) with h' | h' <;>
    simp [h, h', (by decide : (1 : ZMod 2) + 1 = 0)]

/-- The `x`-string of the zero bit pattern is the identity. -/
theorem pauliXString_zero : pauliXString (0 : ι → ZMod 2) = 1 := by
  ext ψ x
  simp [pauliXString_apply]

/-- The `z`-string of the zero bit pattern is the identity. -/
theorem pauliZString_zero : pauliZString (0 : ι → ZMod 2) = 1 := by
  ext ψ x
  simp [pauliZString_apply]

/-- An `x`-string squares to the identity. -/
theorem pauliXString_mul_self (a : ι → ZMod 2) : pauliXString a * pauliXString a = 1 := by
  rw [pauliXString_mul, ZModModule.add_self, pauliXString_zero]

/-- A `z`-string squares to the identity. -/
theorem pauliZString_mul_self (b : ι → ZMod 2) : pauliZString b * pauliZString b = 1 := by
  rw [pauliZString_mul, ZModModule.add_self, pauliZString_zero]

/-- Two `x`-strings commute. -/
theorem commute_pauliXString (a a' : ι → ZMod 2) :
    Commute (pauliXString a) (pauliXString a') := by
  rw [Commute, SemiconjBy, pauliXString_mul, pauliXString_mul, add_comm]

/-- Two `z`-strings commute. -/
theorem commute_pauliZString (b b' : ι → ZMod 2) :
    Commute (pauliZString b) (pauliZString b') := by
  rw [Commute, SemiconjBy, pauliZString_mul, pauliZString_mul, add_comm]

/-- An `x`-string and a `z`-string commute up to the sign given by the mod 2 dot product of their
bit patterns. -/
theorem pauliXString_mul_pauliZString (a b : ι → ZMod 2) :
    pauliXString a * pauliZString b =
      (if a ⬝ᵥ b = 0 then 1 else -1 : ℂ) • (pauliZString b * pauliXString a) := by
  ext ψ x
  simp only [mul_apply_eq_comp, smul_apply, PiLp.smul_apply,
    smul_eq_mul, pauliXString_apply, pauliZString_apply, dotProduct_add, dotProduct_comm b a]
  rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (b ⬝ᵥ x) with h | h <;>
    rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (a ⬝ᵥ b) with h' | h' <;>
    simp [h, h', (by decide : (1 : ZMod 2) + 1 = 0)]

/-- A `z`-string and an `x`-string commute up to the sign given by the mod 2 dot product of their
bit patterns. -/
theorem pauliZString_mul_pauliXString (b a : ι → ZMod 2) :
    pauliZString b * pauliXString a =
      (if b ⬝ᵥ a = 0 then 1 else -1 : ℂ) • (pauliXString a * pauliZString b) := by
  rw [pauliXString_mul_pauliZString, dotProduct_comm b a]
  ext ψ x
  split_ifs <;> simp

/-- An `x`-string and a `z`-string commute when the mod 2 dot product of their bit patterns
vanishes. -/
theorem commute_pauliXString_pauliZString {a b : ι → ZMod 2} (h : a ⬝ᵥ b = 0) :
    Commute (pauliXString a) (pauliZString b) := by
  rw [Commute, SemiconjBy, pauliXString_mul_pauliZString, if_pos h, one_smul]

/-- An `x`-string and a `z`-string anticommute when the mod 2 dot product of their bit patterns
does not vanish. -/
theorem pauliXString_mul_pauliZString_of_ne {a b : ι → ZMod 2} (h : a ⬝ᵥ b ≠ 0) :
    pauliXString a * pauliZString b = -(pauliZString b * pauliXString a) := by
  rw [pauliXString_mul_pauliZString, if_neg h]
  ext ψ x
  simp

/-- The product of a `z`-string and an `x`-string is not zero. -/
theorem pauliZString_mul_pauliXString_ne_zero (a b : ι → ZMod 2) :
    pauliZString b * pauliXString a ≠ 0 := by
  intro h
  have h1 : (pauliZString b * pauliXString a) * (pauliXString a * pauliZString b) = 1 := by
    rw [mul_assoc, ← mul_assoc (pauliXString a), pauliXString_mul_self, one_mul,
      pauliZString_mul_self]
  rw [h, zero_mul] at h1
  have h2 := congrArg (fun O : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2) =>
    (O (EuclideanSpace.single 0 1)).ofLp 0) h1
  simp at h2

/-- An `x`-string and a `z`-string commute if and only if the mod 2 dot product of their bit
patterns vanishes. -/
theorem commute_pauliXString_pauliZString_iff (a b : ι → ZMod 2) :
    Commute (pauliXString a) (pauliZString b) ↔ a ⬝ᵥ b = 0 := by
  refine ⟨fun hc => ?_, commute_pauliXString_pauliZString⟩
  by_contra h
  have h1 : pauliXString a * pauliZString b = pauliZString b * pauliXString a := hc
  rw [pauliXString_mul_pauliZString_of_ne h] at h1
  refine pauliZString_mul_pauliXString_ne_zero a b ?_
  ext ψ x
  have h2 := congrArg (fun O : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2) =>
    (O ψ).ofLp x) h1
  simp only [neg_apply, PiLp.neg_apply] at h2
  have h3 : (2 : ℂ) * ((pauliZString b * pauliXString a) ψ).ofLp x = 0 := by
    linear_combination (-1 : ℂ) * h2
  simpa using h3

/-- An `x`-string is Hermitian. -/
theorem star_pauliXString (a : ι → ZMod 2) : star (pauliXString a) = pauliXString a := by
  rw [pauliXString, ← map_star]
  congr 1
  ext x y
  simp only [Matrix.star_apply, Matrix.of_apply]
  rw [if_congr (eq_add_iff_eq_add (x := y) (y := x) (a := a)) rfl rfl]
  split_ifs <;> simp

/-- A `z`-string is Hermitian. -/
theorem star_pauliZString (b : ι → ZMod 2) : star (pauliZString b) = pauliZString b := by
  rw [pauliZString, ← map_star]
  congr 1
  ext x y
  simp only [Matrix.star_apply, Matrix.diagonal_apply]
  by_cases h : x = y
  · subst h
    simp only [if_true]
    split_ifs <;> simp
  · rw [if_neg h, if_neg (Ne.symm h), star_zero]

/-- An `x`-string preserves the norm. -/
theorem norm_pauliXString_apply (a : ι → ZMod 2) (ψ : EuclideanSpace ℂ (ι → ZMod 2)) :
    ‖pauliXString a ψ‖ = ‖ψ‖ := by
  have h : ‖pauliXString a ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [pauliXString_apply]
    exact Fintype.sum_equiv (Equiv.addRight a) _ _ fun x => rfl
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- A `z`-string preserves the norm. -/
theorem norm_pauliZString_apply (b : ι → ZMod 2) (ψ : EuclideanSpace ℂ (ι → ZMod 2)) :
    ‖pauliZString b ψ‖ = ‖ψ‖ := by
  have h : ‖pauliZString b ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [pauliZString_apply]
    split_ifs <;> simp
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- `pauliXString a` fixes `ψ` if and only if `ψ` is invariant under translation by `a`. -/
theorem pauliXString_apply_eq_self_iff (a : ι → ZMod 2) (ψ : EuclideanSpace ℂ (ι → ZMod 2)) :
    pauliXString a ψ = ψ ↔ ∀ x, ψ.ofLp (x + a) = ψ.ofLp x := by
  constructor
  · intro h x
    rw [← pauliXString_apply, h]
  · intro h
    ext x
    rw [pauliXString_apply, h]

/-- `pauliZString b` fixes `ψ` if and only if `ψ` vanishes at the bit strings whose mod 2 dot
product with `b` is not zero. -/
theorem pauliZString_apply_eq_self_iff (b : ι → ZMod 2) (ψ : EuclideanSpace ℂ (ι → ZMod 2)) :
    pauliZString b ψ = ψ ↔ ∀ x, b ⬝ᵥ x ≠ 0 → ψ.ofLp x = 0 := by
  constructor
  · intro h x hx
    have h1 := pauliZString_apply b ψ x
    rw [h, if_neg hx] at h1
    have h2 : (2 : ℂ) * ψ.ofLp x = 0 := by linear_combination h1
    simpa using h2
  · intro h
    ext x
    rw [pauliZString_apply]
    by_cases hx : b ⬝ᵥ x = 0
    · rw [if_pos hx, one_mul]
    · rw [if_neg hx, h x hx, mul_zero]

/-- Distinct bit patterns have distinct `x`-strings. -/
theorem pauliXString_injective :
    Function.Injective (pauliXString : (ι → ZMod 2) → _) := by
  intro a a' h
  have h1 := congrArg (fun O : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2) =>
    (O (EuclideanSpace.single 0 1)).ofLp a) h
  simp only [pauliXString_apply_single, zero_add, PiLp.single_apply, if_true] at h1
  by_contra hne
  rw [if_neg hne] at h1
  exact one_ne_zero h1

/-! ### Single-qubit Pauli operators as strings -/

/-- The Pauli operator `σˣ` at `e` is the `x`-string of the bit pattern with a single `1`, at
`e`. -/
theorem pauliX_eq_pauliXString (e : ι) : pauliX e = pauliXString (Pi.single e 1) :=
  rfl

/-- The Pauli operator `σᶻ` at `e` is the `z`-string of the bit pattern with a single `1`, at
`e`. -/
theorem pauliZ_eq_pauliZString (e : ι) : pauliZ e = pauliZString (Pi.single e 1) := by
  have h : ∀ x : ι → ZMod 2, (Pi.single e 1 : ι → ZMod 2) ⬝ᵥ x = x e := fun x =>
    (single_dotProduct x 1 e).trans (one_mul _)
  simp only [pauliZ, pauliZString, h]

end Quantum
