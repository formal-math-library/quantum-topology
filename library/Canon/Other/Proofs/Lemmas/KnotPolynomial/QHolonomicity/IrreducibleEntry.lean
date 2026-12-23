import Canon.Other.Proofs.Lemmas.KnotPolynomial.QHolonomicity.FactorialGrowth
import Canon.Other.Proofs.Lemmas.QuantumGroup.QBinomial
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.ChebyshevQuantumInteger
import Canon.Other.Proofs.Knot.Diagram.Cable

/-!
# The entries of a crossing on two irreducible modules

On the basis `j` (number of lowerings from the top, weight `N - 2 j`) of the `N + 1`-dimensional
modules a crossing takes the states `a` of the upper and `b` of the lower strand to `a - k` and
`b + k`. Its entry, continued by zero to all integers, is a function of small q-growth of the five
integers `N M a b k`, and so is the sum over the states of a diagram of the products of its
entries, as a function of the highest weights on the components.
-/

noncomputable section

namespace Canon.QHolonomicity

variable {K : Type*} [Field K] (A : Kˣ) {ι : Type} [Fintype ι]

/-- The unit whose quantum integers occur in the entries: `A ^ 2`. -/
abbrev quantumUnit : Kˣ := A ^ 2

/-- The scalar `A² - A⁻²` of a positive crossing, and its negative for a negative one. -/
def raisingScalar (pos : Bool) : K :=
  if pos then (quantumUnit A : K) - ((quantumUnit A)⁻¹ : Kˣ)
  else ((quantumUnit A)⁻¹ : Kˣ) - (quantumUnit A : K)

/-- The power of `A` in an entry of a crossing: the diagonal before the raising in a positive
crossing and after it in a negative one. -/
def entryExponent (pos : Bool) (N M a b k : ℤ) : ℤ :=
  if pos then (N - 2 * a) * (M - 2 * b) + k * (k - 1)
  else -((N - 2 * (a - k)) * (M - 2 * (b + k))) - k * (k - 1)

/-- The entry from `(a, b)` to `(a - k, b + k)` of a crossing whose upper strand has highest weight
`N` and whose lower one has `M`. -/
def irreducibleEntry (pos : Bool) (N M a b k : ℤ) : K :=
  ((A ^ entryExponent pos N M a b k : Kˣ) : K) *
    cutOff (fun n => raisingScalar A pos ^ n) k *
    cutOff (fun n => (qFactorial (quantumUnit A) n)⁻¹) k *
    (cutOff (qFactorial (quantumUnit A)) a *
      cutOff (fun n => (qFactorial (quantumUnit A) n)⁻¹) (a - k)) *
    (cutOff (qFactorial (quantumUnit A)) (N - a + k) *
      cutOff (fun n => (qFactorial (quantumUnit A) n)⁻¹) (N - a)) *
    (cutOff 1 b * cutOff 1 (M - b - k))

theorem irreducibleEntry_natCast {pos : Bool} {N M a b k : ℕ} (hk : k ≤ a) (ha : a ≤ N)
    (hb : b + k ≤ M) :
    irreducibleEntry A pos N M a b k =
      ((A ^ entryExponent pos N M a b k : Kˣ) : K) * raisingScalar A pos ^ k *
        (qFactorial (quantumUnit A) k)⁻¹ *
        (qFactorial (quantumUnit A) a * (qFactorial (quantumUnit A) (a - k))⁻¹) *
        (qFactorial (quantumUnit A) (N - a + k) * (qFactorial (quantumUnit A) (N - a))⁻¹) := by
  rw [irreducibleEntry, show (a : ℤ) - k = (a - k : ℕ) by omega,
    show (N : ℤ) - a + k = (N - a + k : ℕ) by omega, show (N : ℤ) - a = (N - a : ℕ) by omega,
    show (M : ℤ) - b - k = (M - b - k : ℕ) by omega]
  simp only [cutOff_natCast, Pi.one_apply, mul_one]

theorem range_of_irreducibleEntry_ne_zero {pos : Bool} {N M a b k : ℤ}
    (h : irreducibleEntry A pos N M a b k ≠ 0) :
    0 ≤ k ∧ k ≤ a ∧ a ≤ N ∧ 0 ≤ b ∧ b + k ≤ M := by
  simp only [irreducibleEntry, ne_eq, mul_eq_zero, not_or] at h
  obtain ⟨⟨⟨⟨⟨-, hk⟩, -⟩, -, hak⟩, -, hNa⟩, hb, hMb⟩ := h
  have := nonneg_of_cutOff_ne_zero hk
  have := nonneg_of_cutOff_ne_zero hak
  have := nonneg_of_cutOff_ne_zero hNa
  have := nonneg_of_cutOff_ne_zero hb
  have := nonneg_of_cutOff_ne_zero hMb
  omega

variable {A} (hA : ∀ k : ℤ, A ^ k = 1 → k = 0)
include hA

theorem quantumUnit_sub_inv_ne_zero :
    (quantumUnit A : K) - ((quantumUnit A)⁻¹ : Kˣ) ≠ 0 :=
  sub_inv_ne_zero_of_eq_zpow hA (zpow_natCast A 2).symm two_ne_zero

theorem qFactorial_quantumUnit_ne_zero (n : ℕ) : qFactorial (quantumUnit A) n ≠ 0 :=
  qFactorial_ne_zero_of_eq_zpow hA (zpow_natCast A 2).symm two_ne_zero n

theorem isQBounded_cutOff_factorial :
    IsQBounded A fun x : Fin 1 → ℤ => cutOff (qFactorial (quantumUnit A)) (x 0) :=
  isQBounded_cutOff_qFactorial hA (zpow_natCast A 2).symm two_ne_zero

theorem isQBounded_cutOff_inv_factorial :
    IsQBounded A fun x : Fin 1 → ℤ =>
      cutOff (fun n => (qFactorial (quantumUnit A) n)⁻¹) (x 0) :=
  isQBounded_cutOff_inv_qFactorial hA (zpow_natCast A 2).symm two_ne_zero

/-- A power of `A` to the product of two affine forms has small growth. -/
theorem isQBounded_zpow_forms (e : ℤ) (l l' : (ι → ℤ) →+ ℤ) (v v' : ℤ) :
    IsQBounded A fun n : ι → ℤ => ((A ^ (e * (l n + v) * (l' n + v')) : Kˣ) : K) := by
  have h := (isQBounded_zpow_mul (t := A) e).comp_affine hA
    { toFun := fun n : ι → ℤ => ![l n, l' n]
      map_zero' := by ext i; fin_cases i <;> simp
      map_add' := fun n n' => by ext i; fin_cases i <;> simp } ![v, v']
  simpa using h

/-- The entries of a crossing are a function of small growth of the five integers. -/
theorem isQBounded_irreducibleEntry (pos : Bool) :
    IsQBounded A fun n : Fin 5 → ℤ =>
      irreducibleEntry A pos (n 0) (n 1) (n 2) (n 3) (n 4) := by
  let e : Fin 5 → (Fin 5 → ℤ) →+ ℤ := Pi.evalAddMonoidHom fun _ => ℤ
  have hexp : IsQBounded A fun n : Fin 5 → ℤ =>
      ((A ^ entryExponent pos (n 0) (n 1) (n 2) (n 3) (n 4) : Kˣ) : K) := by
    cases pos
    · have h := (isQBounded_zpow_forms hA (-1) (e 0 - 2 • (e 2 - e 4)) (e 1 - 2 • (e 3 + e 4))
        0 0).mul hA (isQBounded_zpow_forms hA (-1) (e 4) (e 4) 0 (-1))
      convert h using 2 with n
      simp only [Pi.mul_apply, ← Units.val_mul, ← zpow_add]
      congr 2
      simp only [e, entryExponent, Bool.false_eq_true, if_false, AddMonoidHom.sub_apply,
        AddMonoidHom.add_apply, AddMonoidHom.coe_smul, Pi.smul_apply, Pi.evalAddMonoidHom_apply,
        nsmul_eq_mul]
      push_cast
      ring
    · have h := (isQBounded_zpow_forms hA 1 (e 0 - 2 • e 2) (e 1 - 2 • e 3) 0 0).mul hA
        (isQBounded_zpow_forms hA 1 (e 4) (e 4) 0 (-1))
      convert h using 2 with n
      simp only [Pi.mul_apply, ← Units.val_mul, ← zpow_add]
      congr 2
      simp only [e, entryExponent, if_true, AddMonoidHom.sub_apply, AddMonoidHom.coe_smul,
        Pi.smul_apply, Pi.evalAddMonoidHom_apply, nsmul_eq_mul]
      push_cast
      ring
  have hlin : ∀ {f : ℕ → K}, IsQBounded A (fun x : Fin 1 → ℤ => cutOff f (x 0)) →
      ∀ l : (Fin 5 → ℤ) →+ ℤ, IsQBounded A fun n => cutOff f (l n) := fun hf l => by
    simpa using IsQBounded.comp_linearForm hA hf l 0
  have hinv := fun l => hlin (isQBounded_cutOff_inv_factorial hA) l
  have hfac := fun l => hlin (isQBounded_cutOff_factorial hA) l
  have hone := fun l => hlin (isQBounded_cutOff_one (A := A)) l
  exact ((((hexp.mul hA (hlin (isQBounded_cutOff_pow (raisingScalar A pos)) (e 4))).mul hA
    (hinv (e 4))).mul hA ((hfac (e 2)).mul hA (hinv (e 2 - e 4)))).mul hA
    ((hfac (e 0 - e 2 + e 4)).mul hA (hinv (e 0 - e 2)))).mul hA
    ((hone (e 3)).mul hA (hone (e 1 - e 3 - e 4)))

end Canon.QHolonomicity

end
