import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.List.GetD
import Mathlib.FieldTheory.Finite.Basic

/-!
# Integer polynomials given by lists of coefficients

The certificates of the number theory of small index give integer polynomials by their lists of
coefficients, the constant one first. This file holds the operations on such lists that the
checks use, evaluation modulo a natural number and primality by trial division, with what each
computes.

## Main definitions

* `SmallIndexSubfactors.coeffPoly l`: the polynomial with the coefficient list `l`.
* `SmallIndexSubfactors.evalMod p a l`, `SmallIndexSubfactors.evalDerivMod p a l`: the values at
  `a` modulo `p` of the polynomial and of its derivative.
* `SmallIndexSubfactors.addCoeffs`, `SmallIndexSubfactors.mulCoeffs`: sum and product.
* `SmallIndexSubfactors.primeCheck p`: primality by trial division.
-/

open Polynomial

namespace SmallIndexSubfactors

/-- The polynomial whose coefficients are the entries of a list, the constant one first. -/
noncomputable def coeffPoly : List ℤ → ℤ[X]
  | [] => 0
  | c :: l => C c + X * coeffPoly l

/-- The value at `a`, reduced modulo `p`, of the polynomial with coefficient list `l`. -/
def evalMod (p : ℕ) (a : ℤ) : List ℤ → ℤ
  | [] => 0
  | c :: l => (c + a * evalMod p a l) % p

/-- The value at `a`, reduced modulo `p`, of the derivative of the polynomial with coefficient
list `l`. -/
def evalDerivMod (p : ℕ) (a : ℤ) : List ℤ → ℤ
  | [] => 0
  | _ :: l => (evalMod p a l + a * evalDerivMod p a l) % p

/-- The coefficient list of a sum. -/
def addCoeffs : List ℤ → List ℤ → List ℤ
  | [], l => l
  | c :: l, [] => c :: l
  | c :: l, d :: m => (c + d) :: addCoeffs l m

/-- The coefficient list of a product. -/
def mulCoeffs : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | c :: l, m => addCoeffs (m.map (c * ·)) (0 :: mulCoeffs l m)

/-- The coefficient list of a composition. -/
def compCoeffs : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | c :: l, g => addCoeffs [c] (mulCoeffs g (compCoeffs l g))

/-- Primality by trial division. -/
def primeCheck (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range p).all fun k => decide (k < 2) || p % k != 0

/-- A successful primality test. -/
theorem prime_of_primeCheck {p : ℕ} (h : primeCheck p = true) : p.Prime := by
  simp only [primeCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  refine Nat.prime_def_lt'.2 ⟨h.1, fun k hk hkp hd => ?_⟩
  rcases h.2 k hkp with h' | h'
  · omega
  · exact h' (Nat.mod_eq_zero_of_dvd hd)

/-- The polynomial of a scaled list. -/
theorem coeffPoly_map_mul (c : ℤ) : ∀ l, coeffPoly (l.map (c * ·)) = C c * coeffPoly l
  | [] => by simp [coeffPoly]
  | d :: l => by simp [coeffPoly, coeffPoly_map_mul c l]; ring

/-- The polynomial of a sum of lists. -/
theorem coeffPoly_addCoeffs : ∀ l m, coeffPoly (addCoeffs l m) = coeffPoly l + coeffPoly m
  | [], m => by simp [addCoeffs, coeffPoly]
  | c :: l, [] => by simp [addCoeffs, coeffPoly]
  | c :: l, d :: m => by simp [addCoeffs, coeffPoly, coeffPoly_addCoeffs l m]; ring

/-- The polynomial of a product of lists. -/
theorem coeffPoly_mulCoeffs : ∀ l m, coeffPoly (mulCoeffs l m) = coeffPoly l * coeffPoly m
  | [], m => by simp [mulCoeffs, coeffPoly]
  | c :: l, m => by
    simp [mulCoeffs, coeffPoly, coeffPoly_addCoeffs, coeffPoly_map_mul, coeffPoly_mulCoeffs l m]
    ring

/-- The polynomial of a negated list. -/
theorem coeffPoly_map_neg : ∀ l : List ℤ, coeffPoly (l.map Neg.neg) = -coeffPoly l
  | [] => by simp [coeffPoly]
  | d :: l => by simp [coeffPoly, coeffPoly_map_neg l]; ring

/-- The value of a composition. -/
theorem aeval_coeffPoly_compCoeffs {R : Type*} [CommRing R] (α : R) (g : List ℤ) : ∀ l,
    aeval α (coeffPoly (compCoeffs l g)) = aeval (aeval α (coeffPoly g)) (coeffPoly l)
  | [] => by simp [compCoeffs, coeffPoly]
  | c :: l => by
    simp [compCoeffs, coeffPoly, coeffPoly_addCoeffs, coeffPoly_mulCoeffs,
      aeval_coeffPoly_compCoeffs α g l]

/-- A list ending in `1` gives a monic polynomial, of degree one less than its length. -/
theorem monic_coeffPoly : ∀ l : List ℤ, l.getLast? = some 1 →
    (coeffPoly l).Monic ∧ (coeffPoly l).natDegree + 1 = l.length
  | [], h => by simp at h
  | [c], h => by
    obtain rfl : c = 1 := by simpa using h
    simp [coeffPoly]
  | c :: d :: l, h => by
    obtain ⟨hm, hd⟩ := monic_coeffPoly (d :: l) (by simpa [List.getLast?_cons_cons] using h)
    have hX : (X * coeffPoly (d :: l)).natDegree = (coeffPoly (d :: l)).natDegree + 1 := by
      rw [monic_X.natDegree_mul hm, natDegree_X, add_comm]
    have hlt : (C c).degree < (X * coeffPoly (d :: l)).degree := by
      rw [degree_eq_natDegree (monic_X.mul hm).ne_zero, hX]
      exact lt_of_le_of_lt degree_C_le (WithBot.coe_lt_coe.2 (Nat.succ_pos _))
    refine ⟨(monic_X.mul hm).add_of_right hlt, ?_⟩
    change (C c + X * coeffPoly (d :: l)).natDegree + 1 = _
    rw [natDegree_eq_of_degree_eq (degree_add_eq_right_of_degree_lt hlt), hX, hd]
    rfl

/-- The coefficients of the polynomial of a list. -/
theorem coeff_coeffPoly : ∀ (l : List ℤ) (k : ℕ), (coeffPoly l).coeff k = l.getD k 0
  | [], k => by simp [coeffPoly]
  | c :: l, 0 => by simp [coeffPoly]
  | c :: l, k + 1 => by
    rw [coeffPoly, coeff_add, coeff_C_succ, coeff_X_mul, zero_add, coeff_coeffPoly l k]
    rfl

/-- The polynomial of a list has no coefficients beyond the list. -/
theorem natDegree_coeffPoly_le (l : List ℤ) : (coeffPoly l).natDegree ≤ l.length - 1 :=
  natDegree_le_iff_coeff_eq_zero.2 fun m hm => by
    rw [coeff_coeffPoly]
    exact List.getD_eq_default _ _ (by omega)

variable {p : ℕ}

/-- `evalMod` computes the value modulo `p`. -/
theorem intCast_evalMod (a : ℤ) : ∀ l,
    ((evalMod p a l : ℤ) : ZMod p) = aeval (a : ZMod p) (coeffPoly l)
  | [] => by simp [evalMod, coeffPoly]
  | c :: l => by simp [evalMod, coeffPoly, ZMod.intCast_mod, intCast_evalMod a l]

/-- `evalDerivMod` computes the value of the derivative modulo `p`. -/
theorem intCast_evalDerivMod (a : ℤ) : ∀ l,
    ((evalDerivMod p a l : ℤ) : ZMod p) = aeval (a : ZMod p) (derivative (coeffPoly l))
  | [] => by simp [evalDerivMod, coeffPoly]
  | c :: l => by
    simp [evalDerivMod, coeffPoly, ZMod.intCast_mod, intCast_evalMod, intCast_evalDerivMod a l]

end SmallIndexSubfactors
