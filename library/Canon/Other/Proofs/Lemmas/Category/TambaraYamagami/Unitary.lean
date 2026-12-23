import Canon.Other.Proofs.Category.TambaraYamagami.Category
import Canon.Other.Proofs.Lemmas.Category.FusionSymbols.Unitary

/-!
# Unitarity of Tambara–Yamagami symbols

Over the complex numbers the values of the bicharacter of a finite group have modulus one, so the
symbols of a datum with real sign are unitary.
-/

open ComplexConjugate

namespace Canon.TambaraYamagamiDatum

universe u

variable {A : Type u} [Group A] [Fintype A] (D : TambaraYamagamiDatum ℂ A)

/-- Complex conjugation inverts the values of the bicharacter. -/
theorem conj_chi (a b : A) : conj (D.chi a b : ℂ) = (D.chi a b : ℂ)⁻¹ := by
  have hp : (D.chi a b : ℂ) ^ orderOf a = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← MonoidHom.pow_apply, ← map_pow, pow_orderOf_eq_one, map_one,
      MonoidHom.one_apply, Units.val_one]
  exact (Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one hp (orderOf_pos a).ne')).symm

/-- The inverse matrices of the symbols of a datum with real sign are the conjugate transposes. -/
theorem finv_eq_conj (hτ : conj D.tau = D.tau) {x y z w p q : Option A}
    (hp : p ∈ D.fusionSymbols.fusion x y) (hw : w ∈ D.fusionSymbols.fusion p z)
    (hq : q ∈ D.fusionSymbols.fusion y z) (hwq : w ∈ D.fusionSymbols.fusion x q) :
    D.fusionSymbols.Finv x y z w q p = conj (D.fusionSymbols.F x y z w p q) := by
  classical
  refine D.fusionSymbols.Finv_eq_conj_of_orthonormal (fun x y z w p p' hp hw hp' hw' => ?_) hp hw
    hq hwq
  refine Eq.trans (Finset.sum_congr rfl fun q hq => ?_)
    ((D.symbols_mul_symbolsInv x y z w p p' hp hw hp' hw').trans ?_)
  · change D.symbols x y z w p q * conj (D.symbols x y z w p' q) =
      D.symbols x y z w p q * D.symbolsInv x y z w q p'
    by_cases hwq : w ∈ fusion x q
    · congr 1
      change q ∈ fusion y z at hq
      change p' ∈ fusion x y at hp'
      change w ∈ fusion p' z at hw'
      rcases x with _ | x <;> rcases y with _ | y <;> rcases z with _ | z <;>
        rcases w with _ | w <;> rcases q with _ | q <;> rcases p' with _ | p' <;>
        simp_all [fusion, symbols, symbolsInv, mul_assoc, D.conj_chi, D.chi_symm]
    · rw [D.symbols_eq_zero x y z w p q fun e => hwq e.2.2.2, zero_mul, zero_mul]
  · congr

end Canon.TambaraYamagamiDatum
