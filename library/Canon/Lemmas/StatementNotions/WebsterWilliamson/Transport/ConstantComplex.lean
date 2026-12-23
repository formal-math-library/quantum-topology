import Canon.Lemmas.StatementNotions.WebsterWilliamson.ConstantIsogenies
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.SystemAbelian
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.Constant

/-!
# Constant Weil sheaves on the stack of a closed braid

## Main result

* `WebsterWilliamson.Weil.pow_smul_id_constantSystem_ne_zero`: no power of `ℓ` kills the constant
  `ℓ`-adic sheaf of rank one.
-/

open CategoryTheory StatementNotions.WebsterWilliamson

namespace WebsterWilliamson

open QuotientStack

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F]

namespace Weil

variable {ℓ : ℕ} [Fact ℓ.Prime] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}
  [FiniteDimensional ℚ_[ℓ] E] (u : (IntegerRing E)ˣ)

/-- No power of `ℓ` kills the constant `ℓ`-adic sheaf of rank one. -/
theorem pow_smul_id_constantSystem_ne_zero [Algebra.IsAlgebraic k F] (m : ℕ) :
    ℓ ^ m • 𝟙 (constantSystem (braidStack w k) F (scalarAut (adicQuotients ℓ (IntegerRing E)) u)) ≠
      0 := fun h ↦ by
  let e := toSystemConstantIso (S := braidStack w k) (F := F) (scalarAut (adicQuotients ℓ
    (IntegerRing E)) u)
  have h₀ : braidStack.letter w k '' (∅ : Finset (Fin w.length)) = ∅ := by simp
  have := pow_smul_id_locallyConstantSheaf_ne_zero (k := k) (F := F) (ℓ := ℓ) u
    (∅ : Finset (Fin w.length)) m
  rw [h₀] at this
  exact this ((toSystem _ F _).map_injective (by simpa using congr(e.hom ≫ $h ≫ e.inv)))

end Weil

end WebsterWilliamson
