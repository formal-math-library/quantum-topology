import Canon.Other.Proofs.DiagramAlgebra.CategorifiedQuantumGroup.DividedPower
import Canon.Other.Proofs.QuantumGroup.IdempotentedSl2

/-!
# The categorified quantum group of `sl₂`

The products of two divided powers that categorify the canonical basis of the idempotented quantum
group of `sl₂`.
-/

noncomputable section

namespace Canon

namespace CategorifiedQuantumGroup

open TwoPresentation

variable {k : Type*} [CommRing k] {P : KLRParameters (CartanDatum.typeA 1) k}

/-- The 1-morphism `E^(a) F^(b) 1_n` from `n` to `m = n + 2a - 2b`.


-/
def divEF (P : KLRParameters (CartanDatum.typeA 1) k) {n m : ℤ} (a b : ℕ)
    (h : n + 2 * a - 2 * b = m) : (presentation sl2RootDatum P).Completion n m :=
  Completion.hcomp
    (dividedPower sl2RootDatum P (.pos 0) a (lam := n - 2 * b) (mu := m) (by simp; omega))
    (dividedPower sl2RootDatum P (.neg 0) b (lam := n) (mu := n - 2 * b) (by simp; omega))

/-- The 1-morphism `F^(b) E^(a) 1_n` from `n` to `m = n + 2a - 2b`.


-/
def divFE (P : KLRParameters (CartanDatum.typeA 1) k) {n m : ℤ} (a b : ℕ)
    (h : n + 2 * a - 2 * b = m) : (presentation sl2RootDatum P).Completion n m :=
  Completion.hcomp
    (dividedPower sl2RootDatum P (.neg 0) b (lam := n + 2 * a) (mu := m) (by simp; omega))
    (dividedPower sl2RootDatum P (.pos 0) a (lam := n) (mu := n + 2 * a) (by simp; omega))

end CategorifiedQuantumGroup

end Canon
