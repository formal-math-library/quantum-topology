import Canon.Lemmas.Comodule.Dual
import Canon.Lemmas.InvariantTheory.Comodule.Basic
import Mathlib.Tactic.Group

/-!
# Trivialised torsors as lattices

For an affine group with a normalised integral and a comatrix that generates its functions,
isomorphism classes of torsors on `Spec S` trivialised on `Spec K` are admissible lattices in
`Kⁿ`, naturally in `S → K`.

## Main definitions

* `HopfAlgebra.MatrixModel`: a normalised integral and a generating comatrix.
-/

noncomputable section

universe u

open TensorProduct Matrix RightComodule

namespace SatakePackage.HopfAlgebra

variable (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H]

/-- A normalised integral and a comatrix generating the functions on the group. -/
structure MatrixModel where
  /-- The size of the matrices. -/
  n : ℕ
  /-- The comatrix. -/
  c : Fin n → Fin n → H
  /-- It is a comatrix. -/
  isComatrix : FDComod.IsComatrix (k := k) c
  /-- Its entries generate. -/
  adjoin_eq_top : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤
  /-- The integral. -/
  μ : H →ₗ[k] k
  /-- It is normalised and invariant. -/
  isIntegral : IsNormalizedIntegral μ

end SatakePackage.HopfAlgebra
