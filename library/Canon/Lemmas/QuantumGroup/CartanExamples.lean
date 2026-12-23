/-
Examples of Cartan data: symmetric matrices, the types `A`, `B₂`, `G₂` and affine `A₁`.
-/
import Canon.QuantumGroup.CartanDatum
import Mathlib.LinearAlgebra.Matrix.Cartan
import Mathlib.Tactic.FinCases

/-!
# Examples of Cartan data

Cartan data built on Mathlib's Cartan matrices (`CartanMatrix.A`, `CartanMatrix.B`,
`CartanMatrix.G₂`), for use in examples and tests:

* `CartanDatum.ofSymm`: a symmetric generalized Cartan matrix, with all symmetrizers `1`;
* `CartanDatum.typeA n`: type `A_n` on `Fin n`, the Cartan datum of `𝔰𝔩_(n+1)`;
* `CartanDatum.typeB2`, `CartanDatum.typeG2`: the two non-simply-laced data of rank two;
* `CartanDatum.affineA1`: the affine datum `A₁⁽¹⁾`, which is not of finite type.
-/

namespace QuantumGroup

namespace CartanDatum

/-- The Cartan datum of a symmetric generalized Cartan matrix, with all symmetrizers `1`. -/
def ofSymm {I : Type*} (A : Matrix I I ℤ) (hdiag : ∀ i, A i i = 2)
    (hnonpos : ∀ i j, i ≠ j → A i j ≤ 0) (hsymm : A.IsSymm) : CartanDatum I where
  cartan := A
  d _ := 1
  cartan_diag := hdiag
  cartan_nonpos := hnonpos
  d_pos _ := Nat.one_pos
  symm i j := by rw [hsymm.apply i j]

/-- The Cartan datum of type `A_n` (that of `𝔰𝔩_(n+1)`), on Mathlib's `CartanMatrix.A n`. -/
def typeA (n : ℕ) : CartanDatum (Fin n) :=
  ofSymm (CartanMatrix.A n) (fun i => congrFun (CartanMatrix.A_diag n) i)
    (CartanMatrix.A_apply_le_zero_of_ne n) (CartanMatrix.A_isSymm n)

/-- The Cartan datum of rank two with Cartan matrix `CartanMatrix.B 2`, rows `(2, -2)` and
`(-1, 2)`, and symmetrizers `(1, 2)`: the first simple root is short, the second long. With
`typeA 2` and `typeG2` these are the Cartan data of the simple Lie algebras of rank two
(`QuantumGroup.CartanDatum.isSimple_iff_of_le`). Among them it is the one in which the square length
of a long root is twice that of a short root (`QuantumGroup.CartanDatum.eq_typeB2_iff`).

See more: standard textbooks -/
def typeB2 : CartanDatum (Fin 2) where
  cartan := CartanMatrix.B 2
  d := ![1, 2]
  cartan_diag := CartanMatrix.B_diag 2
  cartan_nonpos := CartanMatrix.B_off_diag_nonpos 2
  d_pos := by decide
  symm := by decide

/-- The Cartan datum of rank two with Cartan matrix `CartanMatrix.G₂`, rows `(2, -3)` and
`(-1, 2)`, and symmetrizers `(1, 3)`: the first simple root is short, the second long. With
`typeA 2` and `typeB2` these are the Cartan data of the simple Lie algebras of rank two
(`QuantumGroup.CartanDatum.isSimple_iff_of_le`). Among them it is the one in which the square length
of a long root is three times that of a short root (`QuantumGroup.CartanDatum.eq_typeG2_iff`).

See more: standard textbooks -/
def typeG2 : CartanDatum (Fin 2) where
  cartan := CartanMatrix.G₂
  d := ![1, 3]
  cartan_diag := CartanMatrix.G₂_diag
  cartan_nonpos := CartanMatrix.G₂_off_diag_nonpos
  d_pos := by decide
  symm := by decide

/-- The affine Cartan datum `A₁⁽¹⁾`, with Cartan matrix of rows `(2, -2)` and `(-2, 2)`; its
Cartan matrix is singular, so it is not of finite type. -/
def affineA1 : CartanDatum (Fin 2) :=
  ofSymm !![2, -2; -2, 2] (by decide)
    (fun i j h => by fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | decide)
    (by decide)

end CartanDatum

end QuantumGroup
