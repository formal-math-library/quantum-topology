/-
Transport of orientations along a linear equivalence of finite-dimensional spaces.
-/
import Mathlib.LinearAlgebra.Orientation
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Transport of orientations along a linear equivalence

An orientation of a finite-dimensional space `V` is Mathlib's `Orientation R V (Fin (finrank R V))`.
A linear equivalence `e : V ≃ₗ[R] W` carries orientations of `V` to orientations of `W`; since
`Fin (finrank R V)` and `Fin (finrank R W)` are different types, the index set has to be renamed
along the equality of dimensions.

## Main definitions

* `Orientation.congr e`: the bijection between orientations of `V` and of `W` induced by `e`.
-/

open Module

noncomputable section

namespace Orientation

variable {R : Type*} [CommRing R] [PartialOrder R] [IsStrictOrderedRing R]
  {V W : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- The bijection between orientations of `V` and orientations of `W` induced by a linear
equivalence `e : V ≃ₗ[R] W`: push forward along `e` (Mathlib's `Orientation.map`), then rename
the indices `Fin (finrank R V)` as `Fin (finrank R W)`, the two dimensions being equal. A basis
`b` of `V` with orientation `o` is carried to the basis `e ∘ b` of `W`, with orientation
`Orientation.congr e o`. -/
def congr (e : V ≃ₗ[R] W) :
    Orientation R V (Fin (finrank R V)) ≃ Orientation R W (Fin (finrank R W)) :=
  (Orientation.map (Fin (finrank R V)) e).trans
    (Orientation.reindex R W (finCongr e.finrank_eq))

end Orientation
