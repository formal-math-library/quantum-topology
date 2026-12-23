import Canon.Lemmas.Comodule.ExternalTensor
import Canon.Lemmas.MainEquivalence.HighestParts.InverseMatrix
import Canon.MainEquivalence.MatrixAction
import Mathlib.RingTheory.HopfAlgebra.TensorProduct

/-!
# The general linear group

The functions on the general linear group are a Hopf algebra `C` with an invertible `n × n` matrix
`u`, the universal one: its comultiplication is that of matrices, and each invertible matrix with
entries in an algebra `A` comes from `u` by one map from `C` to `A`.  Pairs `(g, h)` of invertible
matrices act on all matrices by `x ↦ g x h⁻¹`.

## Main definitions

* `MainEquivalence.IsGeneralLinear u`: the affine group of `C` is the general linear group, with
  the universal matrix `u`.
* `MainEquivalence.IsGeneralLinear.coaction`: the action of pairs on matrices.
* `MainEquivalence.determinantRatio u`: the character `det g / det h` of pairs.
-/

noncomputable section

universe u

open FDComod HopfAlgebra SatakeTheory.DerivedFoundations TensorProduct

namespace MainEquivalence

variable {k C : Type u} [Field k] [CommRing C] [HopfAlgebra k C] {n : ℕ}

/-- The affine group `Spec C` is **the general linear group** with the universal matrix `u`. -/
structure IsGeneralLinear (u : Fin n → Fin n → C) : Prop where
  isComatrix : IsComatrix (k := k) u
  /-- The points of the group are the invertible matrices. -/
  existsUnique_map {A : Type u} [CommRing A] [Algebra k A] {g : Matrix (Fin n) (Fin n) A}
    (hg : IsUnit g) : ∃! f : C →ₐ[k] A, (Matrix.of u).map f = g

variable {u : Fin n → Fin n → C}

/-- The action of pairs `(g, h)` of invertible matrices on matrices, `x ↦ g x h⁻¹`. -/
def IsGeneralLinear.coaction (hu : IsGeneralLinear (k := k) u) :
    AffineCoaction k (C ⊗[k] C) (MvPolynomial (Fin n × Fin n) k) :=
  matrixCoaction (hu.isComatrix.map (i := includeLeftBialgHom k C C))
    (hu.isComatrix.map (i := includeRightBialgHom k C C))

variable (k u) in
/-- The character `det g / det h` of pairs `(g, h)` of invertible matrices. -/
def determinantRatio : C ⊗[k] C :=
  (Matrix.of u).det ⊗ₜ antipode k (Matrix.of u).det

end MainEquivalence

end
