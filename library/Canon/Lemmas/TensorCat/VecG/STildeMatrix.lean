/-
Graded vector spaces with the braiding of an abelian 3-cocycle: the matrix `S̃`.
-/
import Canon.Lemmas.AbelianCocycle.PairingMatrix
import Canon.Lemmas.TensorCat.VecG.STilde
import Canon.Lemmas.TensorCat.VecG.Simples
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The matrix `S̃` of graded vector spaces

For a finite abelian group `G` and an abelian 3-cocycle `(ω, c)` with values in the units of an
algebraically closed field `k`, the classes of simple objects of the braided fusion category
`Vec_G` are the elements of `G`, and the matrix `S̃` is the matrix of the double braiding
scalars `c(g,h) c(h,g)`.

* `TensorCat.VecG.sTildeMatrix_mk_single`: the entry at the classes of the one-dimensional
  objects of degrees `g` and `h` is `c(g,h) c(h,g)`.
* `TensorCat.VecG.sTildeMatrix_eq_submatrix`: the matrix `S̃` is the matrix of the pairing
  `(g, h) ↦ c(g,h) c(h,g)`, indexed by the classes.
* `TensorCat.VecG.isUnit_sTildeMatrix_iff`, `TensorCat.VecG.nondegenerate_sTildeMatrix_iff`: the
  matrix `S̃` is invertible, and non-degenerate, exactly when no element of `G` other than the
  identity has trivial double braiding scalar with every element.
* `TensorCat.VecG.isUnit_sTildeMatrix_semion`: the matrix `S̃` of the semion category is
  invertible.
* `TensorCat.VecG.not_isUnit_sTildeMatrix_one`: for the trivial abelian 3-cocycle on a
  non-trivial group the matrix `S̃` is not invertible.
-/

universe u v

open CategoryTheory MonoidalCategory groupCohomology

namespace TensorCat

namespace VecG

variable {k : Type u} [Field k] [IsAlgClosed k] {G : Type v} [CommGroup G] [Finite G]
  (ζ : mulAbelianCocycles₃ G kˣ)

/-- The matrix `S̃` of graded vector spaces with the braiding of an abelian 3-cocycle
`(ω, c)`: the entry at the classes of the one-dimensional objects of degrees `g` and `h` is the
double braiding scalar `c(g,h) c(h,g)`. -/
theorem sTildeMatrix_mk_single (g h : G) :
    sTildeMatrix k (VecG k (mulAbelianCocycles₃.toCocycle ζ))
        (SimpleClass.mk (single k (mulAbelianCocycles₃.toCocycle ζ) g))
        (SimpleClass.mk (single k (mulAbelianCocycles₃.toCocycle ζ) h)) =
      (ζ.1.2 g h : k) * (ζ.1.2 h g : k) := by
  obtain ⟨eg⟩ := SimpleClass.nonempty_out_mk_iso (single k (mulAbelianCocycles₃.toCocycle ζ) g)
  obtain ⟨eh⟩ := SimpleClass.nonempty_out_mk_iso (single k (mulAbelianCocycles₃.toCocycle ζ) h)
  have hne : Nonempty ((SimpleClass.mk (single k (mulAbelianCocycles₃.toCocycle ζ) g)).out ≅
        (((SimpleClass.mk (single k (mulAbelianCocycles₃.toCocycle ζ) g)).outᘁ :
          VecG k (mulAbelianCocycles₃.toCocycle ζ))ᘁ)) ∧
      Nonempty ((SimpleClass.mk (single k (mulAbelianCocycles₃.toCocycle ζ) h)).out ≅
        (((SimpleClass.mk (single k (mulAbelianCocycles₃.toCocycle ζ) h)).outᘁ :
          VecG k (mulAbelianCocycles₃.toCocycle ζ))ᘁ)) :=
    ⟨⟨asIso (drinfeldMorphism _)⟩, ⟨asIso (drinfeldMorphism _)⟩⟩
  unfold sTildeMatrix
  rw [dif_pos hne]
  exact sTildeOf_eq ζ eg eh _ _

/-- The matrix `S̃` of graded vector spaces is the matrix of the pairing
`(g, h) ↦ c(g,h) c(h,g)`, indexed by the classes of simple objects through the bijection of
`G` with them. -/
theorem sTildeMatrix_eq_submatrix :
    sTildeMatrix k (VecG k (mulAbelianCocycles₃.toCocycle ζ)) =
      (PairingMatrix.matrix (k := k) fun g h : G => ζ.1.2 g h * ζ.1.2 h g).submatrix
        (simpleClassEquiv k (mulAbelianCocycles₃.toCocycle ζ)).symm
        (simpleClassEquiv k (mulAbelianCocycles₃.toCocycle ζ)).symm := by
  ext a b
  obtain ⟨g, rfl⟩ := (simpleClassEquiv k (mulAbelianCocycles₃.toCocycle ζ)).surjective a
  obtain ⟨h, rfl⟩ := (simpleClassEquiv k (mulAbelianCocycles₃.toCocycle ζ)).surjective b
  rw [Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    PairingMatrix.matrix_apply, Units.val_mul]
  exact sTildeMatrix_mk_single ζ g h

/-- The matrix `S̃` of graded vector spaces with the braiding of an abelian 3-cocycle `(ω, c)`
is invertible, for any enumeration of the classes of simple objects, exactly when no element
other than the identity has trivial double braiding scalar `c(g,h) c(h,g)` with every element
`h`. -/
theorem isUnit_sTildeMatrix_iff
    [Fintype (SimpleClass (VecG k (mulAbelianCocycles₃.toCocycle ζ)))]
    [DecidableEq (SimpleClass (VecG k (mulAbelianCocycles₃.toCocycle ζ)))] :
    IsUnit (sTildeMatrix k (VecG k (mulAbelianCocycles₃.toCocycle ζ))) ↔
      ∀ g, (∀ h, ζ.1.2 g h * ζ.1.2 h g = 1) → g = 1 := by
  classical
  have := Fintype.ofFinite G
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, sTildeMatrix_eq_submatrix,
    Matrix.det_submatrix_equiv_self]
  exact PairingMatrix.det_matrix_ne_zero_iff _ ζ.2.pairing_mul_left ζ.2.pairing_mul_right

/-- The matrix `S̃` of graded vector spaces with the braiding of an abelian 3-cocycle `(ω, c)`
is non-degenerate exactly when no element other than the identity has trivial double braiding
scalar `c(g,h) c(h,g)` with every element `h`. -/
theorem nondegenerate_sTildeMatrix_iff :
    (sTildeMatrix k (VecG k (mulAbelianCocycles₃.toCocycle ζ))).Nondegenerate ↔
      ∀ g, (∀ h, ζ.1.2 g h * ζ.1.2 h g = 1) → g = 1 := by
  classical
  have := Fintype.ofFinite (SimpleClass (VecG k (mulAbelianCocycles₃.toCocycle ζ)))
  rw [Matrix.nondegenerate_iff_det_ne_zero, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det]
  exact isUnit_sTildeMatrix_iff ζ

/-- For the trivial abelian 3-cocycle on a non-trivial finite abelian group all entries of the
matrix `S̃` are `1`, and the matrix is not invertible. -/
theorem not_isUnit_sTildeMatrix_one [Nontrivial G]
    [Fintype (SimpleClass (VecG k (mulAbelianCocycles₃.toCocycle
      (1 : mulAbelianCocycles₃ G kˣ))))]
    [DecidableEq (SimpleClass (VecG k (mulAbelianCocycles₃.toCocycle
      (1 : mulAbelianCocycles₃ G kˣ))))] :
    ¬ IsUnit (sTildeMatrix k (VecG k (mulAbelianCocycles₃.toCocycle
      (1 : mulAbelianCocycles₃ G kˣ)))) := by
  rw [isUnit_sTildeMatrix_iff]
  intro h
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  exact hg (h g fun _ => mul_one _)

/-- The matrix `S̃` of the semion category, graded vector spaces of the group of order two
with the cyclic abelian 3-cocycle of the fourth root of unity `i`, is invertible: its entries
are `1` except for the entry `-1` at the non-trivial object with itself. -/
theorem isUnit_sTildeMatrix_semion
    [Fintype (SimpleClass (VecG ℂ (mulAbelianCocycles₃.toCocycle semionCyclic)))]
    [DecidableEq (SimpleClass (VecG ℂ (mulAbelianCocycles₃.toCocycle semionCyclic)))] :
    IsUnit (sTildeMatrix ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle semionCyclic))) := by
  rw [isUnit_sTildeMatrix_iff]
  intro g hg
  by_contra hne
  have key : ∀ x : Multiplicative (ZMod 2), x ≠ 1 → x = Multiplicative.ofAdd 1 := by decide
  have hgen : g = Multiplicative.ofAdd 1 := key g hne
  have h1 := congrArg Units.val (hg (Multiplicative.ofAdd 1))
  rw [hgen, Units.val_mul, semionCyclic_braid_generator] at h1
  norm_num at h1

end VecG

end TensorCat
