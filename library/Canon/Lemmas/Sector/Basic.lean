/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Data.Matrix.Composition
import Mathlib.Algebra.Algebra.NonUnitalHom
import Mathlib.CategoryTheory.Linear.Basic

/-!
# Sectors of an algebra

A *sector* of a `k`-algebra `N` is a finite index type `J` with a non-unital algebra
homomorphism `λ : N → Matrix J J N`.  A morphism `(J, λ) ⟶ (K, κ)` is a `K × J` matrix `T` over
`N` with `T * λ x = κ x * T` and `κ 1 * T = T`; the identity of `(J, λ)` is the idempotent `λ 1`
and the composition is the product of matrices.  The morphisms between two sectors form a
`k`-submodule of the matrices, and the category of sectors is preadditive and `k`-linear.

## Main definitions

* `Subfactor.Sect k N`: the category of sectors of `N`.
* `Subfactor.Sect.homSubmodule X Y`: the `k`-submodule of intertwining matrices.
* `Subfactor.Sect.tensorObj X Y`, `Subfactor.Sect.tensorUnit`: the tensor product of two sectors
  (the second homomorphism applied to the entries of the first) and the unit sector.
-/

universe w u

open CategoryTheory Matrix

namespace Subfactor

variable (k : Type w) [CommRing k] (N : Type u) [Ring N] [Algebra k N]

/-- A sector of the algebra `N`: a finite index type `J` and a non-unital algebra homomorphism of
`N` into the `J × J` matrices over `N`. -/
structure Sect where
  /-- The index type. -/
  J : Type
  [fintype : Fintype J]
  [decEq : DecidableEq J]
  /-- The homomorphism into matrices. -/
  toFun : N →ₙₐ[k] Matrix J J N

variable {k N}

/-- The index type of a sector is finite. -/
instance (X : Sect k N) : Fintype X.J := X.fintype

/-- Equality on the index type of a sector is decidable. -/
instance (X : Sect k N) : DecidableEq X.J := X.decEq

/-- A morphism of sectors: an intertwining matrix cut down by the idempotent of the target. -/
@[ext]
structure Sect.Hom (X Y : Sect k N) where
  /-- The intertwining matrix. -/
  mat : Matrix Y.J X.J N
  comm : ∀ x, mat * X.toFun x = Y.toFun x * mat
  one_mul : Y.toFun 1 * mat = mat

/-- An intertwining matrix is also cut down by the idempotent of the source. -/
theorem Sect.Hom.mul_one {X Y : Sect k N} (f : Sect.Hom X Y) : f.mat * X.toFun 1 = f.mat := by
  rw [f.comm, f.one_mul]

/-- Sectors form a category: morphisms compose by the product of their matrices in the opposite
order. -/
instance : Category (Sect k N) where
  Hom := Sect.Hom
  id X := ⟨X.toFun 1, fun x => by rw [← map_mul, ← map_mul, one_mul, mul_one],
    by rw [← map_mul, one_mul]⟩
  comp f g := ⟨g.mat * f.mat, fun x => by
      rw [Matrix.mul_assoc, f.comm, ← Matrix.mul_assoc, g.comm, Matrix.mul_assoc],
    by rw [← Matrix.mul_assoc, g.one_mul]⟩
  id_comp f := Sect.Hom.ext f.mul_one
  comp_id f := Sect.Hom.ext f.one_mul
  assoc f g h := Sect.Hom.ext (Matrix.mul_assoc _ _ _).symm

/-- Two morphisms of sectors with the same matrix are equal. -/
@[ext]
theorem Sect.hom_ext {X Y : Sect k N} {f g : X ⟶ Y} (h : f.mat = g.mat) : f = g :=
  Sect.Hom.ext h

/-- The matrix of the identity of a sector `X` is `X.toFun 1`. -/
@[simp] theorem Sect.id_mat (X : Sect k N) : (𝟙 X : X ⟶ X).mat = X.toFun 1 := rfl

/-- The matrix of a composite `f ≫ g` is the product `g.mat * f.mat`. -/
@[simp] theorem Sect.comp_mat {X Y Z : Sect k N} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).mat = g.mat * f.mat := rfl

/-! ### The module of morphisms -/

/-- The `k`-submodule of the matrices which intertwine two sectors and are cut down by the
idempotent of the target. -/
def Sect.homSubmodule (X Y : Sect k N) : Submodule k (Matrix Y.J X.J N) where
  carrier := {T | (∀ x, T * X.toFun x = Y.toFun x * T) ∧ Y.toFun 1 * T = T}
  add_mem' {S T} hS hT :=
    ⟨fun x => by rw [Matrix.add_mul, Matrix.mul_add, hS.1, hT.1],
      by rw [Matrix.mul_add, hS.2, hT.2]⟩
  zero_mem' := ⟨fun x => by rw [Matrix.zero_mul, Matrix.mul_zero], Matrix.mul_zero _⟩
  smul_mem' c T hT :=
    ⟨fun x => by rw [Matrix.smul_mul, Matrix.mul_smul, hT.1], by rw [Matrix.mul_smul, hT.2]⟩

/-- The morphisms between two sectors are the matrices of `Subfactor.Sect.homSubmodule`. -/
def Sect.homEquiv (X Y : Sect k N) : (X ⟶ Y) ≃ Sect.homSubmodule X Y where
  toFun f := ⟨f.mat, f.comm, f.one_mul⟩
  invFun T := ⟨T.1, T.2.1, T.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The morphisms between two sectors form an abelian group. -/
instance (X Y : Sect k N) : AddCommGroup (X ⟶ Y) := (Sect.homEquiv X Y).addCommGroup

/-- The morphisms between two sectors form a `k`-module. -/
instance (X Y : Sect k N) : Module k (X ⟶ Y) := (Sect.homEquiv X Y).module k

/-- The matrix of the zero morphism is zero. -/
@[simp] theorem Sect.zero_mat (X Y : Sect k N) : (0 : X ⟶ Y).mat = 0 := rfl

/-- The matrix of a sum of morphisms is the sum of the matrices. -/
@[simp] theorem Sect.add_mat {X Y : Sect k N} (f g : X ⟶ Y) : (f + g).mat = f.mat + g.mat := rfl

/-- The matrix of a scalar multiple of a morphism is the scalar multiple of the matrix. -/
@[simp] theorem Sect.smul_mat {X Y : Sect k N} (c : k) (f : X ⟶ Y) : (c • f).mat = c • f.mat :=
  rfl

/-- The category of sectors is preadditive. -/
instance : Preadditive (Sect k N) where
  add_comp _ _ _ f f' g := Sect.hom_ext (Matrix.mul_add g.mat f.mat f'.mat)
  comp_add _ _ _ f g g' := Sect.hom_ext (Matrix.add_mul g.mat g'.mat f.mat)

/-- The category of sectors is `k`-linear. -/
instance : Linear k (Sect k N) where
  smul_comp _ _ _ c f g := Sect.hom_ext (Matrix.mul_smul g.mat c f.mat)
  comp_smul _ _ _ f c g := Sect.hom_ext (Matrix.smul_mul c g.mat f.mat)

/-! ### The tensor product of sectors and the unit sector -/

/-- The tensor product of two sectors: index type the product, homomorphism the second applied
to the entries of the first. -/
abbrev Sect.tensorObj (X Y : Sect k N) : Sect k N where
  J := X.J × Y.J
  toFun :=
    { toFun := fun x => Matrix.comp X.J X.J Y.J Y.J N ((X.toFun x).map Y.toFun)
      map_smul' := fun c x => by
        ext ⟨i, j⟩ ⟨i', j'⟩
        simp [Matrix.comp_apply]
      map_zero' := by
        ext ⟨i, j⟩ ⟨i', j'⟩
        simp [Matrix.comp_apply]
      map_add' := fun x y => by
        ext ⟨i, j⟩ ⟨i', j'⟩
        simp [Matrix.comp_apply]
      map_mul' := fun x y => by
        ext ⟨i, j⟩ ⟨i', j'⟩
        simp [Matrix.comp_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply] }

/-- The entries of the tensor product of two sectors: `X.toFun` is applied first and `Y.toFun` to
its entries. -/
@[simp] theorem Sect.tensorObj_toFun_apply (X Y : Sect k N) (x : N) (p q : X.J × Y.J) :
    (X.tensorObj Y).toFun x p q = Y.toFun (X.toFun x p.1 q.1) p.2 q.2 := rfl

/-- The unit sector: one index, the identity homomorphism. -/
abbrev Sect.tensorUnit : Sect k N where
  J := Unit
  toFun :=
    { toFun := fun x => Matrix.of fun _ _ => x
      map_smul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun x y => by
        ext i j
        simp [Matrix.mul_apply] }

/-- The unit sector sends `x` to the one-by-one matrix with entry `x`. -/
@[simp] theorem Sect.tensorUnit_toFun_apply (x : N) (i j : Unit) :
    (Sect.tensorUnit (k := k) (N := N)).toFun x i j = x := rfl

end Subfactor
