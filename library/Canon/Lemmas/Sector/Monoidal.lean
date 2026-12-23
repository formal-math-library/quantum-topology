/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Sector.Basic
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The monoidal category of sectors

The sectors of a `k`-algebra `N` (`Subfactor.Sect k N`) form a `k`-linear monoidal category.  The
tensor product of `(J, λ)` and `(K, κ)` is `(J × K, κ ∘ λ)`, the homomorphism `κ` being applied
to the entries of the matrices `λ x`; the unit is the identity homomorphism with one index.  The
tensor product of two morphisms with matrices `S` and `T` is the matrix of blocks
`κ' (S j' j) * T`.  The tensor product is associative and unital up to a bijection of the index
types, and the associator and the unitors are the corresponding reindexings of the idempotents;
the coherence identities hold because a composite or a tensor product of reindexings is the
reindexing along the composite or the product bijection.

## Main definitions

* `Subfactor.Sect.tensorMat Y P T`: the matrix of blocks `Y.toFun (P a b) * T`.
* `Subfactor.Sect.tensorHom f g`: the tensor product of two morphisms of sectors.
* `Subfactor.Sect.isoOfEquiv e h`: the isomorphism of two sectors which differ by a bijection
  of the index types.
* `Subfactor.Sect.IsReindex f e`: the morphism `f` is the reindexing along the bijection `e`.
* The instances `MonoidalCategory (Subfactor.Sect k N)`, `MonoidalPreadditive` and
  `MonoidalLinear k`.

## Main results

* `Subfactor.Sect.tensorMat_mul_tensorMat`: the product of two tensor matrices.
* `Subfactor.Sect.tensorHom_mat`, `Subfactor.Sect.whiskerLeft_mat`,
  `Subfactor.Sect.whiskerRight_mat`, `Subfactor.Sect.associator_hom_mat`,
  `Subfactor.Sect.leftUnitor_hom_mat`, `Subfactor.Sect.rightUnitor_hom_mat`: the entries of the
  matrices of the structure morphisms.
-/

universe w u

open CategoryTheory MonoidalCategory Matrix

namespace Subfactor

namespace Sect

variable {k : Type w} [CommRing k] {N : Type u} [Ring N] [Algebra k N]

/-! ### Matrices of blocks -/

/-- The product of two matrices of blocks is the matrix of blocks of the sums of the products
of the blocks. -/
theorem comp_of_mul_comp_of {A B C K L M : Type} [Fintype B] [Fintype L]
    (P : A → B → Matrix K L N) (Q : B → C → Matrix L M N) :
    Matrix.comp A B K L N (Matrix.of P) * Matrix.comp B C L M N (Matrix.of Q) =
      Matrix.comp A C K M N (Matrix.of fun a c => ∑ b, P a b * Q b c) := by
  ext ⟨a, i⟩ ⟨c, m⟩
  simp only [Matrix.mul_apply, Matrix.comp_apply, Matrix.of_apply, Fintype.sum_prod_type,
    Matrix.sum_apply]

/-- Reindexing the columns of the second factor of a product of matrices reindexes the columns
of the product. -/
theorem mul_submatrix_id {l m n o : Type*} [Fintype m] (M : Matrix l m N) (P : Matrix m n N)
    (e : o → n) : M * P.submatrix id e = (M * P).submatrix id e :=
  rfl

/-- Reindexing the rows of the first factor of a product of matrices reindexes the rows of the
product. -/
theorem submatrix_id_mul {l m n o : Type*} [Fintype m] (M : Matrix l m N) (P : Matrix m n N)
    (e : o → l) : M.submatrix e id * P = (M * P).submatrix e id :=
  rfl

/-- The homomorphism of a sector is multiplicative on the entries of a product of matrices. -/
theorem sum_toFun_mul_toFun (Y : Sect k N) {A B C : Type*} [Fintype B] (P : Matrix A B N)
    (Q : Matrix B C N) (a : A) (c : C) :
    ∑ b, Y.toFun (P a b) * Y.toFun (Q b c) = Y.toFun ((P * Q) a c) := by
  simp only [Matrix.mul_apply, map_sum, map_mul]

/-- The *tensor matrix* of a matrix `P` over `N` and a matrix `T` whose rows are indexed by the
sector `Y`: the matrix of blocks whose block `(a, b)` is `T` multiplied on the left by the image
of the entry `P a b` under the homomorphism of `Y`. -/
def tensorMat (Y : Sect k N) {A B L : Type*} (P : Matrix A B N) (T : Matrix Y.J L N) :
    Matrix (A × Y.J) (B × L) N :=
  Matrix.comp A B Y.J L N (Matrix.of fun a b => Y.toFun (P a b) * T)

/-- **The product of two tensor matrices.**  If `T` intertwines the homomorphisms of the sectors
`Y` and `Y'`, the product of the tensor matrices of `(P, T)` and `(R, S)` is the tensor matrix
of `(P * R, T * S)`. -/
theorem tensorMat_mul_tensorMat {Y Y' : Sect k N} {A B C L : Type} [Fintype B]
    (P : Matrix A B N) (R : Matrix B C N) (T : Matrix Y'.J Y.J N)
    (hT : ∀ n, T * Y.toFun n = Y'.toFun n * T) (S : Matrix Y.J L N) :
    tensorMat Y' P T * tensorMat Y R S = tensorMat Y' (P * R) (T * S) := by
  refine (comp_of_mul_comp_of _ _).trans ?_
  refine congrArg _ (congrArg _ (funext₂ fun a c => ?_))
  have h1 : ∀ b, Y'.toFun (P a b) * T * (Y.toFun (R b c) * S) =
      Y'.toFun (P a b) * Y'.toFun (R b c) * (T * S) := fun b => by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc T, hT, Matrix.mul_assoc, Matrix.mul_assoc]
  simp only [h1, ← Matrix.sum_mul, sum_toFun_mul_toFun]

/-- The homomorphism of the tensor product of two sectors is a tensor matrix. -/
theorem tensorObj_toFun_eq_tensorMat (X Y : Sect k N) (x : N) :
    (X.tensorObj Y).toFun x = tensorMat Y (X.toFun x) (Y.toFun 1) :=
  Matrix.ext fun p q => by
    show Y.toFun (X.toFun x p.1 q.1) p.2 q.2 = (Y.toFun (X.toFun x p.1 q.1) * Y.toFun 1) p.2 q.2
    rw [← map_mul, mul_one]

/-- The idempotent of a sector commutes with the values of its homomorphism. -/
theorem toFun_one_mul_toFun (Y : Sect k N) (n : N) :
    Y.toFun 1 * Y.toFun n = Y.toFun n * Y.toFun 1 := by
  rw [← map_mul, ← map_mul, one_mul, mul_one]

/-! ### The tensor product of morphisms -/

/-- The tensor product of two morphisms of sectors `f : X ⟶ X'` and `g : Y ⟶ Y'`: the matrix of
blocks whose block `(j', j)` is the matrix of `g` multiplied on the left by the image under the
homomorphism of `Y'` of the entry `(j', j)` of the matrix of `f`. -/
def tensorHom {X X' Y Y' : Sect k N} (f : X ⟶ X') (g : Y ⟶ Y') :
    X.tensorObj Y ⟶ X'.tensorObj Y' where
  mat := tensorMat Y' f.mat g.mat
  comm x := by
    have h1 := tensorMat_mul_tensorMat f.mat (X.toFun x) g.mat g.comm (Y.toFun 1)
    have h2 := tensorMat_mul_tensorMat (X'.toFun x) f.mat (Y'.toFun 1) (toFun_one_mul_toFun Y')
      g.mat
    rw [g.mul_one, f.comm, ← tensorObj_toFun_eq_tensorMat] at h1
    rw [g.one_mul, ← tensorObj_toFun_eq_tensorMat] at h2
    exact h1.trans h2.symm
  one_mul := by
    have h2 := tensorMat_mul_tensorMat (X'.toFun 1) f.mat (Y'.toFun 1) (toFun_one_mul_toFun Y')
      g.mat
    rw [g.one_mul, f.one_mul, ← tensorObj_toFun_eq_tensorMat] at h2
    exact h2

/-- The tensor product of two identities is the identity. -/
theorem tensorHom_id_id (X Y : Sect k N) : tensorHom (𝟙 X) (𝟙 Y) = 𝟙 (X.tensorObj Y) :=
  hom_ext (tensorObj_toFun_eq_tensorMat X Y 1).symm

/-- The tensor product of morphisms of sectors is compatible with the composition. -/
theorem tensorHom_comp_tensorHom {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Sect k N} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂)
    (g₁ : Y₁ ⟶ Z₁) (g₂ : Y₂ ⟶ Z₂) :
    tensorHom f₁ f₂ ≫ tensorHom g₁ g₂ = tensorHom (f₁ ≫ g₁) (f₂ ≫ g₂) :=
  hom_ext (tensorMat_mul_tensorMat g₁.mat f₁.mat g₂.mat g₂.comm f₂.mat)

/-- The product of a value of the homomorphism of a tensor product of sectors with the matrix of
a tensor product of morphisms. -/
theorem tensorObj_toFun_mul_tensorHom_mat {X X' Y Y' : Sect k N} (n : N) (f : X ⟶ X')
    (g : Y ⟶ Y') :
    (X'.tensorObj Y').toFun n * (tensorHom f g).mat = tensorMat Y' (X'.toFun n * f.mat) g.mat := by
  have h2 := tensorMat_mul_tensorMat (X'.toFun n) f.mat (Y'.toFun 1) (toFun_one_mul_toFun Y')
    g.mat
  rw [g.one_mul, ← tensorObj_toFun_eq_tensorMat] at h2
  exact h2

/-! ### Reindexing -/

section Reindex

variable {X Y Z : Sect k N}

/-- If the homomorphisms of two sectors correspond under a bijection of the index types, the
first is the second with rows and columns reindexed. -/
theorem toFun_eq_submatrix (e : X.J ≃ Y.J) (h : ∀ x i j, Y.toFun x (e i) (e j) = X.toFun x i j)
    (x : N) : X.toFun x = (Y.toFun x).submatrix e e :=
  Matrix.ext fun i j => (h x i j).symm

/-- If the homomorphisms of two sectors correspond under a bijection of the index types, the
second is the first with rows and columns reindexed along the inverse bijection. -/
theorem toFun_eq_submatrix_symm (e : X.J ≃ Y.J)
    (h : ∀ x i j, Y.toFun x (e i) (e j) = X.toFun x i j) (x : N) :
    Y.toFun x = (X.toFun x).submatrix e.symm e.symm :=
  Matrix.ext fun i j => by
    rw [Matrix.submatrix_apply, ← h x (e.symm i) (e.symm j), e.apply_symm_apply,
      e.apply_symm_apply]

/-- **Sectors which differ by a bijection of the index types are isomorphic.**  If the
homomorphisms of two sectors correspond under a bijection `e` of the index types, the two
sectors are isomorphic: the matrix of the isomorphism is the idempotent of the target with its
columns reindexed along `e`, the matrix of its inverse is the idempotent of the source with its
columns reindexed along the inverse of `e`. -/
def isoOfEquiv (e : X.J ≃ Y.J) (h : ∀ x i j, Y.toFun x (e i) (e j) = X.toFun x i j) : X ≅ Y where
  hom :=
    { mat := (Y.toFun 1).submatrix id e
      comm := fun x => by
        rw [toFun_eq_submatrix e h x, Matrix.submatrix_mul_equiv, ← map_mul, one_mul,
          mul_submatrix_id, ← map_mul, mul_one]
      one_mul := by rw [mul_submatrix_id, ← map_mul, mul_one] }
  inv :=
    { mat := (X.toFun 1).submatrix id e.symm
      comm := fun x => by
        rw [toFun_eq_submatrix_symm e h x, Matrix.submatrix_mul_equiv, ← map_mul, one_mul,
          mul_submatrix_id, ← map_mul, mul_one]
      one_mul := by rw [mul_submatrix_id, ← map_mul, mul_one] }
  hom_inv_id := by
    refine hom_ext ?_
    have h1 : (Y.toFun 1).submatrix id e = (X.toFun 1).submatrix e.symm id := by
      rw [toFun_eq_submatrix_symm e h 1]
      ext i j
      simp
    show (X.toFun 1).submatrix id e.symm * (Y.toFun 1).submatrix id e = X.toFun 1
    rw [h1, Matrix.submatrix_mul_equiv, ← map_mul, mul_one, Matrix.submatrix_id_id]
  inv_hom_id := by
    refine hom_ext ?_
    have h1 : (X.toFun 1).submatrix id e.symm = (Y.toFun 1).submatrix e id := by
      rw [toFun_eq_submatrix e h 1]
      ext i j
      simp
    show (Y.toFun 1).submatrix id e * (X.toFun 1).submatrix id e.symm = Y.toFun 1
    rw [h1, Matrix.submatrix_mul_equiv, ← map_mul, mul_one, Matrix.submatrix_id_id]

/-- A morphism of sectors is the *reindexing* along a bijection `e` of the index types when the
homomorphisms of the two sectors correspond under `e` and its matrix is the idempotent of the
target with its columns reindexed along `e`. -/
structure IsReindex (f : X ⟶ Y) (e : X.J ≃ Y.J) : Prop where
  /-- The homomorphisms of the two sectors correspond under the bijection. -/
  toFun_eq : ∀ x i j, Y.toFun x (e i) (e j) = X.toFun x i j
  /-- The matrix is the idempotent of the target with its columns reindexed. -/
  mat_eq : f.mat = (Y.toFun 1).submatrix id e

/-- The identity is the reindexing along the identity. -/
theorem isReindex_id (X : Sect k N) : IsReindex (𝟙 X) (Equiv.refl X.J) :=
  ⟨fun _ _ _ => rfl, rfl⟩

/-- The isomorphism of two sectors which differ by a bijection of the index types is the
reindexing along this bijection. -/
theorem isReindex_isoOfEquiv_hom (e : X.J ≃ Y.J)
    (h : ∀ x i j, Y.toFun x (e i) (e j) = X.toFun x i j) : IsReindex (isoOfEquiv e h).hom e :=
  ⟨h, rfl⟩

/-- The composite of two reindexings is the reindexing along the composite bijection. -/
theorem IsReindex.comp {f : X ⟶ Y} {g : Y ⟶ Z} {e : X.J ≃ Y.J} {e' : Y.J ≃ Z.J}
    (hf : IsReindex f e) (hg : IsReindex g e') : IsReindex (f ≫ g) (e.trans e') := by
  refine ⟨fun x i j => (hg.toFun_eq x (e i) (e j)).trans (hf.toFun_eq x i j), ?_⟩
  rw [comp_mat, hg.mat_eq, hf.mat_eq, toFun_eq_submatrix e' hg.toFun_eq 1,
    Matrix.submatrix_submatrix, Function.comp_id, Matrix.submatrix_mul_equiv, ← map_mul, mul_one]
  rfl

/-- Two reindexings along bijections with the same values are equal. -/
theorem IsReindex.ext {f g : X ⟶ Y} {e e' : X.J ≃ Y.J} (hf : IsReindex f e)
    (hg : IsReindex g e') (h : ∀ i, e i = e' i) : f = g := by
  refine hom_ext ?_
  rw [hf.mat_eq, hg.mat_eq, Equiv.ext h]

/-- Composing a morphism with a reindexing reindexes the rows of its matrix. -/
theorem comp_mat_of_isReindex {W : Sect k N} (f : W ⟶ X) {g : X ⟶ Y} {e : X.J ≃ Y.J}
    (hg : IsReindex g e) : (f ≫ g).mat = f.mat.submatrix e.symm id := by
  have h1 : (Y.toFun 1).submatrix id e = (X.toFun 1).submatrix e.symm id := by
    rw [toFun_eq_submatrix_symm e hg.toFun_eq 1]
    ext i j
    simp
  rw [comp_mat, hg.mat_eq, h1, submatrix_id_mul, f.one_mul]

/-- Composing a reindexing with a morphism reindexes the columns of its matrix. -/
theorem mat_comp_of_isReindex {f : X ⟶ Y} {e : X.J ≃ Y.J} (hf : IsReindex f e) (g : Y ⟶ Z) :
    (f ≫ g).mat = g.mat.submatrix id e := by
  rw [comp_mat, hf.mat_eq, mul_submatrix_id, g.mul_one]

end Reindex

/-- The tensor product of two reindexings is the reindexing along the product bijection. -/
theorem IsReindex.tensorHom {X X' Y Y' : Sect k N} {f : X ⟶ X'} {g : Y ⟶ Y'} {e : X.J ≃ X'.J}
    {e' : Y.J ≃ Y'.J} (hf : IsReindex f e) (hg : IsReindex g e') :
    IsReindex (tensorHom f g) (e.prodCongr e') := by
  refine ⟨fun x p q => ?_, Matrix.ext fun p q => ?_⟩
  · show Y'.toFun (X'.toFun x (e p.1) (e q.1)) (e' p.2) (e' q.2) =
      Y.toFun (X.toFun x p.1 q.1) p.2 q.2
    rw [hf.toFun_eq, hg.toFun_eq]
  · show (Y'.toFun (f.mat p.1 q.1) * g.mat) p.2 q.2 =
      Y'.toFun (X'.toFun 1 p.1 (e q.1)) p.2 (e' q.2)
    rw [hf.mat_eq, hg.mat_eq, mul_submatrix_id, ← map_mul, mul_one]
    rfl

/-! ### The associator and the unitors -/

/-- The associator of sectors: the reindexing along the associativity of products of index
types. -/
def associator (X Y Z : Sect k N) :
    (X.tensorObj Y).tensorObj Z ≅ X.tensorObj (Y.tensorObj Z) :=
  isoOfEquiv (Equiv.prodAssoc X.J Y.J Z.J) fun _ _ _ => rfl

/-- The left unitor of sectors: the reindexing which forgets the index of the unit sector. -/
def leftUnitor (X : Sect k N) : (tensorUnit (k := k) (N := N)).tensorObj X ≅ X :=
  isoOfEquiv (Equiv.punitProd X.J) fun _ _ _ => rfl

/-- The right unitor of sectors: the reindexing which forgets the index of the unit sector. -/
def rightUnitor (X : Sect k N) : X.tensorObj (tensorUnit (k := k) (N := N)) ≅ X :=
  isoOfEquiv (Equiv.prodPUnit X.J) fun _ _ _ => rfl

/-- The associator of sectors is the reindexing along the associativity of products. -/
theorem isReindex_associator_hom (X Y Z : Sect k N) :
    IsReindex (associator X Y Z).hom (Equiv.prodAssoc X.J Y.J Z.J) :=
  isReindex_isoOfEquiv_hom _ _

/-- The left unitor of sectors is the reindexing which forgets the index of the unit. -/
theorem isReindex_leftUnitor_hom (X : Sect k N) :
    IsReindex (leftUnitor X).hom (Equiv.punitProd X.J) :=
  isReindex_isoOfEquiv_hom _ _

/-- The right unitor of sectors is the reindexing which forgets the index of the unit. -/
theorem isReindex_rightUnitor_hom (X : Sect k N) :
    IsReindex (rightUnitor X).hom (Equiv.prodPUnit X.J) :=
  isReindex_isoOfEquiv_hom _ _

/-- The associator of sectors is natural. -/
theorem associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Sect k N} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂)
    (f₃ : X₃ ⟶ Y₃) :
    tensorHom (tensorHom f₁ f₂) f₃ ≫ (associator Y₁ Y₂ Y₃).hom =
      (associator X₁ X₂ X₃).hom ≫ tensorHom f₁ (tensorHom f₂ f₃) := by
  refine hom_ext ?_
  rw [comp_mat_of_isReindex _ (isReindex_associator_hom Y₁ Y₂ Y₃),
    mat_comp_of_isReindex (isReindex_associator_hom X₁ X₂ X₃)]
  ext ⟨j', k', l'⟩ ⟨⟨j, k⟩, l⟩
  have key := tensorObj_toFun_mul_tensorHom_mat (f₁.mat j' j) f₂ f₃
  exact (congrFun (congrFun key (k', l')) (k, l)).symm

/-- The left unitor of sectors is natural. -/
theorem leftUnitor_naturality {X Y : Sect k N} (f : X ⟶ Y) :
    tensorHom (𝟙 tensorUnit) f ≫ (leftUnitor Y).hom = (leftUnitor X).hom ≫ f := by
  refine hom_ext ?_
  rw [comp_mat_of_isReindex _ (isReindex_leftUnitor_hom Y),
    mat_comp_of_isReindex (isReindex_leftUnitor_hom X)]
  ext j' ⟨u, j⟩
  show (Y.toFun 1 * f.mat) j' j = f.mat j' j
  rw [f.one_mul]

/-- The right unitor of sectors is natural. -/
theorem rightUnitor_naturality {X Y : Sect k N} (f : X ⟶ Y) :
    tensorHom f (𝟙 tensorUnit) ≫ (rightUnitor Y).hom = (rightUnitor X).hom ≫ f := by
  refine hom_ext ?_
  rw [comp_mat_of_isReindex _ (isReindex_rightUnitor_hom Y),
    mat_comp_of_isReindex (isReindex_rightUnitor_hom X)]
  ext j' ⟨j, u⟩
  show ((tensorUnit (k := k) (N := N)).toFun (f.mat j' j) * (tensorUnit (k := k) (N := N)).toFun 1 :
    Matrix Unit Unit N) () u = f.mat j' j
  rw [← map_mul, mul_one]
  rfl

/-- The pentagon identity for sectors. -/
theorem pentagon (W X Y Z : Sect k N) :
    tensorHom (associator W X Y).hom (𝟙 Z) ≫ (associator W (X.tensorObj Y) Z).hom ≫
        tensorHom (𝟙 W) (associator X Y Z).hom =
      (associator (W.tensorObj X) Y Z).hom ≫ (associator W X (Y.tensorObj Z)).hom :=
  (((isReindex_associator_hom W X Y).tensorHom (isReindex_id Z)).comp
    ((isReindex_associator_hom W (X.tensorObj Y) Z).comp
      ((isReindex_id W).tensorHom (isReindex_associator_hom X Y Z)))).ext
    ((isReindex_associator_hom (W.tensorObj X) Y Z).comp
      (isReindex_associator_hom W X (Y.tensorObj Z))) fun _ => rfl

/-- The triangle identity for sectors. -/
theorem triangle (X Y : Sect k N) :
    (associator X tensorUnit Y).hom ≫ tensorHom (𝟙 X) (leftUnitor Y).hom =
      tensorHom (rightUnitor X).hom (𝟙 Y) :=
  ((isReindex_associator_hom X tensorUnit Y).comp
    ((isReindex_id X).tensorHom (isReindex_leftUnitor_hom Y))).ext
    ((isReindex_rightUnitor_hom X).tensorHom (isReindex_id Y)) fun _ => rfl

/-! ### The monoidal category of sectors -/

/-- The tensor product, the unit, the associator and the unitors of sectors. -/
instance : MonoidalCategoryStruct (Sect k N) where
  tensorObj := tensorObj
  whiskerLeft X _ _ f := tensorHom (𝟙 X) f
  whiskerRight f Y := tensorHom f (𝟙 Y)
  tensorHom := tensorHom
  tensorUnit := tensorUnit
  associator := associator
  leftUnitor := leftUnitor
  rightUnitor := rightUnitor

/-- **The monoidal category of sectors.**  The tensor product of two sectors applies the second
homomorphism to the entries of the first; the unit is the identity homomorphism with one
index. -/
instance : MonoidalCategory (Sect k N) :=
  MonoidalCategory.ofTensorHom (id_tensorHom_id := tensorHom_id_id)
    (id_tensorHom := fun _ _ _ _ => rfl) (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := tensorHom_comp_tensorHom)
    (associator_naturality := associator_naturality)
    (leftUnitor_naturality := leftUnitor_naturality)
    (rightUnitor_naturality := rightUnitor_naturality) (pentagon := pentagon)
    (triangle := triangle)

/-! ### The matrices of the structure morphisms -/

section Formulas

variable {X X' Y Y' : Sect k N}

/-- The matrix of the tensor product of two morphisms of sectors. -/
theorem tensorHom_mat (f : X ⟶ X') (g : Y ⟶ Y') (p : X'.J × Y'.J) (q : X.J × Y.J) :
    (f ⊗ₘ g).mat p q = (Y'.toFun (f.mat p.1 q.1) * g.mat) p.2 q.2 :=
  rfl

/-- The matrix of a left whiskering of sectors. -/
theorem whiskerLeft_mat (X : Sect k N) (g : Y ⟶ Y') (p : X.J × Y'.J) (q : X.J × Y.J) :
    (X ◁ g).mat p q = (Y'.toFun (X.toFun 1 p.1 q.1) * g.mat) p.2 q.2 :=
  rfl

/-- The matrix of a right whiskering of sectors. -/
theorem whiskerRight_mat (f : X ⟶ X') (Y : Sect k N) (p : X'.J × Y.J) (q : X.J × Y.J) :
    (f ▷ Y).mat p q = Y.toFun (f.mat p.1 q.1) p.2 q.2 := by
  show (Y.toFun (f.mat p.1 q.1) * Y.toFun 1) p.2 q.2 = Y.toFun (f.mat p.1 q.1) p.2 q.2
  rw [← map_mul, mul_one]

/-- The matrix of the associator of sectors. -/
theorem associator_hom_mat (X Y Z : Sect k N) (p : X.J × (Y.J × Z.J)) (q : (X.J × Y.J) × Z.J) :
    (α_ X Y Z).hom.mat p q = (X ⊗ (Y ⊗ Z)).toFun 1 p (q.1.1, (q.1.2, q.2)) :=
  rfl

/-- The matrix of the left unitor of sectors. -/
theorem leftUnitor_hom_mat (X : Sect k N) (j : X.J) (q : Unit × X.J) :
    (λ_ X).hom.mat j q = X.toFun 1 j q.2 :=
  rfl

/-- The matrix of the right unitor of sectors. -/
theorem rightUnitor_hom_mat (X : Sect k N) (j : X.J) (q : X.J × Unit) :
    (ρ_ X).hom.mat j q = X.toFun 1 j q.1 :=
  rfl

end Formulas

/-! ### Linearity of the tensor product -/

/-- The tensor product of morphisms of sectors is additive in each variable. -/
instance : MonoidalPreadditive (Sect k N) where
  whiskerLeft_zero := by
    intro X Y Z
    refine hom_ext (Matrix.ext ?_)
    rintro ⟨j', l'⟩ ⟨j, l⟩
    rw [whiskerLeft_mat, zero_mat, Matrix.mul_zero]
    rfl
  zero_whiskerRight := by
    intro X Y Z
    refine hom_ext (Matrix.ext ?_)
    rintro ⟨j', l'⟩ ⟨j, l⟩
    rw [whiskerRight_mat, zero_mat, Matrix.zero_apply, map_zero]
    rfl
  whiskerLeft_add := by
    intro X Y Z f g
    refine hom_ext (Matrix.ext fun p q => ?_)
    rw [add_mat, Matrix.add_apply]
    obtain ⟨j', l'⟩ := p
    obtain ⟨j, l⟩ := q
    rw [whiskerLeft_mat, whiskerLeft_mat, whiskerLeft_mat, add_mat, Matrix.mul_add,
      Matrix.add_apply]
  add_whiskerRight := by
    intro X Y Z f g
    refine hom_ext (Matrix.ext fun p q => ?_)
    rw [add_mat, Matrix.add_apply]
    obtain ⟨j', l'⟩ := p
    obtain ⟨j, l⟩ := q
    rw [whiskerRight_mat, whiskerRight_mat, whiskerRight_mat, add_mat, Matrix.add_apply, map_add,
      Matrix.add_apply]

/-- The tensor product of morphisms of sectors is `k`-linear in each variable. -/
instance : MonoidalLinear k (Sect k N) where
  whiskerLeft_smul := by
    intro X Y Z r f
    refine hom_ext (Matrix.ext fun p q => ?_)
    rw [smul_mat, Matrix.smul_apply]
    obtain ⟨j', l'⟩ := p
    obtain ⟨j, l⟩ := q
    rw [whiskerLeft_mat, whiskerLeft_mat, smul_mat, Matrix.mul_smul, Matrix.smul_apply]
  smul_whiskerRight := by
    intro r Y Z f X
    refine hom_ext (Matrix.ext fun p q => ?_)
    rw [smul_mat, Matrix.smul_apply]
    obtain ⟨j', l'⟩ := p
    obtain ⟨j, l⟩ := q
    rw [whiskerRight_mat, whiskerRight_mat, smul_mat, Matrix.smul_apply, map_smul,
      Matrix.smul_apply]

end Sect

end Subfactor
