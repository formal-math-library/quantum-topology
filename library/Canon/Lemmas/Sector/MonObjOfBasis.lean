/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Sector.Monoidal
import Mathlib.CategoryTheory.Monoidal.Mon

/-!
# The monoid structure of a sector with a basis

Let `ι : N → B` be a homomorphism of rings and `θ = (J, λ)` a sector of `N`.  A family `q : J → B`
with coordinates `φ j : B → N`, additive and linear over `N` on the right, is a *basis of `B`
along `θ`* when

* `x = ∑ j, q j * ι (φ j x)` for every `x`,
* `φ j (q l) = λ(1) j l`,
* `ι n * q l = ∑ j, q j * ι (λ(n) j l)` for every `n` in `N`.

The ring structure of `B` then makes `θ` a monoid object of the category of sectors of `N`: the
unit is the column `φ j 1` of the coordinates of `1`, the multiplication is the matrix
`φ l (q j * q m)` of the coordinates of the products of the basis, both are morphisms of sectors
because the coordinates of `ι n * x` are `λ(n)` applied to those of `x`, and the unit laws and the
associativity are those of `B`.  If `θ` is the image of an object `a` under a full and faithful
monoidal functor, the structure is pulled back to `a`, and the unit and the products of the basis
are expanded by the images of its unit and multiplication.

## Main definitions

* `Subfactor.Sect.IsBasis θ ι q φ`: the family `q` is a basis of `B` along `θ`, with
  coordinates `φ`.
* `Subfactor.Sect.IsBasis.monObj`: the monoid structure of a sector with a basis.
* `Subfactor.Sect.IsBasis.monObjOfFunctor`: the monoid structure of an object whose image under a
  full and faithful monoidal functor has a basis.

## Main results

* `Subfactor.Sect.IsBasis.sum_basis_mul_ε_map_one`, `Subfactor.Sect.IsBasis.basis_mul_basis`: the
  expansions of `1` and of the products of the basis by the images of the unit and of the
  multiplication.
-/

universe w u

open CategoryTheory MonoidalCategory Matrix

namespace Subfactor

namespace Sect

variable {k : Type w} [CommRing k] {N : Type u} [Ring N] [Algebra k N] {B : Type*} [Ring B]
  {F : Type*} [FunLike F N B]

/-- A family `q` of a ring `B`, indexed by the index type of a sector `θ = (J, λ)` of `N`, is a
*basis of `B` along `θ`*, for a map `ι : N → B` and coordinates `φ j : B → N`, when the
coordinates are additive and linear over `N` on the right, `x = ∑ j, q j * ι (φ j x)` for every
`x`, `φ j (q l) = λ(1) j l`, and `ι n * q l = ∑ j, q j * ι (λ(n) j l)` for every `n`. -/
structure IsBasis (θ : Sect k N) (ι : F) (q : θ.J → B) (φ : θ.J → B → N) : Prop where
  /-- The coordinates are additive. -/
  coord_add : ∀ j x y, φ j (x + y) = φ j x + φ j y
  /-- The coordinates are linear over `N` on the right. -/
  coord_mul : ∀ j x n, φ j (x * ι n) = φ j x * n
  /-- Every element is expanded by its coordinates. -/
  expand : ∀ x, ∑ j, q j * ι (φ j x) = x
  /-- The coordinates of the basis are the entries of the idempotent of the sector. -/
  coord_basis : ∀ j l, φ j (q l) = θ.toFun 1 j l
  /-- The left action of `N` on the basis is given by the matrices of the sector. -/
  map_mul_basis : ∀ n l, ι n * q l = ∑ j, q j * ι (θ.toFun n j l)

namespace IsBasis

section Sector

variable {θ : Sect k N} {ι : F} {q : θ.J → B} {φ : θ.J → B → N} (h : IsBasis θ ι q φ)

include h

/-- The coordinates of a finite sum. -/
theorem coord_sum {A : Type*} (s : Finset A) (f : A → B) (j : θ.J) :
    φ j (∑ a ∈ s, f a) = ∑ a ∈ s, φ j (f a) :=
  map_sum (AddMonoidHom.mk' (φ j) (h.coord_add j)) f s

/-- The coordinates of a combination of the basis: the column of the coefficients, cut down by
the idempotent of the sector. -/
theorem coord_sum_basis_mul (c : θ.J → N) (l : θ.J) :
    φ l (∑ j, q j * ι (c j)) = ∑ j, θ.toFun 1 l j * c j := by
  rw [h.coord_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [h.coord_mul, h.coord_basis]

/-- The column of the coordinates of an element is cut down by the idempotent of the sector. -/
theorem sum_one_mul_coord (x : B) (l : θ.J) : ∑ j, θ.toFun 1 l j * φ j x = φ l x := by
  rw [← h.coord_sum_basis_mul, h.expand]

/-- The coordinates of a product, from the coordinates of the second factor. -/
theorem sum_coord_mul_basis_mul_coord (y x : B) (l : θ.J) :
    ∑ m, φ l (y * q m) * φ m x = φ l (y * x) := by
  conv_rhs => rw [← h.expand x, Finset.mul_sum, h.coord_sum]
  exact Finset.sum_congr rfl fun m _ => by rw [← mul_assoc, h.coord_mul]

/-- The coordinates of a product with an element of the basis on the right. -/
theorem coord_mul_basis (x : B) (m l : θ.J) :
    φ l (x * q m) = ∑ j, ∑ i, φ l (q j * q i) * θ.toFun (φ j x) i m := by
  have h1 : x * q m = ∑ j, ∑ i, q j * q i * ι (θ.toFun (φ j x) i m) := by
    conv_lhs => rw [← h.expand x, Finset.sum_mul]
    simp only [mul_assoc, h.map_mul_basis, Finset.mul_sum]
  rw [h1, h.coord_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h.coord_sum]
  exact Finset.sum_congr rfl fun i _ => h.coord_mul _ _ _

variable [RingHomClass F N B]

/-- The coordinates of a product with an element of `N` on the left: the matrix of the sector
applied to the column of the coordinates. -/
theorem coord_map_mul (n : N) (x : B) (l : θ.J) :
    φ l (ι n * x) = ∑ j, θ.toFun n l j * φ j x := by
  have h1 : ι n * x = ∑ i, q i * ι (∑ j, θ.toFun n i j * φ j x) := by
    conv_lhs => rw [← h.expand x, Finset.mul_sum]
    simp only [← mul_assoc, h.map_mul_basis, Finset.sum_mul, map_sum, map_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [h1, h.coord_sum_basis_mul]
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul, ← Matrix.mul_apply, ← map_mul, one_mul]

/-- The coordinates of the product of an element of the basis with any element, from the
coordinates of the products of two elements of the basis. -/
theorem sum_coord_basis_mul_basis_mul (x : B) (i l : θ.J) :
    ∑ p : θ.J × θ.J, φ l (q p.1 * q p.2) * ∑ m, θ.toFun (θ.toFun 1 p.1 i) p.2 m * φ m x =
      φ l (q i * x) := by
  simp only [← h.coord_map_mul]
  rw [Fintype.sum_prod_type]
  simp only [h.sum_coord_mul_basis_mul_coord]
  rw [← h.coord_sum]
  simp only [← mul_assoc]
  rw [← Finset.sum_mul, ← h.map_mul_basis, map_one, one_mul]

/-- The unit of the monoid structure of a sector with a basis: the column of the coordinates of
`1`. -/
def one : 𝟙_ (Sect k N) ⟶ θ where
  mat := Matrix.of fun j _ => φ j 1
  comm x := by
    ext j u
    show ∑ _u : Unit, φ j 1 * x = ∑ m, θ.toFun x j m * φ m 1
    rw [Fintype.sum_unique, ← h.coord_map_mul, ← h.coord_mul, one_mul, mul_one]
  one_mul := by
    ext j u
    exact h.sum_one_mul_coord 1 j

/-- The multiplication of the monoid structure of a sector with a basis: the coordinates of the
products of two elements of the basis. -/
def mul : θ ⊗ θ ⟶ θ where
  mat := Matrix.of fun l p => φ l (q p.1 * q p.2)
  comm x := by
    ext l ⟨j, m⟩
    have h1 : ι x * (q j * q m) =
        ∑ j', ∑ m', q j' * q m' * ι (θ.toFun (θ.toFun x j' j) m' m) := by
      rw [← mul_assoc, h.map_mul_basis, Finset.sum_mul]
      simp only [mul_assoc, h.map_mul_basis, Finset.mul_sum]
    have h2 : φ l (ι x * (q j * q m)) =
        ∑ j', ∑ m', φ l (q j' * q m') * θ.toFun (θ.toFun x j' j) m' m := by
      rw [h1, h.coord_sum]
      refine Finset.sum_congr rfl fun j' _ => ?_
      rw [h.coord_sum]
      exact Finset.sum_congr rfl fun m' _ => h.coord_mul _ _ _
    show ∑ p : θ.J × θ.J, φ l (q p.1 * q p.2) * θ.toFun (θ.toFun x p.1 j) p.2 m =
      ∑ i, θ.toFun x l i * φ i (q j * q m)
    rw [Fintype.sum_prod_type, ← h2, h.coord_map_mul]
  one_mul := by
    ext l ⟨j, m⟩
    exact h.sum_one_mul_coord (q j * q m) l

/-- **The monoid structure of a sector with a basis.** If the family `q` of the ring `B` is a
basis along the sector `θ` of `N`, then `θ` is a monoid object of the category of sectors: its
unit is the column of the coordinates of `1` and its multiplication is the matrix of the
coordinates of the products `q j * q m`. The laws are the laws of the ring `B`. -/
abbrev monObj : MonObj θ where
  one := h.one
  mul := h.mul
  one_mul := by
    refine hom_ext (Matrix.ext ?_)
    rintro l ⟨u, m⟩
    rw [comp_mat, Matrix.mul_apply, leftUnitor_hom_mat]
    simp only [whiskerRight_mat]
    show ∑ p : θ.J × θ.J, φ l (q p.1 * q p.2) * θ.toFun (φ p.1 1) p.2 m = θ.toFun 1 l m
    rw [Fintype.sum_prod_type, ← h.coord_mul_basis, one_mul, h.coord_basis]
  mul_one := by
    refine hom_ext (Matrix.ext ?_)
    rintro l ⟨j, u⟩
    rw [comp_mat, Matrix.mul_apply, rightUnitor_hom_mat]
    simp only [whiskerLeft_mat, Matrix.mul_apply]
    show ∑ p : θ.J × θ.J, φ l (q p.1 * q p.2) * ∑ m, θ.toFun (θ.toFun 1 p.1 j) p.2 m * φ m 1 =
      θ.toFun 1 l j
    rw [h.sum_coord_basis_mul_basis_mul, mul_one, h.coord_basis]
  mul_assoc := by
    refine hom_ext (Matrix.ext ?_)
    rintro l ⟨⟨i, j⟩, m⟩
    have h1 : ((α_ θ θ θ).hom ≫ θ ◁ h.mul ≫ h.mul).mat =
        (θ ◁ h.mul ≫ h.mul).mat.submatrix id (Equiv.prodAssoc θ.J θ.J θ.J) :=
      mat_comp_of_isReindex (isReindex_associator_hom θ θ θ) _
    rw [h1, Matrix.submatrix_apply, comp_mat, comp_mat, Matrix.mul_apply, Matrix.mul_apply]
    simp only [whiskerRight_mat, whiskerLeft_mat, Matrix.mul_apply]
    show ∑ p : θ.J × θ.J, φ l (q p.1 * q p.2) * θ.toFun (φ p.1 (q i * q j)) p.2 m =
      ∑ p : θ.J × θ.J, φ l (q p.1 * q p.2) *
        ∑ m', θ.toFun (θ.toFun 1 p.1 i) p.2 m' * φ m' (q j * q m)
    rw [h.sum_coord_basis_mul_basis_mul, Fintype.sum_prod_type, ← h.coord_mul_basis, mul_assoc]

end Sector

section Functor

variable [RingHomClass F N B] {D : Type*} [Category D] [MonoidalCategory D] (Φ : D ⥤ Sect k N)
  [Φ.Monoidal] [Φ.Full] [Φ.Faithful] (a : D) {ι : F} {q : (Φ.obj a).J → B}
  {φ : (Φ.obj a).J → B → N} (h : IsBasis (Φ.obj a) ι q φ)

/-- The monoid structure of an object `a` whose image under a full and faithful monoidal functor
to the sectors of `N` has a basis: the monoid structure of the sector, pulled back. -/
noncomputable abbrev monObjOfFunctor : MonObj a :=
  letI := h.monObj
  (Functor.FullyFaithful.ofFullyFaithful Φ).monObj a

/-- The matrix of the image of the unit of the monoid structure pulled back from a basis: the
coordinates of `1`. -/
theorem ε_map_one_mat (j : (Φ.obj a).J) :
    (Functor.LaxMonoidal.ε Φ ≫
      Φ.map (@MonObj.one D _ _ a (h.monObjOfFunctor Φ a))).mat j () = φ j 1 := by
  have h1 : Functor.LaxMonoidal.ε Φ ≫ Φ.map (@MonObj.one D _ _ a (h.monObjOfFunctor Φ a)) =
      h.one := by
    show Functor.LaxMonoidal.ε Φ ≫ Φ.map ((Functor.FullyFaithful.ofFullyFaithful Φ).preimage
      (Functor.OplaxMonoidal.η Φ ≫ h.one)) = h.one
    rw [Functor.FullyFaithful.map_preimage, Functor.Monoidal.ε_η_assoc]
  rw [h1]
  rfl

/-- The matrix of the image of the multiplication of the monoid structure pulled back from a
basis: the coordinates of the products of two elements of the basis. -/
theorem μ_map_mul_mat (l j m : (Φ.obj a).J) :
    (Functor.LaxMonoidal.μ Φ a a ≫
      Φ.map (@MonObj.mul D _ _ a (h.monObjOfFunctor Φ a))).mat l (j, m) = φ l (q j * q m) := by
  have h1 : Functor.LaxMonoidal.μ Φ a a ≫ Φ.map (@MonObj.mul D _ _ a (h.monObjOfFunctor Φ a)) =
      h.mul := by
    show Functor.LaxMonoidal.μ Φ a a ≫ Φ.map ((Functor.FullyFaithful.ofFullyFaithful Φ).preimage
      (Functor.OplaxMonoidal.δ Φ a a ≫ h.mul)) = h.mul
    rw [Functor.FullyFaithful.map_preimage, Functor.Monoidal.μ_δ_assoc]
  rw [h1]
  rfl

/-- The unit of `B` is expanded in the basis by the image of the unit of the monoid structure
pulled back from the basis. -/
theorem sum_basis_mul_ε_map_one :
    ∑ j, q j * ι ((Functor.LaxMonoidal.ε Φ ≫
      Φ.map (@MonObj.one D _ _ a (h.monObjOfFunctor Φ a))).mat j ()) = 1 := by
  simp only [h.ε_map_one_mat]
  exact h.expand 1

/-- The products of two elements of the basis are expanded in the basis by the image of the
multiplication of the monoid structure pulled back from the basis. -/
theorem basis_mul_basis (j m : (Φ.obj a).J) :
    q j * q m = ∑ l, q l * ι ((Functor.LaxMonoidal.μ Φ a a ≫
      Φ.map (@MonObj.mul D _ _ a (h.monObjOfFunctor Φ a))).mat l (j, m)) := by
  simp only [h.μ_map_mul_mat]
  exact (h.expand _).symm

end Functor

end IsBasis

end Sect

end Subfactor
