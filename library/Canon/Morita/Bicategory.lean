/-
The Morita bicategory of algebras, bimodules and maps of bimodules.
-/
import Mathlib.CategoryTheory.Bicategory.Basic
import Canon.Morita.BimoduleCat
import Canon.Morita.TensorAssoc

/-!
# The Morita bicategory `Alg2`

Let `k` be a commutative ring. The Morita bicategory `Alg2 k` has

* objects: the `k`-algebras (`Morita.Alg2 k`, bundled);
* 1-cells `A ⟶ B`: the `(A, B)`-bimodules (`Morita.BimoduleCat k A B`);
* 2-cells: the maps of bimodules;
* composition of `M : A ⟶ B` and `N : B ⟶ C`: the relative tensor product `M ⊗_B N`;
* identity of `A`: the algebra `A` as a bimodule over itself.

The associator and the unitors are the canonical isomorphisms `(M ⊗_B N) ⊗_C P ≅ M ⊗_B (N ⊗_C P)`,
`A ⊗_A M ≅ M` and `M ⊗_B B ≅ M`.
-/

universe u

open CategoryTheory Bicategory MulOpposite

namespace Morita

/-- An associative unital algebra over the commutative ring `k`, bundled: a type with the
structures of a ring and of a `k`-algebra. The Morita bicategory of `k`-algebras, bimodules and
maps of bimodules is an instance on this type.

Convention: `k` is any commutative ring (a field in the source), and the algebra is given in Mathlib's form, by `Ring` and `Algebra k`: the source's maps `μ : A ⊗ A → A` and `η : k → A` are the multiplication and the map `r ↦ r • 1`.

See more: kock-frobenius-algebras-2d-tqft-notes p.19 -/
structure Alg2 (k : Type u) [CommRing k] where
  /-- The underlying type of the algebra. -/
  carrier : Type u
  [ring : Ring carrier]
  [algebra : Algebra k carrier]

instance Alg2.instRing {k : Type u} [CommRing k] (A : Alg2 k) : Ring A.carrier :=
  A.ring

instance Alg2.instAlgebra {k : Type u} [CommRing k] (A : Alg2 k) : Algebra k A.carrier :=
  A.algebra

namespace BimoduleCat

variable {k : Type u} [CommRing k] {A B C D : Type u} [Ring A] [Algebra k A] [Ring B]
  [Algebra k B] [Ring C] [Algebra k C] [Ring D] [Algebra k D]

open Bimodule

/-- The relative tensor product `M ⊗_B N` of an `(A, B)`-bimodule and a `(B, C)`-bimodule. -/
abbrev tensorObj (M : BimoduleCat k A B) (N : BimoduleCat k B C) : BimoduleCat k A C :=
  of (M.str.tensor N.str)

/-- The map `M ⊗_B f : M ⊗_B N → M ⊗_B N'` of bimodules. -/
def whiskerLeft (M : BimoduleCat k A B) {N N' : BimoduleCat k B C} (f : N ⟶ N') :
    tensorObj M N ⟶ tensorObj M N' :=
  Hom.mk' (Tensor.map LinearMap.id f.toLinearMap (IsHom.id M.str).2 f.2.1)
    (Tensor.map_isHom (IsHom.id M.str) f.2)

/-- The map `f ⊗_B N : M ⊗_B N → M' ⊗_B N` of bimodules. -/
def whiskerRight {M M' : BimoduleCat k A B} (f : M ⟶ M') (N : BimoduleCat k B C) :
    tensorObj M N ⟶ tensorObj M' N :=
  Hom.mk' (Tensor.map f.toLinearMap LinearMap.id f.2.2 (IsHom.id N.str).1)
    (Tensor.map_isHom f.2 (IsHom.id N.str))

/-- The associativity isomorphism `(M ⊗_B N) ⊗_C P ≅ M ⊗_B (N ⊗_C P)` of bimodules. -/
def associator (M : BimoduleCat k A B) (N : BimoduleCat k B C) (P : BimoduleCat k C D) :
    tensorObj (tensorObj M N) P ≅ tensorObj M (tensorObj N P) :=
  isoMk (Tensor.assoc M.str N.str P.str) (Tensor.assoc_isHom M.str N.str P.str)

/-- The unit isomorphism `A ⊗_A M ≅ M` of bimodules. -/
def leftUnitor (M : BimoduleCat k A B) : tensorObj (of (regular k A)) M ≅ M :=
  isoMk (Tensor.lid M.str) (Tensor.lid_isHom M.str)

/-- The unit isomorphism `M ⊗_B B ≅ M` of bimodules. -/
def rightUnitor (M : BimoduleCat k A B) : tensorObj M (of (regular k B)) ≅ M :=
  isoMk (Tensor.rid M.str) (Tensor.rid_isHom M.str)

end BimoduleCat

namespace Alg2

variable {k : Type u} [CommRing k]

instance : CoeSort (Alg2 k) (Type u) :=
  ⟨Alg2.carrier⟩

variable (k) in
/-- The bundled algebra on a `k`-algebra `A`. -/
abbrev of (A : Type u) [Ring A] [Algebra k A] : Alg2 k :=
  ⟨A⟩

open BimoduleCat in
/-- The Morita bicategory over a commutative ring `k`: its objects are the `k`-algebras, its
1-cells `A ⟶ B` the `(A, B)`-bimodules and its 2-cells the maps of bimodules. The composite of
`M : A ⟶ B` and `N : B ⟶ C` is the relative tensor product `M ⊗_B N`, the identity of `A` is
`A` as a bimodule over itself, and the associator and the unitors are the isomorphisms
`(M ⊗_B N) ⊗_C P ≅ M ⊗_B (N ⊗_C P)`, `A ⊗_A M ≅ M` and `M ⊗_B B ≅ M`. The tensor product
over `k` of algebras, of bimodules and of maps of bimodules is `Morita.Alg2.tensor`.

Convention: the algebras are over any commutative ring `k`; the composite of `M : A ⟶ B` and `N : B ⟶ C` in the 2-category `Alg` is the relative tensor product `M ⊗_B N` (Definition 2.1.3 of the source), and the identity of `A` is `A` as a bimodule over itself.

See more: dsps-dualizable-tensor-categories p.37
See more: dsps-dualizable-tensor-categories p.37
See more: schommer-pries-thesis-2d-extended-tqft p.264 -/
instance bicategory : Bicategory.{u, u + 1} (Alg2.{u} k) where
  Hom A B := BimoduleCat k A B
  id A := BimoduleCat.of (Bimodule.regular k A)
  comp M N := tensorObj M N
  homCategory A B := BimoduleCat.category
  whiskerLeft M _ _ f := whiskerLeft M f
  whiskerRight f N := whiskerRight f N
  associator := associator
  leftUnitor := leftUnitor
  rightUnitor := rightUnitor
  whiskerLeft_id M N := by ext x y; rfl
  whiskerLeft_comp M _ _ _ f g := by ext x y; rfl
  id_whiskerLeft {A B M N} f := by
    ext a x
    have h := Bimodule.tmul_rsmul (s := Bimodule.regular k A) (t := N.str) a 1 (f x)
    simp only [Bimodule.regular_rsmul_apply, unop_op, one_mul] at h
    exact h.trans (congrArg _ (f.map_lsmul a x).symm)
  comp_whiskerLeft M N _ _ f := by ext x y z; rfl
  id_whiskerRight M N := by ext x y; rfl
  comp_whiskerRight f g N := by ext x y; rfl
  whiskerRight_id {A B M N} f := by
    ext x b
    have h := Bimodule.tmul_rsmul (s := N.str) (t := Bimodule.regular k B) b (f x) 1
    simp only [Bimodule.regular_lsmul_apply, mul_one] at h
    exact h.symm.trans (congrArg (Bimodule.tmul _ _ · 1) (f.map_rsmul (op b) x).symm)
  whiskerRight_comp f N P := by ext x y z; rfl
  whisker_assoc M _ _ f P := by ext x y z; rfl
  whisker_exchange f g := by ext x y; rfl
  pentagon M N P Q := by ext x y z w; rfl
  triangle M N := by
    ext x b y
    exact (Bimodule.tmul_rsmul b x y).symm

variable {A B : Alg2.{u} k}

instance instFunLike (M N : A ⟶ B) : FunLike (M ⟶ N) M.carrier N.carrier :=
  BimoduleCat.instFunLike M N

instance instLinearMapClass (M N : A ⟶ B) : LinearMapClass (M ⟶ N) k M.carrier N.carrier :=
  BimoduleCat.instLinearMapClass M N

end Alg2

end Morita
