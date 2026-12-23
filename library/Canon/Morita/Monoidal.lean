/-
The monoidal product of the Morita bicategory: the tensor product over the ground ring.
-/
import Mathlib.CategoryTheory.Bicategory.Product
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
import Canon.Lemmas.Morita.Alg2
import Canon.Morita.TensorInterchange

/-!
# The monoidal product of the Morita bicategory

Let `k` be a commutative ring. The tensor product over `k` of algebras, of bimodules and of maps
of bimodules is a homomorphism of bicategories `Morita.Alg2.tensor : Alg2 k × Alg2 k ⥤ᵖ Alg2 k`:

* on objects, `(A, A') ↦ A ⊗[k] A'`;
* on 1-cells, `(M, M') ↦ M ⊗[k] M'`, an `(A ⊗[k] A', B ⊗[k] B')`-bimodule;
* on 2-cells, `(f, f') ↦ f ⊗ f'`;
* its structure isomorphisms are `A ⊗[k] A' ≅ A ⊗[k] A'` (the identity) and the interchange
  `(M ⊗_B N) ⊗[k] (M' ⊗_{B'} N') ≅ (M ⊗[k] M') ⊗_{B ⊗ B'} (N ⊗[k] N')`.
-/

universe u

open scoped TensorProduct
open CategoryTheory Bicategory MulOpposite

namespace Morita

namespace Alg2

open Bimodule

variable {k : Type u} [CommRing k] {A B C A' B' C' : Alg2.{u} k}

/-- The tensor product `A ⊗[k] A'` of two `k`-algebras, as an object of the Morita
bicategory. -/
abbrev tensorObj (A A' : Alg2.{u} k) : Alg2.{u} k :=
  of k (A ⊗[k] A')

/-- The tensor product `M ⊗[k] M'` of an `(A, B)`-bimodule and an `(A', B')`-bimodule, as a
1-cell `A ⊗[k] A' ⟶ B ⊗[k] B'` of the Morita bicategory. -/
abbrev tensorHom (M : A ⟶ B) (M' : A' ⟶ B') : tensorObj A A' ⟶ tensorObj B B' :=
  BimoduleCat.of (M.str.extTensor M'.str)

/-- The tensor product `f ⊗ f'` of two maps of bimodules. -/
def tensorHom₂ {M N : A ⟶ B} {M' N' : A' ⟶ B'} (f : M ⟶ N) (f' : M' ⟶ N') :
    tensorHom M M' ⟶ tensorHom N N' :=
  BimoduleCat.Hom.mk' (TensorProduct.map (BimoduleCat.Hom.toLinearMap f)
    (BimoduleCat.Hom.toLinearMap f')) (extTensor_map_isHom f.2 f'.2)

/-- The tensor product over `k` of the identity 1-cells of `A` and `A'` is the identity 1-cell
of `A ⊗[k] A'`. -/
def tensorId (A A' : Alg2.{u} k) : tensorHom (𝟙 A) (𝟙 A') ≅ 𝟙 (tensorObj A A') :=
  BimoduleCat.isoMk (LinearEquiv.refl k (A ⊗[k] A')) extTensor_regular_isHom

/-- The interchange isomorphism
`(M ⊗_B N) ⊗[k] (M' ⊗_{B'} N') ≅ (M ⊗[k] M') ⊗_{B ⊗ B'} (N ⊗[k] N')` of bimodules. -/
def tensorComp (M : A ⟶ B) (N : B ⟶ C) (M' : A' ⟶ B') (N' : B' ⟶ C') :
    tensorHom (M ≫ N) (M' ≫ N') ≅ tensorHom M M' ≫ tensorHom N N' :=
  BimoduleCat.isoMk (Tensor.tensorComm M.str M'.str N.str N'.str).symm
    (Tensor.tensorComm_isHom M.str M'.str N.str N'.str).symm

theorem tensorHom₂_id (M : A ⟶ B) (M' : A' ⟶ B') :
    tensorHom₂ (𝟙 M) (𝟙 M') = 𝟙 (tensorHom M M') := by
  ext x x'; rfl

theorem tensorHom₂_comp {M N P : A ⟶ B} {M' N' P' : A' ⟶ B'} (f : M ⟶ N) (g : N ⟶ P)
    (f' : M' ⟶ N') (g' : N' ⟶ P') :
    tensorHom₂ (f ≫ g) (f' ≫ g') = tensorHom₂ f f' ≫ tensorHom₂ g g' := by
  ext x x'; rfl

theorem tensorHom₂_whiskerLeft (M : A ⟶ B) {N P : B ⟶ C} (f : N ⟶ P) (M' : A' ⟶ B')
    {N' P' : B' ⟶ C'} (f' : N' ⟶ P') :
    tensorHom₂ (M ◁ f) (M' ◁ f') =
      (tensorComp M N M' N').hom ≫ tensorHom M M' ◁ tensorHom₂ f f' ≫
        (tensorComp M P M' P').inv := by
  ext x y x' y'; rfl

theorem tensorHom₂_whiskerRight {M N : A ⟶ B} (f : M ⟶ N) (P : B ⟶ C) {M' N' : A' ⟶ B'}
    (f' : M' ⟶ N') (P' : B' ⟶ C') :
    tensorHom₂ (f ▷ P) (f' ▷ P') =
      (tensorComp M P M' P').hom ≫ tensorHom₂ f f' ▷ tensorHom P P' ≫
        (tensorComp N P N' P').inv := by
  ext x y x' y'; rfl

theorem tensorHom₂_associator {D D' : Alg2.{u} k} (M : A ⟶ B) (N : B ⟶ C) (P : C ⟶ D)
    (M' : A' ⟶ B') (N' : B' ⟶ C') (P' : C' ⟶ D') :
    tensorHom₂ (α_ M N P).hom (α_ M' N' P').hom =
      (tensorComp (M ≫ N) P (M' ≫ N') P').hom ≫ (tensorComp M N M' N').hom ▷ tensorHom P P' ≫
        (α_ (tensorHom M M') (tensorHom N N') (tensorHom P P')).hom ≫
          tensorHom M M' ◁ (tensorComp N P N' P').inv ≫
            (tensorComp M (N ≫ P) M' (N' ≫ P')).inv := by
  ext x y z x' y' z'; rfl

theorem tensorHom₂_leftUnitor (M : A ⟶ B) (M' : A' ⟶ B') :
    tensorHom₂ (λ_ M).hom (λ_ M').hom =
      (tensorComp (𝟙 A) M (𝟙 A') M').hom ≫ (tensorId A A').hom ▷ tensorHom M M' ≫
        (λ_ (tensorHom M M')).hom := by
  ext a x a' x'; rfl

theorem tensorHom₂_rightUnitor (M : A ⟶ B) (M' : A' ⟶ B') :
    tensorHom₂ (ρ_ M).hom (ρ_ M').hom =
      (tensorComp M (𝟙 B) M' (𝟙 B')).hom ≫ tensorHom M M' ◁ (tensorId B B').hom ≫
        (ρ_ (tensorHom M M')).hom := by
  ext x b x' b'; rfl

variable (k) in
/-- The monoidal product of the Morita bicategory `Alg2 k`: the homomorphism of bicategories
`Alg2 k × Alg2 k ⥤ᵖ Alg2 k` given by the tensor product over `k` of algebras, of bimodules and of
maps of bimodules.

Convention: this is the monoidal product of Definition A.1 alone, as a homomorphism of bicategories out of the product `Alg2 k × Alg2 k`; the bicategory itself is `Morita.Alg2.bicategory`, and the unit object, the associativity and unit equivalences and the symmetry of the monoidal structure are further structure, not part of this declaration.

See more: bdsv-modular-categories-bordism p.57 -/
def tensor : Alg2.{u} k × Alg2.{u} k ⥤ᵖ Alg2.{u} k where
  obj X := tensorObj X.1 X.2
  map f := tensorHom f.1 f.2
  map₂ η := tensorHom₂ η.1 η.2
  mapId X := tensorId X.1 X.2
  mapComp f g := tensorComp f.1 g.1 f.2 g.2
  map₂_id f := tensorHom₂_id f.1 f.2
  map₂_comp η θ := tensorHom₂_comp η.1 θ.1 η.2 θ.2
  map₂_whisker_left f _ _ η := tensorHom₂_whiskerLeft f.1 η.1 f.2 η.2
  map₂_whisker_right η h := tensorHom₂_whiskerRight η.1 h.1 η.2 h.2
  map₂_associator f g h := tensorHom₂_associator f.1 g.1 h.1 f.2 g.2 h.2
  map₂_left_unitor f := tensorHom₂_leftUnitor f.1 f.2
  map₂_right_unitor f := tensorHom₂_rightUnitor f.1 f.2

end Alg2

end Morita
