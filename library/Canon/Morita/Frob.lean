/-
The bicategory of separable symmetric Frobenius algebras and compatible Morita contexts.
-/
import Canon.Frobenius.Separable
import Canon.Lemmas.FurtherTheorems.FrobeniusTheories.FrobeniusElement
import Canon.Morita.ContextCoherence

/-!
# The bicategory `Frob`

Let `k` be a commutative ring. The separable symmetric Frobenius algebras over `k`, the Morita
contexts between them that are compatible with the Frobenius elements and the Frobenius forms, and
the isomorphisms of Morita contexts form a bicategory.

## Main definitions

* `Morita.Frob k`: the objects of `Frob`, the separable symmetric Frobenius algebras
  `(A, e, λ)` over `k`.
* `Morita.Frob.Hom X Y`: the 1-morphisms of `Frob`, the Morita contexts between the two
  algebras that are compatible with the Frobenius elements and the Frobenius forms.
* `Morita.Frob.homCategory`: the category of 1-morphisms between two objects of `Frob`, whose
  morphisms are the isomorphisms of Morita contexts.
* `Morita.Frob.bicategory`: the bicategory `Frob`.
-/

universe u

open CategoryTheory FurtherTheorems.SeparableFrobenius

open FurtherTheorems.FrobeniusTheories (isFrobeniusCompatible_of_isCompatible)

open scoped TensorProduct

namespace Morita

/-- An object of `Frob`: a *separable symmetric Frobenius algebra* over a commutative ring `k`,
a triple `(A, e, λ)` in which `A` is a separable `k`-algebra and `(A, e, λ)` is a symmetric
Frobenius algebra with Frobenius element `e` in `A ⊗ A` and Frobenius form `λ : A → k`.

See more: schommer-pries-thesis-2d-extended-tqft p.265 -/
structure Frob (k : Type u) [CommRing k] where
  /-- The algebra `A`. -/
  A : Alg2.{u} k
  /-- The Frobenius element `e` of `A ⊗ A`. -/
  e : A.carrier ⊗[k] A.carrier
  /-- The Frobenius form `λ : A → k`. -/
  form : A.carrier →ₗ[k] k
  /-- `A` is a separable `k`-algebra. -/
  separable : Frobenius.IsSeparableAlgebra k A.carrier
  /-- `(A, e, λ)` is a symmetric Frobenius algebra. -/
  frobenius : Frobenius.IsSymmetricFrobeniusTriple form e

namespace Frob

variable {k : Type u} [CommRing k]

/-- A 1-morphism of `Frob` from `(A, e_A, λ_A)` to `(B, e_B, λ_B)`: a Morita context `f` between
`A` and `B` that is compatible with the two symmetric Frobenius algebras, `f_* e_A = e_B` and
`f_* λ_A = λ_B`.

See more: schommer-pries-thesis-2d-extended-tqft p.265 -/
structure Hom (X Y : Frob k) where
  /-- The Morita context between the two algebras. -/
  f : Context X.A Y.A
  /-- The Morita context is compatible with the two symmetric Frobenius algebras. -/
  compatible : IsFrobeniusCompatible f X.e X.form Y.e Y.form

/-- The category of 1-morphisms of `Frob` from `X` to `Y`: its morphisms are the isomorphisms
of Morita contexts, with the identity isomorphisms as identities and the composite of
isomorphisms as composition. -/
instance homCategory (X Y : Frob k) : Category (Hom X Y) where
  Hom F G := F.f ≅ G.f
  id F := Iso.refl F.f
  comp a b := a ≪≫ b
  id_comp a := Iso.refl_trans a
  comp_id a := Iso.trans_refl a
  assoc a b c := Iso.trans_assoc a b c

/-- Every 2-morphism of `Frob` is an isomorphism. -/
def Hom.isoMk {X Y : Frob k} {F G : Hom X Y} (a : F.f ≅ G.f) : F ≅ G where
  hom := a
  inv := a.symm
  hom_inv_id := a.self_symm_id
  inv_hom_id := a.symm_self_id

/-- The bicategory `Frob` of separable symmetric Frobenius algebras over a commutative ring
`k`. Its objects are the separable symmetric Frobenius algebras `(A, e, λ)`; its 1-morphisms
are the Morita contexts `f` with `f_* e_A = e_B` and `f_* λ_A = λ_B`; its 2-morphisms are the
isomorphisms of Morita contexts. The identity of `A` is the identity Morita context, the
composite of `(M, N, ε, η)` from `A` to `B` and `(M', N', ε', η')` from `B` to `C` is the
Morita context on `M' ⊗_B M` and `N ⊗_B N'`, 2-morphisms are composed and tensored
componentwise, and the associator and the unitors are the canonical isomorphisms of iterated
tensor products.

Convention: this is the underlying bicategory of `Frob`; the symmetric monoidal structure of the page (tensor product over `k`, unit `k`, exchange of factors) is not part of this declaration.

See more: schommer-pries-thesis-2d-extended-tqft p.265
See more: schommer-pries-thesis-2d-extended-tqft p.265 -/
instance bicategory : Bicategory.{u, u + 1} (Frob.{u} k) where
  Hom X Y := Hom X Y
  id X := ⟨Context.refl X.A, isFrobeniusCompatible_of_isCompatible X.frobenius X.frobenius
    (Context.isCompatible_refl X.frobenius.symmetric)⟩
  comp {X Y Z} F G := ⟨F.f.comp G.f, isFrobeniusCompatible_of_isCompatible X.frobenius Z.frobenius
    (F.compatible.form.comp Y.frobenius.symmetric Z.frobenius.symmetric G.compatible.form)⟩
  homCategory X Y := homCategory X Y
  whiskerLeft F _ _ β := Context.compIso (Iso.refl F.f) β
  whiskerRight α G := Context.compIso α (Iso.refl G.f)
  associator F G H := Hom.isoMk (Context.assoc F.f G.f H.f)
  leftUnitor F := Hom.isoMk (Context.leftUnitor F.f)
  rightUnitor F := Hom.isoMk (Context.rightUnitor F.f)
  whiskerLeft_id F G := Iso.ext (Context.compMap_id F.f G.f)
  whiskerLeft_comp F _ _ _ β γ := Iso.ext (Context.compMap_id_left_comp F.f β.hom γ.hom)
  id_whiskerLeft β := Iso.ext (Context.compMap_refl_left β.hom)
  comp_whiskerLeft F G _ _ β := Iso.ext (Context.compMap_comp_left F.f G.f β.hom)
  id_whiskerRight F G := Iso.ext (Context.compMap_id F.f G.f)
  comp_whiskerRight α β G := Iso.ext (Context.compMap_comp_id_right α.hom β.hom G.f)
  whiskerRight_id α := Iso.ext (Context.compMap_refl_right α.hom)
  whiskerRight_comp α G H := Iso.ext (Context.compMap_comp_right α.hom G.f H.f)
  whisker_assoc F _ _ β H := Iso.ext (Context.compMap_compMap_assoc F.f β.hom H.f)
  whisker_exchange α β := Iso.ext (Context.compMap_exchange α.hom β.hom)
  pentagon F G H K := Iso.ext (Context.pentagon F.f G.f H.f K.f)
  triangle F G := Iso.ext (Context.triangle F.f G.f)

end Frob

end Morita
