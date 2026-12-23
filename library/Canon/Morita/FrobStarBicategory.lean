/-
The bicategory of stellar separable symmetric Frobenius algebras.
-/
import Canon.Lemmas.Morita.Compatible
import Canon.Morita.FrobStar
import Canon.Morita.StellarComp

/-!
# The bicategory `Frob*`

Let `k` be a commutative ring. The stellar separable symmetric Frobenius algebras over `k`,
their 1-morphisms and the 2-morphisms of stellar algebras between these form a bicategory.

## Main definitions

* `Morita.FrobStar.Hom.id`, `Morita.FrobStar.Hom.comp`: the identity 1-morphism and the
  composite of two 1-morphisms of `Frob*`.
* `Morita.FrobStar.homCategory`: the category of 1-morphisms between two objects of `Frob*`,
  whose morphisms are the 2-morphisms of stellar algebras.
* `Morita.FrobStar.bicategory`: the bicategory `Frob*`.
-/

universe u

open CategoryTheory

namespace Morita

namespace FrobStar

variable {k : Type u} [CommRing k]

/-- The identity 1-morphism of an object of `Frob*`: the identity 1-morphism of its stellar
algebra, whose Morita context is the identity context. -/
def Hom.id (X : FrobStar k) : Hom X X :=
  { Stellar.Hom.id X.stellar with
    compatible := Context.isCompatible_refl X.frobenius.symmetric }

/-- The composite of two 1-morphisms of `Frob*`: the composite of the 1-morphisms of stellar
algebras, whose Morita context is the composite of the two Morita contexts. -/
def Hom.comp {X Y Z : FrobStar k} (F : Hom X Y) (G : Hom Y Z) : Hom X Z :=
  { F.toHom.comp G.toHom with
    compatible := Context.IsCompatible.comp Y.frobenius.symmetric Z.frobenius.symmetric
      F.compatible G.compatible }

/-- The category of 1-morphisms of `Frob*` from `X` to `Y`: its morphisms are the 2-morphisms
of stellar algebras, with the identity isomorphisms of Morita contexts as identities and the
composite of isomorphisms of Morita contexts as composition. -/
instance homCategory (X Y : FrobStar k) : Category (Hom X Y) where
  Hom F G := Stellar.Hom₂ F.toHom G.toHom
  id F := Stellar.Hom₂.id F.toHom
  comp a b := a.comp b
  id_comp a := Stellar.Hom₂.ext (Iso.refl_trans a.α)
  comp_id a := Stellar.Hom₂.ext (Iso.trans_refl a.α)
  assoc a b c := Stellar.Hom₂.ext (Iso.trans_assoc a.α b.α c.α)

/-- Every 2-morphism of `Frob*` is an isomorphism. -/
def Hom.isoMk {X Y : FrobStar k} {F G : Hom X Y} (a : Stellar.Hom₂ F.toHom G.toHom) : F ≅ G where
  hom := a
  inv := a.symm
  hom_inv_id := Stellar.Hom₂.ext a.α.self_symm_id
  inv_hom_id := Stellar.Hom₂.ext a.α.symm_self_id

/-- The bicategory `Frob*` of stellar separable symmetric Frobenius algebras over a commutative
ring `k`. Its objects are the stellar separable symmetric Frobenius algebras
`(A, s, σ, e, λ)`; its 1-morphisms are the 1-morphisms `(f, φ)` of stellar algebras whose
Morita context `f` is compatible with the Frobenius forms; its 2-morphisms are the 2-morphisms
of stellar algebras.

Convention: the notion is the 2-category (bicategory) of the page, as in the source's Theorem 3.54, which calls `Frob*` a 2-category and states an equivalence of bicategories; the symmetric monoidal structure named in Definition 3.82 is further structure and is not part of this declaration. The source composes its cells "in the obvious way": here identities, composites, associator and unitors are those of Morita contexts, `(f, φ)` then `(g, ψ)` carrying `(g ∘ f)_*s_A ≅ g_*(f_*s_A) → g_*s_B → s_C`.

See more: schommer-pries-thesis-2d-extended-tqft p.273
See more: schommer-pries-thesis-2d-extended-tqft p.257
See more: schommer-pries-thesis-2d-extended-tqft p.273 -/
instance bicategory : Bicategory.{u, u + 1} (FrobStar.{u} k) where
  Hom X Y := Hom X Y
  id X := Hom.id X
  comp F G := F.comp G
  homCategory X Y := homCategory X Y
  whiskerLeft F _ _ β :=
    ⟨Context.compIso (Iso.refl F.f) β.α,
      Context.transferMapLeft_compMap_id_left F.f β.α.hom F.φ.hom β.map_comp_φ⟩
  whiskerRight α G :=
    ⟨Context.compIso α.α (Iso.refl G.f),
      Context.transferMapLeft_compMap_id_right α.α.hom G.f α.map_comp_φ G.φ.hom⟩
  associator F G H :=
    Hom.isoMk ⟨Context.assoc F.f G.f H.f,
      Context.transferMapLeft_assoc F.f G.f H.f F.φ.hom G.φ.hom H.φ.hom⟩
  leftUnitor F :=
    Hom.isoMk ⟨Context.leftUnitor F.f, Context.transferMapLeft_leftUnitor F.f F.φ.hom⟩
  rightUnitor F :=
    Hom.isoMk ⟨Context.rightUnitor F.f, Context.transferMapLeft_rightUnitor F.f F.φ.hom⟩
  whiskerLeft_id F G := Stellar.Hom₂.ext (Iso.ext (Context.compMap_id F.f G.f))
  whiskerLeft_comp F _ _ _ β γ :=
    Stellar.Hom₂.ext (Iso.ext (Context.compMap_id_left_comp F.f β.α.hom γ.α.hom))
  id_whiskerLeft β := Stellar.Hom₂.ext (Iso.ext (Context.compMap_refl_left β.α.hom))
  comp_whiskerLeft F G _ _ β :=
    Stellar.Hom₂.ext (Iso.ext (Context.compMap_comp_left F.f G.f β.α.hom))
  id_whiskerRight F G := Stellar.Hom₂.ext (Iso.ext (Context.compMap_id F.f G.f))
  comp_whiskerRight α β G :=
    Stellar.Hom₂.ext (Iso.ext (Context.compMap_comp_id_right α.α.hom β.α.hom G.f))
  whiskerRight_id α := Stellar.Hom₂.ext (Iso.ext (Context.compMap_refl_right α.α.hom))
  whiskerRight_comp α G H :=
    Stellar.Hom₂.ext (Iso.ext (Context.compMap_comp_right α.α.hom G.f H.f))
  whisker_assoc F _ _ β H :=
    Stellar.Hom₂.ext (Iso.ext (Context.compMap_compMap_assoc F.f β.α.hom H.f))
  whisker_exchange α β := Stellar.Hom₂.ext (Iso.ext (Context.compMap_exchange α.α.hom β.α.hom))
  pentagon F G H K := Stellar.Hom₂.ext (Iso.ext (Context.pentagon F.f G.f H.f K.f))
  triangle F G := Stellar.Hom₂.ext (Iso.ext (Context.triangle F.f G.f))

end FrobStar

end Morita
