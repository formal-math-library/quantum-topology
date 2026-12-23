/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Subfactor.Connection.TensorIso
import Mathlib.CategoryTheory.Monoidal.Transport
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# The monoidal category of the connections of a graph to itself

The connections of a string graph `K` to itself form a category `Subfactor.ConnCat K` whose
morphisms are the morphisms of their sectors (`Subfactor.Connection.toSect`), so that the sector
functor `Subfactor.ConnCat.toSect K` is full and faithful by construction.  The product of
connections and the identity connection make it a monoidal category: the structure is carried
back from the monoidal category of sectors along the isomorphisms
`Subfactor.Connection.tensorIso` and `Subfactor.Connection.unitIso`, and the sector functor is
monoidal with exactly these isomorphisms as its structure morphisms.

## Main definitions

* `Subfactor.ConnCat K`: the category of the connections of `K` to itself.
* `Subfactor.ConnCat.toSect K`: the sector functor, full, faithful, additive, linear, monoidal.
* `Subfactor.ConnCat.inducingData K`: the data that carries the monoidal structure back.
-/

open CategoryTheory MonoidalCategory

namespace Subfactor

/-- The category of the connections of `K` to itself: the morphisms are the morphisms of their
sectors. -/
def ConnCat (K : StringGraph) : Type 1 :=
  InducedCategory (Sect ℂ K.Alg) (Connection.toSect (K := K))

namespace ConnCat

open Connection

variable (K : StringGraph)

/-- The category structure of the connections: a morphism is a morphism of the sectors. -/
noncomputable instance : Category (ConnCat K) :=
  inferInstanceAs (Category (InducedCategory (Sect ℂ K.Alg) (Connection.toSect (K := K))))

/-- The morphisms of two connections form an abelian group, that of the morphisms of their
sectors. -/
noncomputable instance : Preadditive (ConnCat K) :=
  inferInstanceAs (Preadditive (InducedCategory (Sect ℂ K.Alg) (Connection.toSect (K := K))))

/-- The morphisms of two connections form a complex vector space, that of the morphisms of their
sectors. -/
noncomputable instance : Linear ℂ (ConnCat K) :=
  inferInstanceAs (Linear ℂ (InducedCategory (Sect ℂ K.Alg) (Connection.toSect (K := K))))

/-- The sector functor: a connection goes to its sector, a morphism to itself. -/
noncomputable def toSect : ConnCat K ⥤ Sect ℂ K.Alg :=
  inducedFunctor (Connection.toSect (K := K))

/-- The sector functor is faithful. -/
instance : (toSect K).Faithful :=
  inferInstanceAs (inducedFunctor (Connection.toSect (K := K))).Faithful

/-- The sector functor is full. -/
instance : (toSect K).Full :=
  inferInstanceAs (inducedFunctor (Connection.toSect (K := K))).Full

/-- The sector functor is additive. -/
instance : (toSect K).Additive :=
  inferInstanceAs (inducedFunctor (Connection.toSect (K := K))).Additive

/-- The sector functor is linear. -/
instance : (toSect K).Linear ℂ :=
  inferInstanceAs ((inducedFunctor (Connection.toSect (K := K))).Linear ℂ)

/-- The tensor product of connections is their product, the unit is the identity connection; the
whiskerings, the associator and the unitors are those of the sectors, carried over by the
isomorphisms of the sector of a product with the tensor product of the sectors. -/
noncomputable instance : MonoidalCategoryStruct (ConnCat K) where
  tensorObj γ δ := Connection.comp γ δ
  tensorUnit := Connection.one K
  whiskerLeft γ {δ₁ δ₂} f := InducedCategory.homMk
    ((tensorIso γ δ₁).inv ≫ (Connection.toSect γ ◁ f.hom) ≫ (tensorIso γ δ₂).hom)
  whiskerRight {γ₁ γ₂} f δ := InducedCategory.homMk
    ((tensorIso γ₁ δ).inv ≫ (f.hom ▷ Connection.toSect δ) ≫ (tensorIso γ₂ δ).hom)
  associator γ δ ε := InducedCategory.isoMk
    ((((tensorIso (Connection.comp γ δ) ε).symm ≪≫ ((tensorIso γ δ).symm ⊗ᵢ Iso.refl _)) ≪≫
      α_ (Connection.toSect γ) (Connection.toSect δ) (Connection.toSect ε) ≪≫
      ((Iso.refl _ ⊗ᵢ tensorIso δ ε) ≪≫ tensorIso γ (Connection.comp δ ε))))
  leftUnitor γ := InducedCategory.isoMk
    (((tensorIso (Connection.one K) γ).symm ≪≫ ((unitIso K).symm ⊗ᵢ Iso.refl _)) ≪≫
      λ_ (Connection.toSect γ))
  rightUnitor γ := InducedCategory.isoMk
    (((tensorIso γ (Connection.one K)).symm ≪≫ (Iso.refl _ ⊗ᵢ (unitIso K).symm)) ≪≫
      ρ_ (Connection.toSect γ))

/-- The data that makes the sector functor monoidal: the isomorphisms of the tensor product of
the sectors of two connections with the sector of their product, and of the unit sector with the
sector of the identity connection. -/
noncomputable def inducingData : Monoidal.InducingFunctorData (toSect K) where
  μIso γ δ := tensorIso γ δ
  εIso := unitIso K
  whiskerLeft_eq _ _ _ _ := rfl
  whiskerRight_eq _ _ := rfl
  tensorHom_eq {γ₁ δ₁ γ₂ δ₂} f g := by
    show (toSect K).map (f ▷ γ₂ ≫ δ₁ ◁ g) = _
    rw [Functor.map_comp]
    show ((tensorIso γ₁ γ₂).inv ≫ (f.hom ▷ Connection.toSect γ₂) ≫ (tensorIso δ₁ γ₂).hom) ≫
        ((tensorIso δ₁ γ₂).inv ≫ (Connection.toSect δ₁ ◁ g.hom) ≫ (tensorIso δ₁ δ₂).hom) =
      (tensorIso γ₁ γ₂).inv ≫ (f.hom ⊗ₘ g.hom) ≫ (tensorIso δ₁ δ₂).hom
    rw [tensorHom_def]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  associator_eq _ _ _ := rfl
  leftUnitor_eq _ := rfl
  rightUnitor_eq _ := rfl

/-- **The monoidal category of the connections of a graph to itself.** -/
noncomputable instance : MonoidalCategory (ConnCat K) :=
  Monoidal.induced (toSect K) (inducingData K)

/-- The sector functor is monoidal. -/
noncomputable instance : (toSect K).Monoidal :=
  Monoidal.fromInducedMonoidal (toSect K) (inducingData K)

end ConnCat

end Subfactor
