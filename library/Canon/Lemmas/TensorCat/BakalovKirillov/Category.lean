/-
The categories of modular functors with a given ribbon structure, in the two forms.
-/
import Canon.Lemmas.TensorCat.BakalovKirillov.Basic

/-!
# The categories of modular functors with a given ribbon structure

A morphism of modular functors is an isomorphism of all their data: natural isomorphisms of the
spaces, compatible with the actions of morphisms of surfaces, disjoint unions, gluings and standard
spheres.  This file defines the two categories which are compared in
`Canon.Lemmas.TensorCat.BakalovKirillov.Proofs.Equivalence`.

## Main definitions

* `TensorCat.ExtendedModularFunctor.surfaceFunctor`: the part of a modular functor extended by `C`
  which does not involve gluing and spheres.
* `TensorCat.BakalovKirillov.SurfaceIso F G`: the isomorphisms of the spaces of surfaces.
* `TensorCat.ExtendedModularFunctor.category`: the modular functors extended by `C`.
* `TensorCat.BakalovKirillov.RibbonFunctor θ`: the modular functors of Bakalov and Kirillov which
  induce the ribbon structure `θ`, with their category.
-/

universe v u

open CategoryTheory MonoidalCategory
open BordismB BordismB.ParametrizedSurface
open scoped TensorProduct

noncomputable section

namespace TensorCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]

namespace BakalovKirillov

/-- An **isomorphism of the spaces of labelled surfaces**: natural isomorphisms, compatible with
the actions of morphisms, the empty surface and disjoint unions. -/
@[ext]
structure SurfaceIso (F G : SurfaceFunctor C) where
  /-- The natural isomorphism of the spaces of a surface. -/
  app (S : ParametrizedSurface) : F.space S ≅ G.space S
  /-- It is compatible with morphisms of surfaces. -/
  map_app {S T : ParametrizedSurface} (f : Morphism S T) (l : T.index → C)
    (x : (F.space S).obj fun i => l (f.perm i)) :
    (app T).hom.app l (F.map f l x) = G.map f l ((app S).hom.app _ x)
  /-- It is the identity on the ground field for the empty surface. -/
  emptyIso_app (E : ParametrizedSurface) [IsEmpty E.surface.carrier] (l : E.index → C)
    (x : (F.space E).obj l) : G.emptyIso E l ((app E).hom.app l x) = F.emptyIso E l x
  /-- It is compatible with disjoint unions. -/
  unionIso_app {S T X : ParametrizedSurface} (P : Union S T X) (l : S.index → C) (m : T.index → C)
    (x : (F.space X).obj (P.labels l m)) :
    G.unionIso P l m ((app X).hom.app _ x) =
      TensorProduct.map ((app S).hom.app l).hom.hom ((app T).hom.app m).hom.hom
        (F.unionIso P l m x)

namespace SurfaceIso

/-- The identity. -/
@[simps]
def refl (F : SurfaceFunctor C) : SurfaceIso F F where
  app S := Iso.refl (F.space S)
  map_app _ _ _ := rfl
  emptyIso_app _ _ _ _ := rfl
  unionIso_app P l m x := (LinearMap.congr_fun TensorProduct.map_id (F.unionIso P l m x)).symm

/-- Composites. -/
@[simps]
def trans {F G H : SurfaceFunctor C} (φ : SurfaceIso F G) (ψ : SurfaceIso G H) :
    SurfaceIso F H where
  app S := φ.app S ≪≫ ψ.app S
  map_app {S T} f l x := (congrArg ((ψ.app T).hom.app l) (φ.map_app f l x)).trans
    (ψ.map_app f l ((φ.app S).hom.app _ x))
  emptyIso_app E _ l x := (ψ.emptyIso_app E l ((φ.app E).hom.app l x)).trans
    (φ.emptyIso_app E l x)
  unionIso_app {S T X} P l m x := by
    refine (ψ.unionIso_app P l m ((φ.app X).hom.app _ x)).trans ?_
    rw [φ.unionIso_app P l m x]
    exact (LinearMap.congr_fun (TensorProduct.map_comp _ _ _ _) (F.unionIso P l m x)).symm

variable {F G : SurfaceFunctor C} (φ : SurfaceIso F G)

/-- The inverse natural isomorphism is a right inverse on elements. -/
theorem hom_inv_apply (S : ParametrizedSurface) (l : S.index → C) (x : (G.space S).obj l) :
    (φ.app S).hom.app l ((φ.app S).inv.app l x) = x := by
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, Iso.inv_hom_id, NatTrans.id_app,
    ConcreteCategory.id_apply]

/-- The inverse natural isomorphism is a left inverse on elements. -/
theorem inv_hom_apply (S : ParametrizedSurface) (l : S.index → C) (x : (F.space S).obj l) :
    (φ.app S).inv.app l ((φ.app S).hom.app l x) = x := by
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, Iso.hom_inv_id, NatTrans.id_app,
    ConcreteCategory.id_apply]

/-- Naturality on elements. -/
theorem app_map {S : ParametrizedSurface} {l l' : S.index → C} (η : l ⟶ l')
    (x : (F.space S).obj l) :
    (φ.app S).hom.app l' ((F.space S).map η x) = (G.space S).map η ((φ.app S).hom.app l x) := by
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, NatTrans.naturality]

/-- The inverse. -/
@[simps]
def symm : SurfaceIso G F where
  app S := (φ.app S).symm
  map_app {S T} f l x := by
    refine Eq.trans (congrArg ((φ.app T).inv.app l) ?_)
      (φ.inv_hom_apply T l (F.map f l ((φ.app S).inv.app _ x)))
    rw [φ.map_app, φ.hom_inv_apply]
  emptyIso_app E _ l x := by
    refine Eq.trans (φ.emptyIso_app E l ((φ.app E).inv.app l x)).symm ?_
    rw [φ.hom_inv_apply]
  unionIso_app {S T X} P l m x := by
    have h := φ.unionIso_app P l m ((φ.app X).inv.app _ x)
    rw [φ.hom_inv_apply] at h
    rw [h, TensorProduct.map_map]
    have hS : ((φ.app S).symm.hom.app l).hom.hom ∘ₗ ((φ.app S).hom.app l).hom.hom =
        LinearMap.id := LinearMap.ext (φ.inv_hom_apply S l)
    have hT : ((φ.app T).symm.hom.app m).hom.hom ∘ₗ ((φ.app T).hom.app m).hom.hom =
        LinearMap.id := LinearMap.ext (φ.inv_hom_apply T m)
    rw [hS, hT, TensorProduct.map_id]
    rfl

end SurfaceIso

end BakalovKirillov

section Extended

variable [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {hθ : IsRibbon θ} {hC : IsSemisimple C ∧ Finite (SimpleClass C)}

namespace ExtendedModularFunctor

/-- The part of a modular functor extended by `C` which does not involve gluing and spheres. -/
abbrev surfaceFunctor (τ : ExtendedModularFunctor C θ hθ hC) :
    BakalovKirillov.SurfaceFunctor C where
  space := τ.space
  map := τ.map
  map_natural := τ.map_natural
  map_id := τ.map_id
  map_comp := τ.map_comp
  space_update_add := τ.space_update_add
  space_update_smul := τ.space_update_smul
  anomaly := τ.anomaly
  map_addWeight := τ.map_addWeight
  emptyIso := τ.emptyIso
  emptyIso_map := τ.emptyIso_map
  unionIso := τ.unionIso
  unionIso_natural := τ.unionIso_natural
  unionIso_map := τ.unionIso_map
  unionIso_assoc := τ.unionIso_assoc
  unionIso_comm := τ.unionIso_comm
  unionIso_empty := τ.unionIso_empty

/-- An **isomorphism of modular functors extended by `C`**: isomorphisms of the spaces of surfaces,
compatible with gluings and standard spheres. -/
@[ext]
structure Iso (τ τ' : ExtendedModularFunctor C θ hθ hC) extends
    BakalovKirillov.SurfaceIso τ.surfaceFunctor τ'.surfaceFunctor where
  /-- It is compatible with gluings. -/
  glueIso_app {S T : ParametrizedSurface} {a b : S.index} (G : Gluing S a b T) (l : T.index → C)
    (x : (τ.space T).obj l) (i : SimpleClass C) :
    τ'.glueIso G l ((app T).hom.app l x) i = (app S).hom.app _ (τ.glueIso G l x i)
  /-- It is the identity on the spaces of morphisms for standard spheres. -/
  sphereIso_app {S : ParametrizedSurface} {n : ℕ} (P : StandardSphere S n) (l : S.index → C)
    (x : (τ.space S).obj l) : τ'.sphereIso P l ((app S).hom.app l x) = τ.sphereIso P l x

variable (C θ hθ hC) in
/-- The **category of modular functors extended by `C`**, with the isomorphisms of all data as
morphisms. -/
@[reducible]
def category : Category (ExtendedModularFunctor C θ hθ hC) where
  Hom := Iso
  id τ :=
    { BakalovKirillov.SurfaceIso.refl τ.surfaceFunctor with
      glueIso_app _ _ _ _ := rfl
      sphereIso_app _ _ _ := rfl }
  comp φ ψ :=
    { φ.toSurfaceIso.trans ψ.toSurfaceIso with
      glueIso_app {S T _ _} G l x i := (ψ.glueIso_app G l ((φ.app T).hom.app l x) i).trans
        (congrArg ((ψ.app S).hom.app _) (φ.glueIso_app G l x i))
      sphereIso_app {S _} P l x := (ψ.sphereIso_app P l ((φ.app S).hom.app l x)).trans
        (φ.sphereIso_app P l x) }
  id_comp _ := Iso.ext (funext fun _ => CategoryTheory.Iso.refl_trans _)
  comp_id _ := Iso.ext (funext fun _ => CategoryTheory.Iso.trans_refl _)
  assoc _ _ _ := Iso.ext (funext fun _ => CategoryTheory.Iso.trans_assoc _ _ _)

end ExtendedModularFunctor

end Extended

namespace BakalovKirillov

variable [MonoidalCategory C] [BraidedCategory C]

/-- A modular functor of Bakalov and Kirillov which **induces the ribbon structure `θ`** on the
category `C` of its labels, with an identification of the ribbon structure which it induces with the
given one.  Such a modular functor is non-degenerate (`RibbonFunctor.exists_nontrivial`) and fixes
the twist (`RibbonData.twist_eq`). -/
structure RibbonFunctor (θ : 𝟭 C ≅ 𝟭 C) where
  /-- The modular functor. -/
  functor : ModularFunctor C
  /-- The ribbon structure which it induces is that of `C`. -/
  data : RibbonData functor θ

namespace RibbonFunctor

variable {θ : 𝟭 C ≅ 𝟭 C}

/-- An **isomorphism of modular functors which induce `θ`**: isomorphisms of the spaces of surfaces
and of the symmetric objects, compatible with gluings, standard spheres and pairings. -/
@[ext]
structure Hom (F G : RibbonFunctor θ) extends
    SurfaceIso F.functor.toSurfaceFunctor G.functor.toSurfaceFunctor where
  /-- The isomorphism of the symmetric objects. -/
  mult (i j : SimpleClass C) : F.functor.R.mult i j ≃ₗ[ℂ] G.functor.R.mult i j
  /-- It is compatible with the exchange of the two factors. -/
  mult_swap (i j : SimpleClass C) (r : F.functor.R.mult i j) :
    mult j i (F.functor.R.swap i j r) = G.functor.R.swap i j (mult i j r)
  /-- Both are compatible with gluings. -/
  glue_app {S T : ParametrizedSurface} {a b : S.index} (K : Gluing S a b T) (l : T.index → C)
    (i j : SimpleClass C) (r : F.functor.R.mult i j)
    (x : (F.functor.space S).obj (K.labels i.out j.out l)) :
    (app T).hom.app l (F.functor.glue K l i j r x) =
      G.functor.glue K l i j (mult i j r) ((app S).hom.app _ x)
  /-- They are the identity on the spaces of morphisms for standard spheres. -/
  sphereIso_app {S : ParametrizedSurface} {n : ℕ} (P : StandardSphere S n) (l : S.index → C)
    (x : (F.functor.space S).obj l) :
    G.data.sphereIso P l ((app S).hom.app l x) = F.data.sphereIso P l x
  /-- They are the identity on the pairings. -/
  pairing_mult (i j : SimpleClass C) (r : F.functor.R.mult i j) :
    G.data.pairing i j (mult i j r) = F.data.pairing i j r

/-- The **category of modular functors which induce the ribbon structure `θ`**, with the
isomorphisms of all data as morphisms. -/
instance : Category (RibbonFunctor θ) where
  Hom := Hom
  id F :=
    { SurfaceIso.refl F.functor.toSurfaceFunctor with
      mult i j := LinearEquiv.refl ℂ (F.functor.R.mult i j)
      mult_swap _ _ _ := rfl
      glue_app _ _ _ _ _ _ := rfl
      sphereIso_app _ _ _ := rfl
      pairing_mult _ _ _ := rfl }
  comp φ ψ :=
    { φ.toSurfaceIso.trans ψ.toSurfaceIso with
      mult i j := φ.mult i j ≪≫ₗ ψ.mult i j
      mult_swap i j r := (congrArg (ψ.mult j i) (φ.mult_swap i j r)).trans
        (ψ.mult_swap i j (φ.mult i j r))
      glue_app {S T _ _} K l i j r x := (congrArg ((ψ.app T).hom.app l)
        (φ.glue_app K l i j r x)).trans
        (ψ.glue_app K l i j (φ.mult i j r) ((φ.app S).hom.app _ x))
      sphereIso_app {S _} P l x := (ψ.sphereIso_app P l ((φ.app S).hom.app l x)).trans
        (φ.sphereIso_app P l x)
      pairing_mult i j r := (ψ.pairing_mult i j (φ.mult i j r)).trans (φ.pairing_mult i j r) }
  id_comp _ := Hom.ext (funext fun _ => Iso.refl_trans _) rfl
  comp_id _ := Hom.ext (funext fun _ => Iso.trans_refl _) rfl
  assoc _ _ _ := Hom.ext (funext fun _ => Iso.trans_assoc _ _ _) rfl

end RibbonFunctor

end BakalovKirillov

end TensorCat
