/-
Comma spaces of maps of simplicial sets and mapping path spaces.
-/
import Canon.Lemmas.Links3.Proofs.Quasicategory.CommaSpace
import Canon.Lemmas.Links3.SimplicialSet.MappingPathSpace
import Canon.Published3.SimplicialSet.MappingPathDiagram

/-!
# Comma spaces and mapping path spaces

The comma space `SSet.commaSpace f` of a map `f : X ⟶ Y` is isomorphic to the official mapping path
space, the comma object of `f` and the identity.  The isomorphism carries the starts and the ends of
paths and the maps given by cylinders to the official ones, and it is natural in the map.

## Main results

* `Published3.Links.CommaPaths.commaIso_hom_start`,
  `Published3.Links.CommaPaths.commaIso_hom_finish`,
  `Published3.Links.CommaPaths.ofCylinder_comp_commaIso_hom`: the maps.
* `Published3.Links.CommaPaths.diagramIso`: the isomorphism of diagrams, with
  `Published3.Links.CommaPaths.diagramIso_hom_start` and
  `Published3.Links.CommaPaths.diagramIso_hom_finish`.
-/

universe u v w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial SSet
open Published3.Links.CommaObject (commaIso isPullback_commaSpace)

noncomputable section

namespace Published3.Links.CommaPaths

variable {W X Y : SSet.{u}} {f : X ⟶ Y}

/-- The isomorphism keeps the starts. -/
theorem commaIso_hom_start (f : X ⟶ Y) :
    (commaIso f).hom ≫ MappingPathSpace.start f = commaSpace.start f :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fst X Y)
    (isPullback_commaSpace f).isoPullback_hom_snd).trans (lift_fst _ _))

/-- The isomorphism keeps the ends. -/
theorem commaIso_hom_finish (f : X ⟶ Y) :
    (commaIso f).hom ≫ MappingPathSpace.finish f = commaSpace.finish f :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ snd X Y)
    (isPullback_commaSpace f).isoPullback_hom_snd).trans (lift_snd _ _))

/-- The isomorphism keeps the cylinders, with the factors exchanged. -/
theorem commaCylinder_comp_commaIso_hom (a : W ⟶ (commaSpace f : SSet.{u})) :
    commaCylinder (a ≫ (commaIso f).hom) = (β_ W Δ[1]).hom ≫ commaSpace.cylinder a := by
  refine congrArg (lift (snd W Δ[1]) (fst W Δ[1]) ≫ uncurry ·) ?_
  exact (Category.assoc _ _ _).trans
    (congrArg (a ≫ ·) (isPullback_commaSpace f).isoPullback_hom_fst)

/-- The isomorphism carries the map given by a cylinder to the official one. -/
theorem ofCylinder_comp_commaIso_hom (x : W ⟶ X) (h : Δ[1] ⊗ W ⟶ Y)
    (h₀ : atTime 0 W ≫ h = x ≫ f) :
    commaSpace.ofCylinder x h h₀ ≫ (commaIso f).hom =
      MappingPathSpace.ofCylinder x ((β_ W Δ[1]).hom ≫ h) (by
        rw [← h₀, ← Category.assoc]
        rfl) := by
  refine MappingPathSpace.hom_ext ?_ ?_
  · rw [Category.assoc, commaIso_hom_start, commaSpace.ofCylinder_start,
      MappingPathSpace.ofCylinder_start]
  · rw [commaCylinder_comp_commaIso_hom, MappingPathSpace.commaCylinder_ofCylinder,
      commaSpace.cylinder_ofCylinder]

variable {J : Type v} [Category.{w} J] {F G : J ⥤ SSet.{u}} (φ : F ⟶ G)

/-- The cylinder of a map of comma spaces. -/
theorem cylinder_commaDiagram_map {i j : J} (g : i ⟶ j) :
    commaSpace.cylinder ((commaDiagram φ).map g) =
      commaSpace.cylinder (𝟙 (commaSpace (φ.app i) : SSet.{u})) ≫ G.map g := by
  refine Eq.trans ?_ (uncurry_natural_right _ _)
  rw [Category.id_comp]
  rfl

/-- **The diagram of comma spaces is the diagram of mapping path spaces.** -/
def diagramIso : commaDiagram φ ≅ mappingPathDiagram φ :=
  NatIso.ofComponents (fun j => commaIso (φ.app j)) fun {i j} g => by
    refine MappingPathSpace.hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans
        ((congrArg _ (commaIso_hom_start _)).trans (((commaDiagramStart φ).naturality g).trans ?_))
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine Eq.trans ?_ (congrArg ((commaIso (φ.app i)).hom ≫ ·)
        ((mappingPathDiagram.start φ).naturality g).symm)
      refine Eq.trans ?_ (Category.assoc _ _ _)
      exact congrArg (· ≫ F.map g) (commaIso_hom_start (φ.app i)).symm
    · refine (commaCylinder_comp_commaIso_hom _).trans ?_
      rw [cylinder_commaDiagram_map]
      refine Eq.trans ?_ (MappingPathSpace.commaCylinder_comp_map (F.map g) (G.map g)
        (φ.naturality g).symm (commaIso (φ.app i)).hom).symm
      rw [← Category.id_comp (commaIso (φ.app i)).hom]
      exact (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ G.map g) (commaCylinder_comp_commaIso_hom _).symm)

/-- The isomorphism keeps the starts. -/
theorem diagramIso_hom_start :
    (diagramIso φ).hom ≫ mappingPathDiagram.start φ = commaDiagramStart φ :=
  NatTrans.ext (funext fun j => commaIso_hom_start (φ.app j))

/-- The isomorphism keeps the ends. -/
theorem diagramIso_hom_finish :
    (diagramIso φ).hom ≫ mappingPathDiagram.finish φ = commaDiagramEnd φ :=
  NatTrans.ext (funext fun j => commaIso_hom_finish (φ.app j))

end Published3.Links.CommaPaths
