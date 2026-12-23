import Canon.Lemmas.DerivedGeometry.IndProper.FibreProductMaps
import Canon.Lemmas.MainEquivalence.HorizontalSections.CurriedLifts
import Canon.Lemmas.MainEquivalence.Isogeny.LocalSystemsFibreProduct

/-!
# Constant paths of local systems

A local system with values in constant paths is a constant path of local systems.

## Main results

* `InfinityCat.mappingFibration.postcomp_lift_toPaths`: maps to constant paths.
* `SatakeTheory.MainEquivalence.localSystemsMap_lift_localSystemsFibreProductIso`: local systems.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

noncomputable section

namespace InfinityCat.mappingFibration

variable {S : SSet.{u}} {X U V N W : Over S}

/-- Composites of maps give composites of maps of mapping objects. -/
theorem postcomp_trans {W' W'' : Over S} (a : W ⟶ W') (b : W' ⟶ W'') :
    postcomp N (a ≫ b) = postcomp N a ≫ postcomp N b :=
  Over.OverMorphism.ext (NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
    congrArg (MappingSimplex.mk _) (Category.assoc _ _ _).symm))

/-- The map out of triples given by a map of targets. -/
theorem adjunctMap_postcomp_eq {W' : Over S} (a : W ⟶ W') :
    adjunctMap (postcomp N a) = adjunctMap (𝟙 (mappingFibration N W)) ≫ a.left := by
  rw [← Category.id_comp (postcomp N a)]
  exact congrArg CommaMorphism.left (adjunct_postcomp _ _)

/-- **Constant paths of maps** are the maps to constant paths. -/
theorem postcomp_lift_toPaths {f : X ⟶ V} {g : U ⟶ V} {a : W ⟶ X} {b : W ⟶ U} (h : a ≫ f = b ≫ g)
    (h' : postcomp N a ≫ postcomp N f = postcomp N b ≫ postcomp N g) :
    postcomp N (pathFibreProduct.lift a b h) ≫ toPaths N f g =
      pathFibreProduct.lift (postcomp N a) (postcomp N b) h' := by
  obtain ⟨h₁, h₂, h₃⟩ := pathFibreProduct.lift_projections a b h
  obtain ⟨h₁', h₂', h₃'⟩ := pathFibreProduct.lift_projections _ _ h'
  let L := postcomp N (pathFibreProduct.lift a b h)
  refine Over.OverMorphism.ext (pathFibreProduct.hom_ext (Eq.trans ?_ h₁'.symm)
    (Eq.trans ?_ h₂'.symm) (Eq.trans ?_ h₃'.symm))
  · exact congrArg CommaMorphism.left ((Category.assoc _ _ _).trans ((congrArg (L ≫ ·)
      (toPaths_fst N f g)).trans ((postcomp_trans _ _).symm.trans
        (congrArg (postcomp N) (Over.OverMorphism.ext h₁)))))
  · exact congrArg CommaMorphism.left ((Category.assoc _ _ _).trans ((congrArg (L ≫ ·)
      (toPaths_snd N f g)).trans ((postcomp_trans _ _).symm.trans
        (congrArg (postcomp N) (Over.OverMorphism.ext h₂)))))
  · let c : cylinderOver (mappingFibration N W) Δ[1] ⟶ mappingFibration N V :=
      Over.homMk (L.left ▷ Δ[1] ≫
        (cylinderOfAdjunct (universalPath N f g) (universalPath_hom N f g)).left) (by
          rw [Category.assoc, Over.w (cylinderOfAdjunct _ _)]
          exact (whiskerRight_fst_assoc _ _ _).trans (congrArg (_ ≫ ·) (Over.w L)))
    rw [Over.comp_left, comp_whiskerRight_assoc, toPaths]
    refine (congrArg (_ ≫ ·) (pathFibreProduct.ofPath_homotopy _ _ _ _ _ _)).trans ?_
    refine congrArg CommaMorphism.left (cylinderAdjunct_injective (c := c)
      (c' := (Over.homMk (fst _ _) rfl : cylinderOver _ Δ[1] ⟶ _) ≫
        postcomp N a ≫ postcomp N f) ?_)
    rw [cylinderAdjunct_natural L _ c rfl, cylinderAdjunct_cylinderOfAdjunct,
      cylinderAdjunct_const, universalPath, ← comp_whiskerRight_assoc, ← adjunctMap_comp,
      ← postcomp_trans, Category.comp_id, adjunctMap_postcomp_eq, adjunctMap_postcomp_eq,
      comp_whiskerRight_assoc]
    exact (congrArg (_ ≫ ·) h₃).trans (whiskerRight_fst_assoc _ _ _)

end InfinityCat.mappingFibration

namespace SatakeTheory.MainEquivalence

open DerivedGeometry DerivedGeometry.Prestack LanglandsStatement

variable {k : Type u} [Field k] (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k)))
  {T Y U V : Prestack k} {f : Y ⟶ V} {g : U ⟶ V} {a : T ⟶ Y} {b : T ⟶ U}

/-- **Local systems with values in constant paths** are constant paths of local systems. -/
theorem localSystemsMap_lift_localSystemsFibreProductIso (h : a ≫ f = b ≫ g)
    (h' : localSystemsMap X a ≫ localSystemsMap X f = localSystemsMap X b ≫ localSystemsMap X g) :
    localSystemsMap X (fibreProduct.lift a b h) ≫ (localSystemsFibreProductIso X f g).hom =
      fibreProduct.lift (localSystemsMap X a) (localSystemsMap X b) h' :=
  ObjectProperty.hom_ext _ (InfinityCat.mappingFibration.postcomp_lift_toPaths
    (congrArg InducedCategory.Hom.hom h)
      (congrArg (fun m : localSystems X T ⟶ localSystems X V => m.hom) h'))

end SatakeTheory.MainEquivalence
