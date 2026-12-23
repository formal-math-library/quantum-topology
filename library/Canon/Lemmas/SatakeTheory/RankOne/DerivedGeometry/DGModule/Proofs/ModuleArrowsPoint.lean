import Canon.Lemmas.InfinityCat.VerticalClasses
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.DGModule.Proofs.ModuleArrows

/-!
# Classes of strict maps as arrows between two points

Let two points of the family of modules be modules over one semifree algebra.  An arrow between
them whose cylinder is the edge of a strict map is that of the map: composites of such arrows are
the arrows of composite maps, and maps out of a module with zero differential on generators that
differ there by boundaries give arrows of one class.

## Main results

* `DerivedGeometry.ModuleArrows.compClass_of_edges`: the class of a composite.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.ModuleArrows

open _root_.DerivedGeometry
open _root_.CoherentNerve (vertexOf)
open _root_.InfinityCat (sectionArrows endIncl)

variable {k : Type u} [CommRing k] {S : {A : CommDGAlgCat.{u} k // IsSemifree A}}
  {A B C : (Δ[0] : SSet.{u + 1}) ⟶ moduleFamily k} {X Y W : SemifreeModule S.1.obj}

/-- The point of the zero simplex. -/
abbrev point₀ : (Δ[0] : SSet.{u + 1}) _⦋0⦌ :=
  SSet.yonedaEquiv (𝟙 _)

variable
  (hA : A.app _ point₀ = (moduleNerveMap S).app _ (vertexOf (C := (semifreeModules S).Obj) X))
  (hB : B.app _ point₀ = (moduleNerveMap S).app _ (vertexOf (C := (semifreeModules S).Obj) Y))
  (hC : C.app _ point₀ = (moduleNerveMap S).app _ (vertexOf (C := (semifreeModules S).Obj) W))

/-- An arrow whose cylinder is the edge of a strict map is that of the map. -/
theorem eq_const_mapsArrows {m : (Δ[0] : SSet.{u + 1}) ⟶ sectionArrows (moduleFamilyProj k) A B}
    {g : X.toDGModule ⟶ Y.toDGModule}
    (hm : sectionArrows.cylinder m = snd _ _ ≫ SSet.yonedaEquiv.symm
      (SemifreeTuples.edge (SemifreeTuples.oneHom g))) :
    m = SSet.const (mapVertex g) ≫ mapsArrows hA hB :=
  sectionArrows.hom_ext_point (hm.trans (cylinder_const_mapsArrows hA hB g).symm)

variable [Algebra ℚ k] [SSet.InnerFibration (moduleFamilyProj k)]
  [SSet.Quasicategory (DGAlgebra k ⊗ InfinityCat.NFin.{u + 1} : SSet.{u + 1})]

include hA hB hC in
/-- **The composite of the arrows of two strict maps has the class of the arrow of every map that
differs from their composite by boundaries on the generators.** -/
theorem compClass_of_edges (hX : ∀ i, X.differential i = 0)
    {g : X.toDGModule ⟶ Y.toDGModule} {h : Y.toDGModule ⟶ W.toDGModule}
    {g' : X.toDGModule ⟶ W.toDGModule} (v : X.basis → W.toDGModule.carrier)
    (hv : ∀ i, v i ∈ W.toDGModule.deg (X.degree i + 1))
    (hg : ∀ i, h.toLinearMap (g.toLinearMap (X.gen i).val) - g'.toLinearMap (X.gen i).val =
      W.toDGModule.d (v i))
    (hab : A ≫ moduleFamilyProj k = B ≫ moduleFamilyProj k)
    (hbc : B ≫ moduleFamilyProj k = C ≫ moduleFamilyProj k)
    {m : (Δ[0] : SSet.{u + 1}) ⟶ sectionArrows (moduleFamilyProj k) A B}
    (hm : sectionArrows.cylinder m = snd _ _ ≫ SSet.yonedaEquiv.symm
      (SemifreeTuples.edge (SemifreeTuples.oneHom g)))
    {n : (Δ[0] : SSet.{u + 1}) ⟶ sectionArrows (moduleFamilyProj k) B C}
    (hn : sectionArrows.cylinder n = snd _ _ ≫ SSet.yonedaEquiv.symm
      (SemifreeTuples.edge (SemifreeTuples.oneHom h))) :
    sectionArrows.compClass hab (HigherCat.HomotopyClass.mk m) (HigherCat.HomotopyClass.mk n) =
      HigherCat.HomotopyClass.mk (SSet.const (mapVertex g') ≫ mapsArrows hA hC) := by
  rw [eq_const_mapsArrows hA hB hm, eq_const_mapsArrows hB hC hn]
  refine (sectionArrows.compClass_mk hab hbc (isComposite_mapsArrows hA hB hC
    (SSet.const (X := (Δ[0] : SSet.{u + 1})) (mapVertex g)) (SSet.const (mapVertex h))
    (SSet.const (mapVertex (g ≫ h))) fun d t => ?_)).trans ?_
  · refine (DGModule.pullbackMap_levelHom _ _).trans ((DGModule.levelHom_comp g h).trans ?_)
    exact congrArg₂ (· ≫ ·) (DGModule.pullbackMap_levelHom _ g).symm
      (DGModule.pullbackMap_levelHom _ h).symm
  · obtain ⟨H, -, h₀, h₁⟩ :=
      exists_homotopy_mapsArrows hA hC hX (g := g ≫ h) (g' := g') v hv hg (Δ[0] : SSet.{u + 1})
    exact sectionArrows.mk_eq_of_endIncl H h₀ h₁

end SatakeTheory.RankOne.DerivedGeometry.ModuleArrows
