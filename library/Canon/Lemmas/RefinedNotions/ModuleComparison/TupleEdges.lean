import Canon.Lemmas.DerivedGeometry.SimplicialModules.TupleSlots
import Canon.Lemmas.FurtherTheory.DerivedGeometry.PerfectQC.TuplesUnit
import Canon.Lemmas.InfinityCat.CatTransfer.DescendedSegal

/-!
# Tuples of simplicial modules in the family

A map of tuples gives an edge of the family of modules over simplicial algebras, over the same map
of algebras and positions.  Every module of the family is equivalent to a tuple with one position.

## Main definitions and results

* `RefinedNotions.tupleEdge h`: the edge of a map of tuples, with `RefinedNotions.proj_tupleEdge`.
* `RefinedNotions.exists_tuple_edge`: every module is equivalent to a tuple.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  DerivedGeometry DerivedGeometry.SimplicialModuleTuple
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace RefinedNotions

variable {k : Type u} [CommRing k]

/-- A tuple, as an object of the family. -/
abbrev tupleVertex (Y : SimplicialModuleTuple k) : (simplicialModuleFamily k) _⦋0⦌ :=
  (relativeLocalization.unit (proj k) (quasiIsoEdges k)).app _ (nerveEquiv.symm Y)

/-- The edge of the family given by a map of tuples. -/
abbrev tupleEdge {Y Z : SimplicialModuleTuple k} (h : Y ⟶ Z) :
    Edge (tupleVertex Y) (tupleVertex Z) :=
  (nerve.edgeMk h).map (relativeLocalization.unit (proj k) (quasiIsoEdges k))

/-- A tuple lies over its algebra and positions. -/
theorem proj_tupleVertex {i : SimplicialObject (CommAlgCat.{u} k) × FinPtd.{u + 1}}
    (Y : (base k).Fiber i) : (simplicialModuleFamilyProj k).app _ (tupleVertex Y.1) =
      (nerveEquiv.symm i.1, nerveEquiv.symm i.2) := by
  obtain ⟨Y, rfl⟩ := Y
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (unit_comp_proj (k := k)) (op ⦋0⦌))
    (nerveEquiv.symm Y)).trans ?_
  exact Prod.ext (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl)

/-- The edge of a map of tuples lies over its map of algebras and positions. -/
theorem proj_tupleEdge {i j : SimplicialObject (CommAlgCat.{u} k) × FinPtd.{u + 1}} (f : i ⟶ j)
    {Y Z : SimplicialModuleTuple k} (h : Y ⟶ Z) [(base k).IsHomLift f h] :
    (simplicialModuleFamilyProj k).app _ (tupleEdge h).edge =
      (ComposableArrows.mk₁ f.1, ComposableArrows.mk₁ f.2) := by
  subst_hom_lift (base k) f h
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (unit_comp_proj (k := k)) (op ⦋1⦌))
    (ComposableArrows.mk₁ h)).trans ?_
  exact Prod.ext (nerveMap_app_mk₁ (toSimplicialAlgebra k) h) (ComposableArrows.ext₁ rfl rfl
    (Eq.trans rfl ((Category.id_comp _).trans (Category.comp_id _)).symm))

/-- Maps of tuples compose as their edges do. -/
theorem homMk_tupleEdge_comp {Y Z Z' : SimplicialModuleTuple k} (h : Y ⟶ Z) (g : Z ⟶ Z') :
    HomotopyCategory.homMk (tupleEdge h).toTruncated ≫
      HomotopyCategory.homMk (tupleEdge g).toTruncated =
        HomotopyCategory.homMk (tupleEdge (h ≫ g)).toTruncated := by
  obtain ⟨c⟩ := (nerve.nonempty_compStruct_iff h g (h ≫ g)).2 rfl
  exact HomotopyCategory.homMk_comp_homMk (c.map _).toTruncated

/-- **Every module of the family is equivalent to a tuple.** -/
theorem exists_tuple_edge {A : SimplicialObject (CommAlgCat.{u} k)}
    [Quasicategory (simplicialModuleFamily k)] (x : (simplicialModuleFamily k) _⦋0⦌)
    (hx : (simplicialModuleFamilyProj k).app _ x = (nerveEquiv.symm A, NFin.pt 1)) :
    ∃ (Y : (base k).Fiber (singleBase A)) (v : Edge (tupleVertex Y.1) x),
      (simplicialModuleFamilyProj k).app _ v.edge = ((nerve (SimplicialObject
        (CommAlgCat.{u} k)) : SSet.{u + 1}) ⊗ NFin.{u + 1}).σ 0 (nerveEquiv.symm A, NFin.pt 1) ∧
      (simplicialModuleFamily k).IsInvertibleEdge v.edge := by
  have := (isCoCartesianFamily_simplicialModuleFamilyProj k).1.1
  have hv : fibreVertex A = (nerveEquiv.symm A, NFin.pt.{u + 1} 1) :=
    Prod.ext (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl)
  have : Quasicategory (fibre (simplicialModuleFamilyProj k) (fibreVertex A) : SSet.{u + 1}) :=
    quasicategory_fibre _ _
  obtain ⟨c, e, he⟩ := exists_isInvertibleEdge_of_isLocalizationAt
    (FurtherTheory.isLocalizationAt_tuplesUnit A)
    (⟨x, (vertex_mem_fibre_iff _ _ _).2 (hx.trans hv.symm)⟩ :
      (fibre (simplicialModuleFamilyProj k) (fibreVertex A) : SSet.{u + 1}) _⦋0⦌)
  obtain ⟨Y, rfl⟩ := nerveEquiv.symm.surjective c
  refine ⟨Y, (e.map (fibre _ _).ι).ofEq ?_ rfl, ?_, ?_⟩
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (Subcomplex.lift_ι _ _ :
      fibreUnit A ≫ (fibre _ _).ι = _) (op ⦋0⦌)) (nerveEquiv.symm Y)).trans
        (congrArg _ (ComposableArrows.ext₀ rfl))
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (fibre_ι_comp
      (simplicialModuleFamilyProj k) (fibreVertex A)) (op ⦋1⦌)) e.edge).trans
        ((const_app_one _ _).trans (congrArg _ hv))
  · exact (isInvertibleEdge_iff_edge (e.map (fibre _ _).ι)).1 (he.map _)

end RefinedNotions

end
