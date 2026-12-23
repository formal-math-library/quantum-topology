import Canon.InfinityCat.CorrespondenceFamilyPullback
import Canon.Lemmas.InfinityCat.CorrespondenceSimplex
import Canon.Lemmas.InfinityCat.DiscreteValuedFunctors
import Canon.Lemmas.SatakeTheory.Existence.Scalars.ScalarMaps

/-!
# Pullback keeps multiplication by scalars

Pullback of a family of modules on correspondences along a map of spaces over the operations keeps
the multiples of simplices, so it carries multiplication by scalars to multiplication by scalars.

## Main results

* `SatakeTheory.pullback_scaledSimplex`: multiples of simplices.
* `SatakeTheory.mapHomotopyCategory_pullback_scalarMap`: multiplication by scalars.
-/

universe u w

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat DerivedGeometry
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace SatakeTheory

variable {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}} {k : Type u} [CommRing k]
  {W W' : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ DGAlgebra k}
  {ω' : W' ⟶ nerve (Operation π)} {β' : W' ⟶ DGAlgebra k} (g : W' ⟶ W) (hω : g ≫ ω = ω')
  (hβ : g ≫ β = β')

/-- **Pullback keeps multiples** of simplices. -/
theorem pullback_scaledSimplex {d : SimplexCategoryᵒᵖ}
    (x : CorrespondenceSimplex ω β (moduleFamilyProj k) d)
    (G : ComposableArrows (ScaledSet.{u + 1} k) d.unop.len)
    (hG : G ⋙ ScaledSet.forget k = x.1 ⋙ π) :
    (correspondenceFamily.pullback (moduleFamilyProj k) g hω hβ).app d (scaledSimplex x G hG) =
      scaledSimplex ((correspondenceFamily.pullback _ g hω hβ).app d x) G hG := by
  refine CorrespondenceSimplex.mk_congr ?_ _ _
  have e : pullback.fst _ ω' ≫ leafScalarsMap hG =
      partPoints.map g hω x.1 ≫ pullback.fst _ ω ≫ leafScalarsMap hG := by
    rw [← Category.assoc, partPoints.map, pullback.lift_fst]
  have key : ∀ (f : partPoints ω' x.1 ⟶ (nerve (ScaledSet.{u + 1} k) : SSet.{u + 1}))
      (h : f ≫ ScaledSet.toNFin k = (partPoints.map g hω x.1 ≫ x.2.1) ≫ moduleFamilyToNFin k),
      f = partPoints.map g hω x.1 ≫ pullback.fst _ ω ≫ leafScalarsMap hG →
        partPoints.map g hω x.1 ≫ scaledSection hG x.2.2.1 =
          scaledMap (partPoints.map g hω x.1 ≫ x.2.1) f h := by
    rintro f h rfl
    rfl
  exact key _ (leafScalarsMap_toNFin hG (x.2.2.comp_map _ g hω hβ).1) e

/-- Pullback keeps multiples of edges. -/
theorem map_scaleEdge {x y : (correspondenceFamily ω β (moduleFamilyProj k)) _⦋0⦌} (e : Edge x y)
    (c : ℕ → k) :
    ((familyScaling ω β).scaleEdge e c).map
        (correspondenceFamily.pullback (moduleFamilyProj k) g hω hβ) =
      (familyScaling ω' β').scaleEdge
        (e.map (correspondenceFamily.pullback (moduleFamilyProj k) g hω hβ)) c :=
  Edge.ext (pullback_scaledSimplex g hω hβ _ _ _)

/-- **Pullback keeps multiplication by scalars.** -/
theorem mapHomotopyCategory_pullback_scalarMap (x : ((truncation 2).obj
      (correspondenceFamily ω β (moduleFamilyProj k))).HomotopyCategory) (c) :
    (mapHomotopyCategory ((truncation 2).map (correspondenceFamily.pullback
        (moduleFamilyProj k) g hω hβ))).map (scalarMap x c) =
      scalarMap ((mapHomotopyCategory ((truncation 2).map (correspondenceFamily.pullback
        (moduleFamilyProj k) g hω hβ))).obj x) c :=
  (familyScaling ω β).map_scalarMap (familyScaling ω' β') rfl
    (fun e G hG _ => pullback_scaledSimplex g hω hβ e G hG) x rfl

/-- A composite on arrows of homotopy categories. -/
theorem mapHomotopyCategory_comp_map {A B C : SSet.{w}} (f : A ⟶ B) (g : B ⟶ C)
    {x y : ((truncation 2).obj A).HomotopyCategory} (e : x ⟶ y) :
    (mapHomotopyCategory ((truncation 2).map (f ≫ g))).map e =
      (mapHomotopyCategory ((truncation 2).map g)).map
        ((mapHomotopyCategory ((truncation 2).map f)).map e) :=
  (Functor.congr_hom (mapHomotopyCategory_comp f g) e).trans
    ((Category.id_comp _).trans (Category.comp_id _))

variable {g hω hβ} {L : SSet.{u + 1}} {f : L ⟶ correspondenceFamily ω β (moduleFamilyProj k)}
  {f' : L ⟶ correspondenceFamily ω' β' (moduleFamilyProj k)}

/-- Pullback of a map to the family keeps multiplication by a scalar. -/
theorem map_comp_pullback_scalarMap
    (hf : f ≫ correspondenceFamily.pullback (moduleFamilyProj k) g hω hβ = f')
    {z : ((truncation 2).obj L).HomotopyCategory} {e : z ⟶ z} {c : k}
    (h : (mapHomotopyCategory ((truncation 2).map f)).map e = scalarMap _ fun _ => c) :
    (mapHomotopyCategory ((truncation 2).map f')).map e = scalarMap _ fun _ => c := by
  subst hf
  exact (mapHomotopyCategory_comp_map f (correspondenceFamily.pullback (moduleFamilyProj k) g hω hβ)
    e).trans ((congrArg (mapHomotopyCategory ((truncation 2).map (correspondenceFamily.pullback
      (moduleFamilyProj k) g hω hβ))).map h).trans
        (mapHomotopyCategory_pullback_scalarMap g hω hβ _ _))

end SatakeTheory
