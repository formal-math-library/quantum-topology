/-
The fibre of the bundle of a point action.
-/
import Canon.Lemmas.StableMappingClass.Recon.Bundle.Classifying

/-!
# The fibre of the bundle

The singular simplices of the space are the orbits of the loops on the lifted simplices, and a
vertex of the simplicial set acted on includes them into the total space, as the fibre.  On the
classifying maps the inclusion is that of the fundamental group.

## Main definitions

* `StableMappingClass.Recon.PathCover.action`: the free action of the loops.
* `StableMappingClass.Recon.PointAction.fibreInclusion`: the inclusion of the fibre.

## Main results

* `StableMappingClass.Recon.PointAction.nonempty_homotopy_fibre`: it is `inl` on the groups.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open StableMappingClass.Classifying

noncomputable section

namespace StableMappingClass.Recon

variable {Y : Type} [TopologicalSpace Y] {y₀ : Y}

/-- **The loops act freely on the lifted simplices, with the singular simplices as quotient.** -/
def PathCover.action [PathConnectedSpace Y] (y₀ : Y) :
    SimplicialAction (PathCover y₀) (TopCat.toSSet.obj (TopCat.of Y)) (FundamentalGroup Y y₀) where
  sym := (Functor.const _).obj (GrpCat.of (FundamentalGroup Y y₀))
  proj :=
    { app := fun d => ↾fun L : LiftedSimplex y₀ d =>
        ((TopCat.of Y).toSSetObjEquiv d).symm L.point
      naturality := fun _ _ _ => rfl }
  act _ := PathCover.deck
  act_one _ := PathCover.deck_one
  act_mul _ := PathCover.deck_mul
  act_map θ γ L := PathCover.comp_deck θ γ L
  free _ _ _ h := PathCover.eq_one_of_deck_eq h
  surjective d q := by
    obtain ⟨L, hL⟩ := PathCover.exists_lift (y₀ := y₀) ((TopCat.of Y).toSSetObjEquiv d q)
    exact ⟨L, (congrArg ((TopCat.of Y).toSSetObjEquiv d).symm hL).trans (Equiv.symm_apply_apply ..)⟩
  orbit d L L' := ⟨fun h =>
      PathCover.exists_deck_eq (((TopCat.of Y).toSSetObjEquiv d).symm.injective h),
    fun ⟨γ, h⟩ => (show _ = ((TopCat.of Y).toSSetObjEquiv d).symm (PathCover.deck γ L).point
      from rfl).trans (congrArg (fun M : LiftedSimplex y₀ d =>
        ((TopCat.of Y).toSSetObjEquiv d).symm M.point) h)⟩
  component _ := MonoidHom.id _
  component_map _ _ := rfl
  component_surjective γ := ⟨γ, rfl⟩

namespace PointAction

variable {E Q : SSet.{0}} {G : Type} [Group G] {A : SimplicialAction E Q G}
  (P : PointAction A y₀)

/-- The inclusion of the fibre over a vertex. -/
def fibreInclusion (e : E _⦋0⦌) : TopCat.toSSet.obj (TopCat.of Y) ⟶ P.total :=
  lift (SSet.const e) (𝟙 _) ≫ P.quot

/-- **The inclusion of the fibre is `inl` on the groups.** -/
theorem nonempty_homotopy_fibre [PathConnectedSpace Y] (e : E _⦋0⦌)
    {fY : TopCat.toSSet.obj (TopCat.of Y) ⟶ barSSet (FundamentalGroup Y y₀)}
    (hfY : (PathCover.action y₀).freeQuotient.IsClassifying fY)
    {f : P.total ⟶ barSSet P.bundleGroup} (hf : P.lifted.freeQuotient.IsClassifying f) :
    Nonempty (SSet.Homotopy (fY ≫ barMap (SemidirectProduct.inl : _ →* P.bundleGroup))
      (P.fibreInclusion e ≫ f)) := by
  refine (PathCover.action y₀).nonempty_homotopy_natural P.lifted SemidirectProduct.inl
    (fun _ γ => (SemidirectProduct.inl γ : P.liftedSym _))
    (fun d γ => SemidirectProduct.ext rfl (map_one (A.component d)))
    (lift (SSet.const e) (𝟙 _)) (P.fibreInclusion e) ?_ (fun d γ L => ?_) hfY hf
  · ext d L
    exact congrArg (P.orbit _) (Equiv.apply_symm_apply ..)
  · refine Prod.ext (A.act_one d _).symm ?_
    exact congrArg (PathCover.deck γ) (P.moveLift_one L).symm

end PointAction

end StableMappingClass.Recon
