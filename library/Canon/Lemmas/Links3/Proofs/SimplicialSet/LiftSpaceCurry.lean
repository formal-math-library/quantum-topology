/-
Maps into the simplicial set of sections are maps into the space of lifts.
-/
import Canon.Bridge.Proofs.Export.Higher.Cofinal
import Canon.Published3.SimplicialSet.LiftSpaceCurry

/-!
# Maps into sections and into spaces of lifts

The proofs on cofinal maps use the sections over a map `p : S ⟶ T` of a map `q : X ⟶ T` as a
subobject of the internal hom from `S` to `X`. It is isomorphic to the official space of lifts, and
the isomorphism carries the map induced by `S ⊗ W ⟶ X` to the official one.

## Main result

* `Published3.Links.LiftSpaceCurry.exists_iso`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed

namespace Published3.Links.LiftSpaceCurry

/-- **Maps into sections are maps into the space of lifts**: an isomorphism of the two simplicial
sets carries the maps that are induced on both by a map `S ⊗ W ⟶ X` over `T` to each other. -/
theorem exists_iso {S T X : SSet.{u}} (p : S ⟶ T) (q : X ⟶ T) :
    ∃ e : (SSet.sectionSpace_o p q : SSet.{u}) ≅ Export.liftSpace p q,
      ∀ {W : SSet.{u}} (ψ : S ⊗ W ⟶ X) (h : ψ ≫ q = fst S W ≫ p),
        SSet.sectionSpace_o.liftHom ψ h ≫ e.hom = LiftSpace.curry p q ψ h := by
  have key {W : SSet.{u}} (ψ : S ⊗ W ⟶ X) (h : ψ ≫ q = fst S W ≫ p) :
      SSet.sectionSpace_o.liftHom ψ h ≫ (Export.mapOverIso p q).hom =
        InfinityCat.mapOver.curry p q ψ h := by
    apply InfinityCat.mapOver.hom_ext
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, Export.whiskerLeft_mapOverIso_hom_ev,
      ← uncurry_natural_left, InfinityCat.mapOver.whiskerLeft_curry_ev]
    exact uncurry_curry ψ
  exact ⟨Export.mapOverIso p q, key⟩

end Published3.Links.LiftSpaceCurry
