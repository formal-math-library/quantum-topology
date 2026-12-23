import Canon.Lemmas.Links3.Proofs.SimplicialSet.Cone
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ConeMap

/-!
# Maps between cones on simplicial sets

The isomorphism between the cone as a quotient of the cylinder, `Published3.simplicialCone L`, and
the cone given by its simplices, `SSet.cone L`, is natural: a map of simplicial sets induces the
same map between the two kinds of cones.
-/

universe u

open CategoryTheory Limits MonoidalCategory Simplicial SSet

namespace Published3.Links.SimplicialCone

variable {L M : SSet.{u}}

/-- On the cylinders the map of cones induced by `f` is `f × Δ[1]`. -/
theorem quotientMap_comp_map (f : L ⟶ M) :
    simplicialCone.quotientMap L ≫ simplicialCone.map f =
      f ▷ Δ[1] ≫ simplicialCone.quotientMap M :=
  pushout.inl_desc _ _ _

/-- The map of cones induced by `f` sends the cone point to the cone point. -/
theorem map_conePoint (f : L ⟶ M) :
    (simplicialCone.map f).app _ (simplicialCone.conePoint L) = simplicialCone.conePoint M := by
  have e : pushout.inr (ι₁ : L ⟶ L ⊗ Δ[1]) (stdSimplex.isTerminalObj₀.from L) ≫
      simplicialCone.map f = 𝟙 _ ≫ pushout.inr _ _ := pushout.inr_desc _ _ _
  exact (yonedaEquiv_comp _ _).symm.trans (congrArg yonedaEquiv (e.trans (Category.id_comp _)))

/-- The isomorphism between the two cones is natural. -/
theorem map_comp_iso_hom (f : L ⟶ M) :
    simplicialCone.map f ≫ (iso M).hom = (iso L).hom ≫ cone.map f := by
  refine simplicialCone_hom_ext ?_ ?_
  · rw [← Category.assoc, quotientMap_comp_map, Category.assoc, quotientMap_comp_iso_hom,
      ← Category.assoc, quotientMap_comp_iso_hom]
    rfl
  · refine (congrArg (fun z ↦ (iso M).hom.app _ z) (map_conePoint f)).trans
      ((iso_hom_conePoint M).trans ?_)
    refine Eq.trans ?_ (congrArg (fun z ↦ (cone.map f).app _ z) (iso_hom_conePoint L)).symm
    exact ConeSimplex.eq_of rfl fun h _ ↦ absurd (show (1 : Fin 2) = 0 from h) (by decide)

end Published3.Links.SimplicialCone
