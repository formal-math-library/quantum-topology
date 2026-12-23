import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.Cone
import Canon.Published3.SimplicialSet.ConeMap

/-!
# The cone on a simplicial set

`Published3.simplicialCone L` is the pushout that collapses the end `L × {1}` of the cylinder
`L × Δ[1]` to a point; `SSet.cone L` describes its simplices.  The two are isomorphic, compatibly
with the quotient map, the base, the cone point and the maps out of the cone.

## Main definitions

* `iso L`: the isomorphism.

## Main results

* `quotientMap_comp_iso_hom`, `base_comp_iso_hom`, `iso_hom_conePoint`, `iso_hom_comp_desc`.
-/

universe u

open CategoryTheory Limits MonoidalCategory Simplicial SSet

namespace Published3.Links.SimplicialCone

variable {L X : SSet.{u}}

/-- The end `1` of the cylinder goes to the tip of the cone. -/
theorem ι₁_comp_body (L : SSet.{u}) : ι₁ ≫ cone.body L = const (cone.tip L) :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun l =>
    cone.eq_tip_of_mem (x := (ι₁ ≫ cone.body L).app _ l) fun _ => rfl

/-- The end `1` of the cylinder goes to the cone point. -/
theorem ι₁_comp_quotientMap (L : SSet.{u}) :
    ι₁ ≫ simplicialCone.quotientMap L = const (simplicialCone.conePoint L) := by
  refine pushout.condition.trans ?_
  rw [← SSet.yonedaEquiv.symm_apply_apply (pushout.inr _ _), yonedaEquiv_symm_zero, comp_const]
  rfl

/-- Maps out of the cone agree if they do on the cylinder and at the tip. -/
theorem cone_hom_ext {f g : cone L ⟶ X} (h : cone.body L ≫ f = cone.body L ≫ g)
    (ht : f.app _ (cone.tip L) = g.app _ (cone.tip L)) : f = g := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_
  by_cases hx : stdSimplex.asOrderHom (ConeSimplex.height x) 0 = 0
  · exact congrArg (fun φ : L ⊗ Δ[1] ⟶ X =>
      φ.app m (ConeSimplex.below x hx, ConeSimplex.height x)) h
  · have hx' := cone.eq_tip_of_mem (x := x) fun i => le_antisymm (Fin.le_last _)
      ((Fin.one_le_of_ne_zero hx).trans ((stdSimplex.asOrderHom _).monotone (Fin.zero_le i)))
    rw [hx']
    exact (NatTrans.naturality_apply f _ _).trans
      ((congrArg _ ht).trans (NatTrans.naturality_apply g _ _).symm)

/-- The map out of the cone given by a map of the cylinder, on the cylinder. -/
theorem quotientMap_comp_desc (h : L ⊗ Δ[1] ⟶ X) (x : X _⦋0⦌) (hx : ι₁ ≫ h = const x) :
    simplicialCone.quotientMap L ≫ simplicialCone.desc h x hx = h :=
  pushout.inl_desc _ _ _

/-- The map out of the cone given by a map of the cylinder, at the cone point. -/
theorem desc_conePoint (h : L ⊗ Δ[1] ⟶ X) (x : X _⦋0⦌) (hx : ι₁ ≫ h = const x) :
    (simplicialCone.desc h x hx).app _ (simplicialCone.conePoint L) = x :=
  (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv (pushout.inr_desc _ _ _)).trans
      (SSet.yonedaEquiv.apply_symm_apply x))

/-- Maps out of the cone agree if they do on the cylinder and at the cone point. -/
theorem simplicialCone_hom_ext {f g : simplicialCone L ⟶ X}
    (h : simplicialCone.quotientMap L ≫ f = simplicialCone.quotientMap L ≫ g)
    (hp : f.app _ (simplicialCone.conePoint L) = g.app _ (simplicialCone.conePoint L)) : f = g :=
  pushout.hom_ext h (SSet.yonedaEquiv.injective
    ((SSet.yonedaEquiv_comp _ _).trans (hp.trans (SSet.yonedaEquiv_comp _ _).symm)))

/-- **The two cones are isomorphic.** -/
noncomputable def iso (L : SSet.{u}) : simplicialCone L ≅ cone L where
  hom := simplicialCone.desc (cone.body L) (cone.tip L) (ι₁_comp_body L)
  inv := cone.desc (simplicialCone.quotientMap L) (simplicialCone.conePoint L)
    (ι₁_comp_quotientMap L)
  hom_inv_id := by
    refine simplicialCone_hom_ext ?_ ?_
    · rw [← Category.assoc, quotientMap_comp_desc, cone.body_desc, Category.comp_id]
    · exact (congrArg _ (desc_conePoint _ _ (ι₁_comp_body L))).trans
        (cone.desc_tip _ _ (ι₁_comp_quotientMap L))
  inv_hom_id := by
    refine cone_hom_ext ?_ ?_
    · rw [← Category.assoc, cone.body_desc, quotientMap_comp_desc, Category.comp_id]
    · exact (congrArg _ (cone.desc_tip _ _ (ι₁_comp_quotientMap L))).trans
        (desc_conePoint _ _ (ι₁_comp_body L))

/-- The isomorphism is compatible with the quotient maps from the cylinder. -/
theorem quotientMap_comp_iso_hom (L : SSet.{u}) :
    simplicialCone.quotientMap L ≫ (iso L).hom = cone.body L :=
  quotientMap_comp_desc _ _ (ι₁_comp_body L)

/-- The isomorphism is compatible with the bases. -/
theorem base_comp_iso_hom (L : SSet.{u}) :
    simplicialCone.base L ≫ (iso L).hom = cone.base L :=
  (Category.assoc _ _ _).trans (congrArg _ (quotientMap_comp_iso_hom L))

/-- The isomorphism carries the cone point to the tip. -/
theorem iso_hom_conePoint (L : SSet.{u}) :
    (iso L).hom.app _ (simplicialCone.conePoint L) = cone.tip L :=
  desc_conePoint _ _ (ι₁_comp_body L)

/-- The isomorphism is compatible with the maps out of the cone that are given by maps of the
cylinder. -/
theorem iso_hom_comp_desc (h : L ⊗ Δ[1] ⟶ X) (x : X _⦋0⦌) (hx : ι₁ ≫ h = const x) :
    (iso L).hom ≫ cone.desc h x hx = simplicialCone.desc h x hx := by
  refine simplicialCone_hom_ext ?_ ?_
  · rw [← Category.assoc, quotientMap_comp_iso_hom, cone.body_desc, quotientMap_comp_desc]
  · exact (congrArg _ (iso_hom_conePoint L)).trans
      ((cone.desc_tip _ _ hx).trans (desc_conePoint _ _ hx).symm)

end Published3.Links.SimplicialCone
