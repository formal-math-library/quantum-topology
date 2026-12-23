import Canon.Lemmas.CategoryTheory.Adjunction.ExchangeEquivalence
import Canon.Lemmas.CategoryTheory.Monoidal.ExchangeProjection

/-!
# The projection formula along equivalences of squares

In a square of monoidal left adjoints whose other two sides are equivalences the exchange maps are
invertible, so the projection formula passes from one side to the other.

## Main results

* `StatementNotions.isIso_exchangeMap_of_equivalences`: the exchange maps.
* `StatementNotions.isIso_projectionMap_of_equivalences`: the projection formula.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace StatementNotions

variable {A B A' B' : Type*} [Category* A] [Category* B] [Category* A'] [Category* B']
  {P : A ⥤ B} {Q : A ⥤ A'} {P' : A' ⥤ B'} {Q' : B ⥤ B'} {R : B ⥤ A} {R' : B' ⥤ A'}
  (adjP : P ⊣ R) (adjP' : P' ⊣ R')

/-- **Exchange maps along equivalences**: a square commuting up to isomorphism whose horizontal
sides are equivalences has invertible exchange maps. -/
theorem isIso_exchangeMap_of_equivalences (e : Q ⋙ P' ≅ P ⋙ Q') [Q.IsEquivalence]
    [Q'.IsEquivalence] (Y : B) : IsIso (Adjunction.exchangeMap adjP adjP' e.hom Y) := by
  refine (Adjunction.isIso_exchangeMap_iff_of_universal_counit adjP adjP' e.hom (adjP.counit.app Y)
    (e.hom.app (R.obj Y) ≫ Q'.map (adjP.counit.app Y))
    (fun V => adjP.bijective_map_comp_counit Y V) (fun V => ?_) (𝟙 _) (by simp)).2
    (inferInstance)
  let i := Q.objObjPreimageIso V
  let α : (V ⟶ Q.obj (R.obj Y)) ≃ (Q.objPreimage V ⟶ R.obj Y) :=
    (i.homCongr (Iso.refl _)).symm.trans (Functor.FullyFaithful.ofFullyFaithful Q).homEquiv.symm
  let β : (Q.objPreimage V ⟶ R.obj Y) ≃ (P'.obj V ⟶ Q'.obj Y) :=
    (adjP.homEquiv _ _).symm.trans ((Functor.FullyFaithful.ofFullyFaithful Q').homEquiv.trans
      (((e.app _).symm.trans (P'.mapIso i)).homCongr (Iso.refl _)))
  suffices h : (fun z : V ⟶ Q.obj (R.obj Y) =>
      P'.map z ≫ e.hom.app (R.obj Y) ≫ Q'.map (adjP.counit.app Y)) = α.trans β from
    h ▸ (α.trans β).bijective
  funext z
  obtain ⟨w, hw⟩ := Q.map_surjective (i.hom ≫ z)
  obtain rfl : i.inv ≫ Q.map w = z := by simp [hw]
  have hn := e.hom.naturality w
  dsimp only [Functor.comp_obj, Functor.comp_map] at hn
  simp [α, β, Iso.homCongr, Functor.FullyFaithful.homEquiv, Adjunction.homEquiv_counit,
    reassoc_of% hn]

variable [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory A'] [MonoidalCategory B']
  [P.Monoidal] [Q.Monoidal] [P'.Monoidal] [Q'.Monoidal]

/-- **The projection formula along equivalences**: in a square commuting up to a monoidal
isomorphism whose horizontal sides are equivalences, the projection formula for one vertical side
gives it for the other. -/
theorem isIso_projectionMap_of_equivalences (e : Q ⋙ P' ≅ P ⋙ Q') [NatTrans.IsMonoidal e.hom]
    [Q.IsEquivalence] [Q'.IsEquivalence] (h : ∀ X Y, IsIso (adjP.projectionMap X Y))
    (X' : A') (Y' : B') : IsIso (adjP'.projectionMap X' Y') := by
  let X := Q.objPreimage X'
  let Y := Q'.objPreimage Y'
  have := h X Y
  have := isIso_exchangeMap_of_equivalences adjP adjP' e Y
  have := isIso_exchangeMap_of_equivalences adjP adjP' e (P.obj X ⊗ Y)
  have key := Adjunction.map_projectionMap_exchangeMap adjP adjP' e.hom X Y
  have : IsIso (δ Q X (R.obj Y) ≫ Q.obj X ◁ Adjunction.exchangeMap adjP adjP' e.hom Y ≫
      adjP'.projectionMap (Q.obj X) (Q'.obj Y) ≫ R'.map (e.hom.app X ▷ Q'.obj Y)) := by
    rw [← key]
    infer_instance
  have : IsIso (Q.obj X ◁ Adjunction.exchangeMap adjP adjP' e.hom Y ≫
      adjP'.projectionMap (Q.obj X) (Q'.obj Y) ≫ R'.map (e.hom.app X ▷ Q'.obj Y)) :=
    IsIso.of_isIso_comp_left (δ Q X (R.obj Y)) _
  have : IsIso (adjP'.projectionMap (Q.obj X) (Q'.obj Y) ≫
      R'.map (e.hom.app X ▷ Q'.obj Y)) :=
    IsIso.of_isIso_comp_left (Q.obj X ◁ Adjunction.exchangeMap adjP adjP' e.hom Y) _
  have : IsIso (adjP'.projectionMap (Q.obj X) (Q'.obj Y)) :=
    IsIso.of_isIso_comp_right _ (R'.map (e.hom.app X ▷ Q'.obj Y))
  let i := Q.objObjPreimageIso X'
  let j := Q'.objObjPreimageIso Y'
  have : IsIso (adjP'.projectionMap (Q.obj X) Y') :=
    IsIso.of_isIso_fac_left (adjP'.projectionMap_naturality_right (Q.obj X) j.hom)
  exact IsIso.of_isIso_fac_left (adjP'.projectionMap_naturality_left i.hom Y')

end StatementNotions
