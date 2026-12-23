import Canon.Lemmas.MainEquivalence.Families.Proofs.PointActions

/-!
# Positions of components

Readings at points with an action have components, which are tuples of values with an action.  Their
positions are those of the reading, the action keeps them, and maps of components lie over the maps
of positions.

See more: Lurie, *Higher algebra*, Section 2.1.1.

## Main results

* `SatakeTheory.MainEquivalence.Deck.PointAction.position_read`: the positions.
* `SatakeTheory.MainEquivalence.Deck.PointAction.isHomLift_component`: the action keeps them.
* `SatakeTheory.MainEquivalence.Deck.PointAction.isHomLift_read`: maps of components.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat InfinityCat.Operators DerivedGeometry LanglandsSpectral SatakeTheory.CoarseFunctor
open InfinityCat.SegalFibration (mapHo)

namespace SatakeTheory.MainEquivalence.Deck.PointAction

variable {G : Type} [Group G] {k : Type u} [Field k] [CharZero k] {Y : Prestack k}
  {S O : Type (u + 1)} [Category.{0} S] [Category.{0} O] {F : S ⥤ O}
  {h : Action G F} {π : O ⥤ FinPtd.{u + 1}} {Φ : S ⥤ FinPtd.{u + 1}}
  {ι : PositionEmbedding Φ (F ⋙ π) (𝟭 FinPtd.{u + 1})} {W : SSet.{u + 1}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ DGAlgebra k} {s : G → (Y ⟶ Y)}
  (R : PointAction h ι ω β s) {𝒳 : SSet.{u + 1}} {q : 𝒳 ⟶ nerve O}
  {j : 𝒳 ⟶ correspondenceFamily ω β (moduleFamilyProj k)}
  (hj : j ≫ correspondenceFamily.proj ω β (moduleFamilyProj k) = q)
  (hq : IsCoCartesianFibration q) {x y : S} (hs : ∀ σ τ, s σ ≫ s τ = s (σ * τ))
  (X : ActedOver (indexFunctor q) fun σ => (h.act σ).app x)

/-- The positions of components. -/
theorem position_read : (valuePositions Y).obj ((R.read hj hq).obj X.lift.obj) = Φ.obj x :=
  Functor.congr_obj (readPositions_index hj (actedPositions h ι R.act_positions) R.points_operation
    R.points_base hq) X.lift.obj

/-- **The actions keep the positions.** -/
theorem isHomLift_component (σ : G) :
    (valuePositions Y).IsHomLift (𝟙 (Φ.obj x)) ((R.component hj hq hs X).move σ).hom := by
  have e := readPositions_index hj (actedPositions h ι R.act_positions) R.points_operation
    R.points_base hq
  have h₁ := Functor.congr_hom e (X.lift.move σ).hom
  have h₂ : (valuePositions Y).IsHomLift (𝟙 (Φ.obj x))
      ((R.read hj hq).mapIso (X.lift.move σ)).hom :=
    IsHomLift.of_fac' _ _ _ (Functor.congr_obj e _) (Functor.congr_obj e _)
      (h₁.trans (congrArg (fun g => _ ≫ g ≫ _) (Φ.map_id x)))
  exact @IsHomLift.eqToHom_comp_lift _ _ _ _ (valuePositions Y) _ _ _ _ (𝟙 (Φ.obj x)) _ h₂ _
    (Functor.congr_obj (R.moveBase_read hj hq σ) X.lift.obj)

variable {X} {X' : ActedOver (indexFunctor q) fun σ => (h.act σ).app y}

/-- Maps of components at their positions. -/
theorem isHomLift_read {g : x ⟶ y} {φ : X.obj ⟶ X'.obj}
    (hφ : (indexFunctor q).IsHomLift (F.map g) φ) :
    (valuePositions Y).IsHomLift (Φ.map g) ((R.read hj hq).map (X.liftMap g φ hφ)) :=
  IsHomLift.of_fac' _ _ _ (R.position_read hj hq X) (R.position_read hj hq X')
    (Functor.congr_hom (readPositions_index hj (actedPositions h ι R.act_positions)
      R.points_operation R.points_base hq) (X.liftMap g φ hφ))

end SatakeTheory.MainEquivalence.Deck.PointAction

end
