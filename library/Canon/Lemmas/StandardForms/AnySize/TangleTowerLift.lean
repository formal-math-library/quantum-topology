import Canon.HigherCat.LevelwiseHolim.Cone
import Canon.Lemmas.StandardForms.AnySize.CoherentHomLift
import Canon.StandardForms.AnySize.TangleTower

/-!
# The tower of tangle theories at a lifted target

A small target, lifted to a larger universe, has the lifted tower of monoidal functors out of the
tangles, and the map from field theories to the homotopy limit of that tower is the lift of the
small map.

## Main definitions

* `StandardForms.AnySize.monoidalFunLift`: monoidal functors out of lifted tangles to a lifted
  target.
* `StandardForms.AnySize.pointedDiagramLift`: the pointed diagram of a lifted delooping.

## Main results

* `StandardForms.AnySize.monoidalFunLift_evalPoint`: evaluation at the point.
* `StandardForms.AnySize.functorsLift_toTowerLimit`: the map to the limit of the tower.
-/

universe w

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite HigherCat
open HigherBord HigherTangle CobordismLurie

noncomputable section

namespace StandardForms.AnySize

section Holim

variable {n : ℕ} {J : Type} [SmallCategory J] {X : J ⥤ NUpleSimplicialSpace.{0} n}
  {X' : J ⥤ NUpleSimplicialSpace.{w} n}

/-- The point in a larger universe maps to the lifted point. -/
def unitLift : 𝟙_ (J ⥤ SSet.{w}) ⟶ 𝟙_ (J ⥤ SSet.{0}) ⋙ SSet.uliftFunctor.{w, 0} where
  app _ := { app := fun _ => TypeCat.ofHom fun _ => ULift.up PUnit.unit }

/-- The homotopy limit of a small diagram, lifted, maps to the homotopy limit of a diagram to which
the levels of the lifted one map. -/
def holimLift (e : X ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{w, 0} ⟶ X') :
    levelwiseHolim X ⋙ SSet.uliftFunctor.{w, 0} ⟶ levelwiseHolim X' where
  app K := (coherentNatLift _ _).hom ≫ coherentNat.precomp unitLift _ ≫
    coherentNat.postcomp _ (Functor.whiskerRight e ((evaluation _ _).obj K))
  naturality K K' f := by
    refine SSet.hom_ext fun q => ConcreteCategory.hom_ext _ _ fun φ => Subtype.ext ?_
    funext m σ
    exact congrArg (fun t => (unitLift.app σ.left ▷ _ ≫ liftHom (φ.down.1 m σ)) ≫ t)
      ((e.app σ.right).naturality f)

/-- The homotopy limit of a small diagram, lifted, is the homotopy limit of the lifted diagram. -/
theorem isIso_holimLift (e : X ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{w, 0} ⟶ X')
    [IsIso e] (K : (Fin n → SimplexCategory)ᵒᵖ) : IsIso ((holimLift e).app K) := by
  have : IsIso (unitLift.{w} (J := J)) :=
    ⟨{ app := fun _ => { app := fun _ => TypeCat.ofHom fun _ => PUnit.unit } }, rfl, rfl⟩
  have h₁ (G : J ⥤ SSet.{w}) : IsIso (coherentNat.precomp (unitLift.{w} (J := J)) G) :=
    ⟨coherentNat.precomp (inv unitLift) G,
      by rw [← coherentNat.precomp_comp, IsIso.inv_hom_id, coherentNat.precomp_id],
      by rw [← coherentNat.precomp_comp, IsIso.hom_inv_id, coherentNat.precomp_id]⟩
  have h₂ : IsIso (coherentNat.postcomp (𝟙_ (J ⥤ SSet.{w}))
      (Functor.whiskerRight e ((evaluation _ _).obj K))) :=
    ⟨coherentNat.postcomp _ (inv (Functor.whiskerRight e ((evaluation _ _).obj K))),
      by rw [← coherentNat.postcomp_comp, IsIso.hom_inv_id, coherentNat.postcomp_id],
      by rw [← coherentNat.postcomp_comp, IsIso.inv_hom_id, coherentNat.postcomp_id]⟩
  exact IsIso.comp_isIso' (coherentNatLift _ _).isIso_hom (IsIso.comp_isIso' (h₁ _) h₂)

/-- The lift of homotopy limits is compatible with the maps of strict cones. -/
theorem lift_comp_holimLift
    (e : X ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{w, 0} ⟶ X')
    {Y : NUpleSimplicialSpace.{0} n} {Y' : NUpleSimplicialSpace.{w} n}
    (a : Y ⋙ SSet.uliftFunctor.{w, 0} ⟶ Y') (c : (Functor.const J).obj Y ⟶ X)
    (c' : (Functor.const J).obj Y' ⟶ X')
    (h : ∀ j, Functor.whiskerRight (c.app j) SSet.uliftFunctor.{w, 0} ≫ e.app j = a ≫ c'.app j) :
    Functor.whiskerRight (levelwiseHolim.lift X c) SSet.uliftFunctor.{w, 0} ≫ holimLift e =
      a ≫ levelwiseHolim.lift X' c' := by
  refine NatTrans.ext (funext fun K => SSet.hom_ext fun q => ConcreteCategory.hom_ext _ _ fun z =>
    Subtype.ext (funext fun m => funext fun σ => ?_))
  ext r t
  have h₁ := congrArg (fun f => (f.app K).app r (ULift.up ((Y.obj K).map
    (SSet.stdSimplex.objEquiv t.2.2).op z.down))) (h σ.right)
  have h₂ := NatTrans.naturality_apply (a.app K) (SSet.stdSimplex.objEquiv t.2.2).op z
  exact h₁.trans (congrArg (((c'.app σ.right).app K).app r) h₂)

end Holim

section Tower

variable {k : ℕ} (m : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} k)

/-- The maps of the lifted tower are restriction along stabilisation. -/
theorem liftedFunctorTower_map (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} k) :
    (liftedFunctorTower k C).map (homOfLE (m.le_add_right 1)).op = liftedFunctorTransition m C :=
  Functor.ofOpSequence_map_homOfLE_succ _ m

/-- Monoidal functors out of the lifted tangles to a lifted target are the lifted monoidal
functors. -/
def monoidalFunLift (G : Fin 2 × (Fin (m + k) → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) :
    Tang.monoidalFun m k G ⋙ SSet.uliftFunctor.{w, 0} ≅
      liftedMonoidalFun m k (G ⋙ SSet.uliftFunctor.{w, 0}) :=
  coherentHomLift _ _ _

/-- Evaluation at the lifted point, at a lifted target, is the lifted evaluation. -/
theorem monoidalFunLift_evalPoint (G : Fin 2 × (Fin (m + k) → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) :
    (monoidalFunLift.{w} m G).hom.app (op (zeroIndex k)) ≫
        liftedMonoidalFun.evalPoint m k (G ⋙ SSet.uliftFunctor.{w, 0}) =
      SSet.uliftFunctor.{w, 0}.map (Tang.monoidalFun.evalPoint m k G) :=
  coherentHomLift_evalAt _ _ _ _

/-- The pointed diagram of a lifted delooping is the lifted pointed diagram. -/
def pointedDiagramLift (X : NUpleSimplicialSpace.{0} (m + k)) (x : X.Obj) :
    HigherTangle.pointedDiagram X x ⋙ SSet.uliftFunctor.{w, 0} ≅
      pointedDiagram (X ⋙ SSet.uliftFunctor.{w, 0}) (ULift.up x) :=
  eqToIso (arrowFunctor_comp _ _) ≪≫ Functor.uncurry.mapIso (ComposableArrows.isoMk₁
    (NatIso.ofComponents fun _ => NatIso.ofComponents fun _ => Equiv.toIso
      { toFun := fun _ => PUnit.unit
        invFun := fun _ => ULift.up PUnit.unit
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }) (Iso.refl _) rfl)

/-- Restriction along stabilisation, at a lifted target. -/
theorem monoidalFunLift_transition :
    Functor.whiskerRight (functorTransition m C) SSet.uliftFunctor.{w, 0} ≫
        (monoidalFunLift m (underlyingEm.pointed m C)).hom =
      (monoidalFunLift (m + 1) (underlyingEm.pointed (m + 1) C)).hom ≫
        liftedFunctorTransition m (liftGamma.{w} C) := by
  refine (coherentHomLift_map _ _ _ _).trans (congrArg (fun t => _ ≫ coherentHom.map
    (G := underlyingEm.pointed (m + 1) C ⋙ SSet.uliftFunctor.{w, 0}) _ _ _ t) ?_)
  exact eqToHom_map ((Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{w, 0}) _

/-- The tower of monoidal functors at a lifted target is the lifted tower. -/
def towerLift : Tang.functorTower k C ⋙ (Functor.whiskeringRight _ _ _).obj
    SSet.uliftFunctor.{w, 0} ⟶ liftedFunctorTower k (liftGamma.{w} C) :=
  NatTrans.ofOpSequence (fun m => (monoidalFunLift m (underlyingEm.pointed m C)).hom) fun m => by
    refine Eq.trans ?_ ((monoidalFunLift_transition m C).trans ?_)
    · exact congrArg (fun t => Functor.whiskerRight t SSet.uliftFunctor.{w, 0} ≫ _)
        (Functor.ofOpSequence_map_homOfLE_succ _ m)
    · exact congrArg (_ ≫ ·) (liftedFunctorTower_map m _).symm

/-- The comparison of the towers is an isomorphism. -/
instance isIso_towerLift : IsIso (towerLift.{w} C) :=
  have : ∀ m, IsIso ((towerLift.{w} C).app m) := fun m =>
    (monoidalFunLift m.unop (underlyingEm.pointed m.unop C)).isIso_hom
  NatIso.isIso_of_isIso_app _

/-- Symmetric monoidal functors between lifted `Γ`-objects are the lifted functors. -/
def functorsLift (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} k) :
    symmMonoidalFun A C ⋙ SSet.uliftFunctor.{w, 0} ≅
      symmMonoidalFun (liftGamma.{w} A) (liftGamma.{w} C) :=
  coherentHomLift _ _ _

/-- Restriction from framed bordisms to tangles, at a lifted target. -/
theorem functorsLift_restriction :
    Functor.whiskerRight (Tang.restriction m C) SSet.uliftFunctor.{w, 0} ≫
        (monoidalFunLift m (underlyingEm.pointed m C)).hom =
      (functorsLift C (PBordFrGamma k k)).hom ≫ liftedRestriction m (liftGamma.{w} C) :=
  coherentHomLift_map _ _ _ _

/-- **The map to the limit of the tower, at a lifted target**, is the lift of the small one. -/
theorem functorsLift_toTowerLimit :
    Functor.whiskerRight (Tang.toTowerLimit k C) SSet.uliftFunctor.{w, 0} ≫
        holimLift (towerLift.{w} C) =
      (functorsLift C (PBordFrGamma k k)).hom ≫ liftedToTowerLimit k (liftGamma.{w} C) :=
  lift_comp_holimLift _ _ _ _ fun j => functorsLift_restriction j.unop C

end Tower

end StandardForms.AnySize
