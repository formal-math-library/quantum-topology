import Canon.Lemmas.Supplements.CobordismAction.PointEndomorphisms
import Canon.Lemmas.Supplements.CobordismAction.Proofs.LiftedEndomorphisms
import Canon.Lemmas.FurtherTheorems.TangleHypothesis.Proofs.FunctorsToGroupoid

/-!
# Singular grids of a space

The singular grids of a space are its maps out of products of simplices.  They form a diagram
equivalent to the constant one, and transformations to it from a diagram of sets are maps out of the
diagonal of that diagram.

## Main definitions

* `Supplements.singularGrids`: the singular grids of a space.
* `Supplements.mapsToGrids S X`: maps as transformations to the singular grids.

## Main results

* `Supplements.isWeakEquivalence_mapsToGrids`: all transformations are maps.
* `Supplements.isWeakEquivalence_constantGrids`: a point of a space is a grid up to homotopy.
-/

universe u

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite HigherCat CobordismProgram
open CobordismLurie.FunctorCategory CobordismLurie.AnyUniverse

attribute [local instance 10000] FunctorToTypes.monoidalClosed

noncomputable section

namespace Supplements

/-- The singular grids of a space. -/
def singularGrids : SSet.{0} ⥤ NUpleSimplicialSpace.{0} 3 :=
  internalHom.flip ⋙ (Functor.whiskeringLeft _ _ _).obj (shape (diagonalIndex 3)).op

/-- Maps to singular grids are the maps out of the diagonal. -/
def mapsToGridsIso (A : NUpleSimplicialSpace.{0} 3) (X : SSet.{0}) :
    Canon.mapSpace A (singularGrids.obj X) ≅
      (ihom ((diagonalAlong (diagonalIndex 3)).obj A)).obj X :=
  mapSpaceSingIso A X

/-- Maps to singular grids restrict as maps out of the diagonal. -/
theorem precomp_mapsToGridsIso {A A' : NUpleSimplicialSpace.{0} 3} (α : A' ⟶ A) (X : SSet.{0}) :
    Canon.mapSpace.precomp α (singularGrids.obj X) ≫ (mapsToGridsIso A' X).hom =
      (mapsToGridsIso A X).hom ≫ (pre ((diagonalAlong (diagonalIndex 3)).map α)).app X :=
  precomp_mapSpaceSingIso α X

/-- Maps to singular grids compose with maps of spaces as maps out of the diagonal. -/
theorem postcomp_mapsToGridsIso (A : NUpleSimplicialSpace.{0} 3) {X X' : SSet.{0}} (p : X ⟶ X') :
    Canon.mapSpace.postcomp A (singularGrids.map p) ≫ (mapsToGridsIso A X').hom =
      (mapsToGridsIso A X).hom ≫ (ihom ((diagonalAlong (diagonalIndex 3)).obj A)).map p := by
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun φ => ?_
  change mapSimplexEquiv A X' l (φ ≫ singularGrids.map p) =
    ((ihom ((diagonalAlong (diagonalIndex 3)).obj A)).map p).app l (mapSimplexEquiv A X l φ)
  refine Eq.trans ?_ (congrArg (((ihom ((diagonalAlong (diagonalIndex 3)).obj A)).map p).app l)
    (mapSimplexEquiv_apply A X l φ)).symm
  refine ((mapSimplexEquiv_apply A X' l _).trans (congrArg (fun v => SSet.yonedaEquiv (curry v))
    (diagonalEquiv_comp_map φ p))).trans ?_
  exact (congrArg SSet.yonedaEquiv (curry_natural_right _ p)).trans (SSet.yonedaEquiv_comp _ _)

/-- Presheaves of sets on multi-indices as diagrams of discrete small spaces. -/
abbrev smallDiscrete : ((Fin 3 → SimplexCategory)ᵒᵖ ⥤ Type) ⥤ NUpleSimplicialSpace.{0} 3 :=
  (Functor.whiskeringRight _ _ _).obj (SimplicialObject.const Type)

/-- The diagonal of a diagram of discrete spaces. -/
def diagonalDiscrete (S : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ Type) :
    (diagonalAlong (diagonalIndex 3)).obj (smallDiscrete.obj S) ≅ (diagonalIndex 3).op ⋙ S :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl

/-- Diagrams of discrete spaces in a larger universe. -/
def discreteLift (S : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ Type) :
    discreteCells.{u}.obj S ≅ smallDiscrete.obj S ⋙ SSet.uliftFunctor.{u, 0} :=
  NatIso.ofComponents (fun _ => NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl) fun _ => rfl

section Maps

variable (S : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ Type) (X : SSet.{0})

/-- Maps out of the diagonal of a diagram of sets, as transformations to the singular grids. -/
def mapsToSmallGrids : (ihom ((diagonalIndex 3).op ⋙ S)).obj X ⟶
    coherentNat (smallDiscrete.obj S) (singularGrids.obj X) :=
  (pre (diagonalDiscrete S).hom).app X ≫ (mapsToGridsIso (smallDiscrete.obj S) X).inv ≫
    mapsToCoherent _ _

/-- The same in a larger universe. -/
def mapsToGrids : SSet.uliftFunctor.{u, 0}.obj ((ihom ((diagonalIndex 3).op ⋙ S)).obj X) ⟶
    coherentNat (discreteCells.{u}.obj S) (liftUple.{u}.obj (singularGrids.obj X)) :=
  SSet.uliftFunctor.{u, 0}.map (mapsToSmallGrids S X) ≫ (coherentNatLiftIso _ _).hom ≫
    coherentNat.precomp (discreteLift S).hom _

/-- Into a Kan complex all transformations are maps. -/
theorem isWeakEquivalence_mapsToGrids [SSet.KanComplex X] :
    IsWeakEquivalence (mapsToGrids.{u} S X) := by
  have hS : Canon.IsInjectivelyFibrant (singularGrids.obj X) :=
    isInjectivelyFibrant_sing (fun α hα => isWeakEquivalence_realisation_map α hα) X
  have hD : IsIso ((pre (diagonalDiscrete S).hom).app X) :=
    inferInstanceAs (IsIso ((internalHom.map (diagonalDiscrete S).hom.op).app X))
  have := isIso_coherentNat_precomp (discreteLift.{u} S).hom
    (singularGrids.obj X ⋙ SSet.uliftFunctor.{u, 0})
  exact (CobordismGeneral.Localisation.isWeakEquivalence_uliftFunctor_map
    ((isWeakEquivalence_of_isIso _).comp ((isWeakEquivalence_of_isIso _).comp
      ((HigherCat.Bridge.isWeakEquivalence_iff _).1 (isWeakEquivalence_mapsToCoherent _ hS))))).comp
    ((isWeakEquivalence_of_isIso _).comp (isWeakEquivalence_of_isIso _))

variable {S X} {S' : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ Type} {X' : SSet.{0}}

/-- Transformations restrict as maps. -/
theorem mapsToGrids_precomp (α : S' ⟶ S) :
    SSet.uliftFunctor.{u, 0}.map ((pre (Functor.whiskerLeft (diagonalIndex 3).op α)).app X) ≫
        mapsToGrids S' X =
      mapsToGrids S X ≫ coherentNat.precomp (discreteCells.map α) _ := by
  have h₁ : (pre (Functor.whiskerLeft (diagonalIndex 3).op α)).app X ≫
      (pre (diagonalDiscrete S').hom).app X = (pre (diagonalDiscrete S).hom).app X ≫
        (pre ((diagonalAlong (diagonalIndex 3)).map (smallDiscrete.map α))).app X := by
    rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← pre_map, ← pre_map]
    rfl
  have h₂ : (pre ((diagonalAlong (diagonalIndex 3)).map (smallDiscrete.map α))).app X ≫
      (mapsToGridsIso (smallDiscrete.obj S') X).inv =
        (mapsToGridsIso (smallDiscrete.obj S) X).inv ≫
          Canon.mapSpace.precomp (smallDiscrete.map α) (singularGrids.obj X) := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, precomp_mapsToGridsIso]
  have h₃ : (pre (Functor.whiskerLeft (diagonalIndex 3).op α)).app X ≫ mapsToSmallGrids S' X =
      mapsToSmallGrids S X ≫ coherentNat.precomp (smallDiscrete.map α) _ := by
    rw [mapsToSmallGrids, mapsToSmallGrids, reassoc_of% h₁, reassoc_of% h₂, Category.assoc,
      Category.assoc, FurtherTheorems.TangleHypothesis.mapsToCoherent_comp_precomp]
  have h₄ : (discreteLift.{u} S').hom ≫ Functor.whiskerRight (smallDiscrete.map α)
    SSet.uliftFunctor = discreteCells.map α ≫ (discreteLift S).hom := rfl
  unfold mapsToGrids
  rw [← Functor.map_comp_assoc, h₃, Functor.map_comp_assoc,
    reassoc_of% map_precomp_coherentNatLiftIso, Category.assoc, Category.assoc,
    ← coherentNat.precomp_comp, h₄]
  exact congrArg (_ ≫ _ ≫ ·) (coherentNat.precomp_comp _ _ _)

/-- Transformations compose with maps of spaces as maps. -/
theorem mapsToGrids_postcomp (f : X ⟶ X') :
    SSet.uliftFunctor.{u, 0}.map ((ihom ((diagonalIndex 3).op ⋙ S)).map f) ≫ mapsToGrids S X' =
      mapsToGrids S X ≫ coherentNat.postcomp _ (liftUple.map (singularGrids.map f)) := by
  have h₁ : (ihom ((diagonalAlong (diagonalIndex 3)).obj (smallDiscrete.obj S))).map f ≫
      (mapsToGridsIso (smallDiscrete.obj S) X').inv = (mapsToGridsIso (smallDiscrete.obj S) X).inv ≫
        Canon.mapSpace.postcomp (smallDiscrete.obj S) (singularGrids.map f) := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, postcomp_mapsToGridsIso]
  have h₂ : (ihom ((diagonalIndex 3).op ⋙ S)).map f ≫ mapsToSmallGrids S X' =
      mapsToSmallGrids S X ≫ coherentNat.postcomp _ (singularGrids.map f) := by
    rw [mapsToSmallGrids, mapsToSmallGrids, ← reassoc_of% pre_comm_ihom_map, reassoc_of% h₁,
      Category.assoc, Category.assoc, mapsToCoherent_comp_postcomp]
  unfold mapsToGrids
  rw [← Functor.map_comp_assoc, h₂, Functor.map_comp_assoc,
    reassoc_of% map_postcomp_coherentNatLiftIso, Category.assoc, Category.assoc,
    ← coherentNat.precomp_postcomp]
  rfl

end Maps

section Constant

variable {X X' : SSet.{0}}

/-- The constant grids of a space. -/
def constantGrids : SSet.uliftFunctor.{u, 0} ⋙ Functor.const (Fin 3 → SimplexCategory)ᵒᵖ ⟶
    singularGrids ⋙ liftUple.{u} where
  app X := liftUple.{u}.map (FurtherTheorems.TangleHypothesis.constSing 3 X)
  naturality X X' f := by
    refine (liftUple.{u}.map_comp ((Functor.const _).map f) _).symm.trans
      ((congrArg liftUple.{u}.map ?_).trans (liftUple.{u}.map_comp _ (singularGrids.map f)))
    refine (diagonalEquiv (δ := diagonalIndex 3) _ X').injective ?_
    refine (diagonalEquiv_comp _ (FurtherTheorems.TangleHypothesis.constSing 3 X')).trans
      (Eq.trans ?_ (diagonalEquiv_comp_map (FurtherTheorems.TangleHypothesis.constSing 3 X) f).symm)
    refine (congrArg (_ ≫ ·) ((diagonalEquiv _ _).apply_symm_apply _)).trans
      (Eq.trans ?_ (congrArg (· ≫ f) ((diagonalEquiv _ _).apply_symm_apply _)).symm)
    rfl

/-- The constant grids are all grids up to homotopy. -/
theorem isWeakEquivalence_constantGrids [SSet.KanComplex X] (K : (Fin 3 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((constantGrids.{u}.app X).app K) :=
  CobordismGeneral.Localisation.isWeakEquivalence_uliftFunctor_map
    (FurtherTheorems.TangleHypothesis.isWeakEquivalence_constSing X K)

/-- The singular grids of a Kan complex form Kan complexes. -/
theorem kanComplex_singularGrids (X : SSet.{0}) [SSet.KanComplex X]
    (K : (Fin 3 → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((liftUple.{u}.obj (singularGrids.obj X)).obj K) :=
  have hS : Canon.IsInjectivelyFibrant (singularGrids.obj X) :=
    isInjectivelyFibrant_sing (fun α hα => isWeakEquivalence_realisation_map α hα) X
  (SSet.Ulift.kanComplex_iff _).2 (hS.kanComplex_obj K)

/-- A point of a space as a constant grid. -/
def gridAt (x : X _⦋0⦌) : pointUple ⟶ liftUple.{u}.obj (singularGrids.obj X) :=
  (Functor.const _).map (SSet.yonedaEquiv.symm (ULift.up x)) ≫ constantGrids.app X

/-- Constant grids map to those at the image of the point. -/
theorem gridAt_map (x : X _⦋0⦌) (f : X ⟶ X') :
    gridAt.{u} x ≫ liftUple.map (singularGrids.map f) = gridAt (f.app _ x) := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (constantGrids.{u}.naturality f).symm).trans ((Category.assoc _ _ _).symm.trans ?_))
  refine congrArg (· ≫ constantGrids.app X') (NatTrans.ext (funext fun _ => ?_))
  exact SSet.yonedaEquiv_symm_comp _ _

/-- Families of transformations to the singular grids of the point agree. -/
theorem hom_singularGrids_ext {A : NUpleSimplicialSpace.{u} 3} {W : SSet.{u}}
    (f g : W ⟶ coherentNat A (liftUple.{u}.obj (singularGrids.obj Δ[0]))) : f = g := by
  have h (K m) : Subsingleton (((liftUple.{u}.obj (singularGrids.obj Δ[0])).obj K).obj m) :=
    have : Subsingleton (SSet.stdSimplex.obj m.unop ⟶ (singularGrids.obj Δ[0]).obj K) :=
      ⟨fun _ _ => uncurry_injective (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
    have : Subsingleton (((singularGrids.obj Δ[0]).obj K).obj m) :=
      SSet.yonedaEquiv.symm.subsingleton
    inferInstanceAs (Subsingleton (ULift (((singularGrids.obj Δ[0]).obj K).obj m)))
  exact SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext (funext fun _ =>
    funext fun _ => SSet.hom_ext fun m => ConcreteCategory.hom_ext (C := Type u) _ _ fun _ =>
      (h _ m).elim _ _)

/-- Constant maps are constant transformations. -/
theorem const_mapsToGrids {S : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ Type} (x : X _⦋0⦌) :
    SSet.uliftFunctor.{u, 0}.map (curry (SSet.const x) : Δ[0] ⟶
        (ihom ((diagonalIndex 3).op ⋙ S)).obj X) ≫ mapsToGrids S X =
      SSet.const (coherentNat.ofNatTrans (toPointUple _ ≫ gridAt x)) := by
  let f : Δ[0] ⟶ X := SSet.yonedaEquiv.symm x
  let p : (Δ[0] : SSet.{0}) _⦋0⦌ := SSet.yonedaEquiv (𝟙 _)
  have hp : f.app _ p = x := SSet.yonedaEquiv.apply_symm_apply x
  have h : (curry (SSet.const x) : Δ[0] ⟶ (ihom ((diagonalIndex 3).op ⋙ S)).obj X) =
      curry (SSet.const p) ≫ (ihom _).map f := by
    rw [← curry_natural_right, SSet.const_comp, hp]
  have hx : SSet.const (coherentNat.ofNatTrans (toPointUple (discreteCells.{u}.obj S) ≫
      gridAt p)) ≫ coherentNat.postcomp _ (liftUple.map (singularGrids.map f)) =
        (SSet.const (coherentNat.ofNatTrans (toPointUple _ ≫ gridAt x)) :
          SSet.uliftFunctor.{u, 0}.obj Δ[0] ⟶ _) := by
    rw [SSet.const_comp, coherentNat.postcomp_ofNatTrans, Category.assoc, gridAt_map, hp]
  rw [h, Functor.map_comp_assoc, mapsToGrids_postcomp, ← hx]
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ coherentNat.postcomp _ _) (hom_singularGrids_ext _ _))

end Constant

end Supplements
