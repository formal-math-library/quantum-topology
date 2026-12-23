import Canon.Lemmas.HigherCat.HomotopyPullbackPasting
import Canon.Lemmas.Supplements.CobordismAction.DoubleLoops
import Canon.Lemmas.Supplements.CobordismAction.Proofs.MapsToEndomorphisms
import Canon.Lemmas.Supplements.CobordismAction.Proofs.SingularGrids

/-!
# Double loops are 2-endomorphisms

Let `X` be a pointed space, seen as an `(∞,3)`-category with an object.  The grids of
2-endomorphisms of this object are the double loops of `X`: both are the transformations from cells
to the singular grids of `X` that are the base point where one of the first two directions is
constant.

## Main result

* `Supplements.exists_doubleLoops_pointEndomorphisms`: naturally in `X`, the double loops and the
  2-endomorphisms of the base point are equivalent.
-/

universe u

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits HigherCat
open CobordismProgram CobordismLurie.AnyUniverse

attribute [local instance 10000] FunctorToTypes.monoidalClosed

noncomputable section

namespace Supplements

section Relative

variable {L A : SSet.{0}} (i : L ⟶ A) {X : SSet.{0}} (x : X _⦋0⦌)

/-- Relative maps are constant on the given part. -/
theorem forget_pre : relativeMaps.forget i X x ≫ (pre i).app X =
    SSet.stdSimplex.isTerminalObj₀.from _ ≫ curry (SSet.const x) :=
  pullback.condition.trans (congrArg (· ≫ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))

/-- Relative maps are a homotopy fibre of the restriction to the given part. -/
theorem isHomotopyPullback_relativeMaps [Mono i] [SSet.KanComplex X] :
    IsHomotopyPullback (relativeMaps.forget i X x) (SSet.stdSimplex.isTerminalObj₀.from _)
      ((pre i).app X) (curry (SSet.const x)) := by
  have := fibration_pre_app i X
  have := kanComplex_stdSimplex_zero.{0}
  have h := IsPullback.of_hasPullback ((pre i).app X)
    (curry (SSet.const x) : Δ[0] ⟶ (ihom L).obj X)
  exact CobordismSingularities.Pullback.isHomotopyPullback_of_isPullback_of_fibration_left
    (cast (congrArg (IsPullback _ · _ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)) h)

variable {J : Type*} [Category* J] {L A : J ⥤ SSet.{0}} (i : L ⟶ A) {X Y : PointedSpace}

/-- Pointed maps restrict as maps. -/
theorem pointedMaps_map_forget {j k : Jᵒᵖ} (g : j ⟶ k) :
    ((pointedMaps i).obj X).map g ≫ relativeMaps.forget (i.app k.unop) X.space X.point =
      relativeMaps.forget (i.app j.unop) X.space X.point ≫ (pre (A.map g.unop)).app X.space := by
  refine (relativeMaps.map_forget (i.naturality g.unop).symm (f := 𝟙 X.space) rfl).trans ?_
  rw [CategoryTheory.Functor.map_id, Category.comp_id]

/-- Pointed maps compose as maps. -/
theorem pointedMaps_app_forget (f : X ⟶ Y) (j : Jᵒᵖ) :
    ((pointedMaps i).map f).app j ≫ relativeMaps.forget (i.app j.unop) Y.space Y.point =
      relativeMaps.forget (i.app j.unop) X.space X.point ≫ (ihom (A.obj j.unop)).map f.1 := by
  refine (relativeMaps.map_forget (l := 𝟙 _) (a := 𝟙 _) (by simp) f.2.1).trans ?_
  rw [pre_id]
  rfl

end Relative

section Loops

variable (X : PointedSpace) (K : (Fin 3 → SimplexCategory)ᵒᵖ)

/-- The looped part of a cell, as a part of a product of simplices. -/
abbrev loopedDiagonal : loopedCell ⋙ (Functor.whiskeringLeft _ _ (Type)).obj (diagonalIndex 3).op ⟶
    yoneda ⋙ (Functor.whiskeringLeft _ _ (Type)).obj (diagonalIndex 3).op :=
  Functor.whiskerRight loopedCell.ι _

/-- Double loops as transformations to the singular grids. -/
def loopTransformations : (liftUple.{u}.obj (doubleLoops.obj X)).obj K ⟶
    coherentNat (cellDiscrete.{u}.obj K.unop) (liftUple.{u}.obj (singularGrids.obj X.space)) :=
  SSet.uliftFunctor.{u, 0}.map (relativeMaps.forget (loopedDiagonal.app K.unop) X.space X.point) ≫
    mapsToGrids (yoneda.obj K.unop) X.space

/-- They are the base point on the looped part of the cell. -/
theorem isConstantOn_loopTransformations :
    IsConstantOn (gridAt X.point) (loopedDiscrete.ι.app K.unop) (loopTransformations.{u} X K) := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (mapsToGrids_precomp (loopedCell.ι.app K.unop)).symm).trans ?_)
  refine (Functor.map_comp_assoc SSet.uliftFunctor.{u, 0} _ _ _).symm.trans ?_
  refine (congrArg (SSet.uliftFunctor.{u, 0}.map · ≫ _) (forget_pre _ _)).trans ?_
  refine (Functor.map_comp_assoc SSet.uliftFunctor.{u, 0} _ _ _).trans ?_
  exact (congrArg (_ ≫ ·) (const_mapsToGrids _)).trans (SSet.comp_const _ _)

/-- All transformations that are the base point there are double loops up to homotopy. -/
theorem isHomotopyPullback_loopTransformations : IsHomotopyPullback (loopTransformations.{u} X K)
    (SSet.stdSimplex.isTerminalObj₀.from _) (coherentNat.precomp (loopedDiscrete.ι.app K.unop) _)
    (SSet.const (coherentNat.ofNatTrans (toPointUple _ ≫ gridAt X.point))) := by
  have := X.kanComplex
  have := kanComplex_stdSimplex_zero.{0}
  have : Mono (loopedDiagonal.app K.unop) := (NatTrans.mono_iff_mono_app _).2 fun _ =>
    (mono_iff_injective _).2 fun _ _ => Subtype.ext
  have h := isHomotopyPullback_uliftFunctor.{u}
    (isHomotopyPullback_relativeMaps (loopedDiagonal.app K.unop) X.point)
  exact (isHomotopyPullback_iff_of_isWeakEquivalence (isWeakEquivalence_id _)
    (isWeakEquivalence_mapsToGrids _ _) (isWeakEquivalence_of_isIso (SSet.Ulift.simplexIso ⦋0⦌).hom)
    (isWeakEquivalence_mapsToGrids _ _) (Category.id_comp _).symm
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (mapsToGrids_precomp _)
    ((const_mapsToGrids X.point).trans (SSet.comp_const _ _).symm) h.w
    ((isConstantOn_loopTransformations X K).trans (SSet.comp_const _ _).symm)).1 h

variable {X K} {L : (Fin 3 → SimplexCategory)ᵒᵖ}

/-- These transformations are natural in the cell. -/
theorem map_loopTransformations (g : K ⟶ L) :
    (liftUple.{u}.obj (doubleLoops.obj X)).map g ≫ loopTransformations X L =
      loopTransformations X K ≫ coherentNat.precomp (cellDiscrete.map g.unop) _ := by
  refine (Functor.map_comp_assoc SSet.uliftFunctor.{u, 0} _ _ _).symm.trans ?_
  refine (congrArg (SSet.uliftFunctor.{u, 0}.map · ≫ _) (pointedMaps_map_forget _ g)).trans ?_
  refine (Functor.map_comp_assoc SSet.uliftFunctor.{u, 0} _ _ _).trans ?_
  exact (congrArg (_ ≫ ·) (mapsToGrids_precomp (yoneda.map g.unop))).trans
    (Category.assoc _ _ _).symm

/-- These transformations are natural in the pointed space. -/
theorem app_loopTransformations {Y : PointedSpace} (f : X ⟶ Y) :
    (liftUple.{u}.map (doubleLoops.map f)).app K ≫ loopTransformations Y K =
      loopTransformations X K ≫ coherentNat.postcomp _ (liftUple.map (singularGrids.map f.1)) := by
  refine (Functor.map_comp_assoc SSet.uliftFunctor.{u, 0} _ _ _).symm.trans ?_
  refine (congrArg (SSet.uliftFunctor.{u, 0}.map · ≫ _) (pointedMaps_app_forget _ f K)).trans ?_
  refine (Functor.map_comp_assoc SSet.uliftFunctor.{u, 0} _ _ _).trans ?_
  exact (congrArg (_ ≫ ·) (mapsToGrids_postcomp f.1)).trans (Category.assoc _ _ _).symm

end Loops

/-- The singular grids of pointed spaces. -/
abbrev pointedGrids : PointedSpace ⥤ NUpleSimplicialSpace.{u} 3 where
  obj X := liftUple.obj (singularGrids.obj X.space)
  map f := liftUple.map (singularGrids.map f.1)

/-- The constant grids of pointed spaces. -/
def toPointedGrids : constUples.{u} ⟶ pointedGrids where
  app X := constantGrids.app X.space
  naturality _ _ f := constantGrids.naturality f.1

/-- **Double loops are 2-endomorphisms**: the 2-endomorphisms of the base point of a pointed space
are its double loops, naturally in the space. -/
theorem exists_doubleLoops_pointEndomorphisms :
    ∃ (M : PointedSpace ⥤ NUpleSimplicialSpace.{u} 3) (a : doubleLoops ⋙ liftUple.{u} ⟶ M)
      (b : pointEndomorphisms.{u} ⟶ M), (∀ X K, IsWeakEquivalence ((a.app X).app K)) ∧
        ∀ X K, IsWeakEquivalence ((b.app X).app K) := by
  let a : doubleLoops ⋙ liftUple.{u} ⟶ pointedEndomorphisms (basePoint ≫ toPointedGrids) :=
    { app X := toObjectEndomorphisms (loopTransformations X)
        (fun _ _ g => map_loopTransformations g) (isConstantOn_loopTransformations X)
      naturality X Y f := comp_toObjectEndomorphisms _ _ _ _ _ _ _ _ (app_comp_map _ f)
        fun _ => app_loopTransformations f }
  refine ⟨_, a, pointedEndomorphisms.map toPointedGrids rfl, fun X K => ?_, fun X K => ?_⟩
  · have := X.kanComplex
    exact (isConstantOn_loopTransformations X K).isWeakEquivalence_toLiftSpace _
      (kanComplex_singularGrids X.space) (isHomotopyPullback_loopTransformations X K)
  · have := X.kanComplex
    exact isWeakEquivalence_objectEndomorphisms_map
      (fun _ => (SSet.Ulift.kanComplex_iff _).2 X.kanComplex) (kanComplex_singularGrids X.space)
      isWeakEquivalence_constantGrids rfl K

end Supplements
