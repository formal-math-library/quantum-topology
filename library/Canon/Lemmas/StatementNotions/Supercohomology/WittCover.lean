import Canon.Lemmas.CobordismGeneral.Localisation.SmallUniverse
import Canon.Lemmas.HigherFusion.FusionTwo.SuperspaceLift
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Kan.Zigzag
import Canon.Lemmas.StatementNotions.Supercohomology.WittKernel

/-!
# Supercohomology and the connective cover of the Witt space

The source defines `Σ⁴SH` as the connective cover of the Witt space over super vector spaces, which
is the component of `sVect`, and `SH⁴(X)` as the homotopy classes of maps of superspaces from `X` to
it.  Here `Σ⁴SH` is a space of cocycles.  As the two superspaces are equivalent
(`areEquivalent_supercohomologySpace_wittCover`), `SH⁴(X)` is that of the source.

## Main definitions

* `HigherFusion.Superspace.component`: a component of a superspace.
* `StatementNotions.wittCover`: the connective cover of the Witt space.

## Main results

* `StatementNotions.exists_equiv_wittCover`: the comparison.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat

universe u

namespace HigherFusion.Superspace

/-- The action of `Bℤ/2` fixes the vertices of a simplex. -/
theorem map_smulApp_vertex (Y : Superspace.{u}) {n : SimplexCategoryᵒᵖ} (f : n ⟶ op ⦋0⦌)
    (z : BZTwo.{u}.X.obj n) (y : Y.X.obj n) :
    Y.X.map f (smulApp BZTwo.X Y.X z y) = Y.X.map f y := by
  have h : BZTwo.{u}.X.map f z = oneApp BZTwo.{u}.X (op ⦋0⦌) := ComposableArrows.ext₀ rfl
  exact (map_smulApp BZTwo.X Y.X f z y).trans
    ((congrArg (fun w => smulApp BZTwo.X Y.X w (Y.X.map f y)) h).trans
      (oneApp_smulApp BZTwo.X Y.X _))

/-- The component `c` of a superspace: the simplices whose vertices all lie in `c`. -/
noncomputable def component (Y : Superspace.{u}) (c : SSet.π₀ Y.X) : Superspace.{u} where
  X :=
    { obj n := {y : Y.X.obj n // ∀ f : n ⟶ op ⦋0⦌, SSet.π₀.mk (Y.X.map f y) = c}
      map θ := ↾fun y => ⟨Y.X.map θ y.1, fun f =>
        (congrArg _ (Functor.map_comp_apply Y.X θ f y.1)).symm.trans (y.2 (θ ≫ f))⟩
      map_id n := by
        ext y
        exact congrArg (fun m => m y.1) (Y.X.map_id n)
      map_comp f g := by
        ext y
        exact congrArg (fun m => m y.1) (Y.X.map_comp f g) }
  mod :=
    { smul :=
        { app := fun n => ↾fun x => ⟨smulApp BZTwo.X Y.X x.1 x.2.1, fun f =>
            (congrArg _ (map_smulApp_vertex Y f x.1 x.2.1)).trans (x.2.2 f)⟩
          naturality := fun n m θ => by
            ext x
            exact (map_smulApp BZTwo.X Y.X θ x.1 x.2.1).symm }
      one_smul := by
        refine NatTrans.ext (funext fun n => ?_)
        ext x
        exact oneApp_smulApp BZTwo.X Y.X x.2.1
      mul_smul := by
        refine NatTrans.ext (funext fun n => ?_)
        ext x
        exact mulApp_smulApp BZTwo.X Y.X x.1.1 x.1.2 x.2.1 }

/-- Two superspaces are equivalent if a zigzag of weak equivalences joins them. -/
abbrev AreEquivalent (Y Z : Superspace.{u}) : Prop :=
  Relation.EqvGen (fun A B : Superspace.{u} => ∃ g : A ⟶ B, IsEquivariantWeakEquivalence g) Y Z

end HigherFusion.Superspace

open HigherFusion WittContext

namespace StatementNotions

/-- The connective cover `Witt(sVect)⟨1⟩` of the Witt space: the component of `sVect`. -/
noncomputable def wittCover : Superspace.{1} :=
  (witt ℂ).component (component (Delooping.context (ComplementaryLemmas.SuperFusion.smallSuper ℂ)))

/-- **The classes in `SH⁴(X)` are those of the source**, as `Σ⁴SH` is equivalent to the connective
cover of the Witt space (`areEquivalent_supercohomologySpace_wittCover`).  They are the homotopy
classes of maps of superspaces from `X` to any Kan complex `K` equivalent to this cover, and this is
natural in `X`. -/
theorem exists_equiv_wittCover {K : Superspace.{1}} [SSet.KanComplex K.X]
    (hK : Superspace.AreEquivalent wittCover K)
    (h : Superspace.AreEquivalent (Superspace.lift.obj supercohomologySpace) wittCover) :
    ∃ e : ∀ X : Superspace.{0}, supercohomologyFour.obj (op X) ≃
        SSet.π₀ (Superspace.mapSpace (Superspace.lift.obj X) K),
      ∀ {X X' : Superspace.{0}} (f : X ⟶ X') (x : supercohomologyFour.obj (op X')),
        e X (supercohomologyFour.map f.op x) =
          SSet.mapπ₀ (Superspace.mapSpacePre (Superspace.lift.map f) K) (e X' x) := by
  have : SSet.KanComplex (Superspace.lift.obj supercohomologySpace).X :=
    CobordismGeneral.Localisation.kanComplex_ulift supercohomologySpace.X
  obtain ⟨e, he⟩ := Superspace.exists_equiv_lift supercohomologySpace
  obtain ⟨e', he'⟩ := FurtherProofs.exists_equiv_mapSpace_of_eqvGen (h.trans _ _ _ hK)
  exact ⟨fun X => (e X).trans (e' _), fun f x => (congrArg (e' _) (he f x)).trans (he' _ _)⟩

end StatementNotions
