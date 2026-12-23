import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Isomorphism.Squares
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.TwistComplex
import Canon.StatementNotions.WebsterWilliamson.ClosedPart

/-!
# Twists of the sections with support

The twist of Weil sheaves by a unit commutes with the restriction to open substacks and with the
derived sections with support in closed substacks.

## Main results

* `Supplements.WebsterWilliamson.nonempty_support_unitTwist_iso`
-/

open CategoryTheory DerivedCategory WebsterWilliamson QuotientStack FurtherNotions.WebsterWilliamson

noncomputable section

namespace Supplements.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]

/-- The restriction to an open substack commutes with twists. -/
def restrictionTwistIso (U : OpenPart S) (u : Rˣ) :
    Weil.restriction F U R ⋙ Weil.unitTwist (Weil.openSubstack U) F u ≅
      Weil.unitTwist S F u ⋙ Weil.restriction F U R :=
  NatIso.ofComponents (fun V ↦ ObjectProperty.isoMk _ (Endofunctor.Algebra.isoMk (Iso.refl _) (by
    refine ((congrArg (· ≫ _) ((frobeniusPullback _ F R).map_id _)).trans
      (Category.id_comp _)).trans (Eq.trans ?_ (Category.comp_id _).symm)
    ext m : 2
    rfl))) fun φ ↦ ObjectProperty.hom_ext _ (Endofunctor.Algebra.ext
      ((Category.comp_id _).trans (Category.id_comp _).symm))

/-- The cohomology sheaves with support in a closed substack, on an open part, commute with
twists. -/
theorem nonempty_support_unitTwist_iso (U V : OpenPart S) (u : Rˣ) (j : ℤ)
    (K : Plus (WeilSystem S F R)) :
    let G := Weil.closedPart F R U true ⋙ Plus.homologyFunctor _ j ⋙ Weil.closedImage F R U ⋙
      Weil.restriction F V R
    Nonempty (G.obj ((Weil.unitTwist S F u).mapDerivedPlus.obj K) ≅
      (Weil.unitTwist _ F u).obj (G.obj K)) := by
  intro G
  let T := kernelMap (restrictionTwistIso (F := F) U u)
  let β : Weil.closedImage F R U ⋙ Weil.unitTwist S F u ≅ T ⋙ Weil.closedImage F R U := Iso.refl _
  have : T.Additive := ⟨rfl⟩
  obtain ⟨i⟩ := nonempty_rightAdjoint_square β
  exact ⟨(Weil.restriction F V R).mapIso ((Weil.closedImage F R U).mapIso
    ((Plus.homologyFunctor _ j).mapIso (i.symm.app K) ≪≫ (T.mapDerivedPlusHomologyIso j).app _) ≪≫
      β.symm.app _) ≪≫ (restrictionTwistIso V u).symm.app _⟩

end Supplements.WebsterWilliamson
