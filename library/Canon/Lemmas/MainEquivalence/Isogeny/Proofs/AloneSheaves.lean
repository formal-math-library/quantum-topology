import Canon.LanglandsStatement.LocalSystem.NilpotentSupport
import Canon.Lemmas.MainEquivalence.Isogeny.AloneLabels
import Canon.Lemmas.SatakeTheory.Tori.Localisation.Proofs.LabelSquares
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.FamilyMap
import Canon.MainEquivalence.SpectralRestriction

/-!
# Sheaves on local systems with new labels alone

A sheaf on local systems pulls back to the local systems with tuples of points, for all sets of new
labels.  Restriction along a map of prestacks `W ⟶ W'` keeps these pullbacks.

## Main definitions

* `SatakeTheory.noMarks`: the modules with new labels, none of them marked.
* `SatakeTheory.aloneSheaves`: the pullbacks.
* `MainEquivalence.plainRestriction`: restriction of sheaves on local systems, without scalars.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat Limits MonoidalCategory
  CartesianMonoidalCategory LanglandsStatement SatakeTheory

noncomputable section

namespace SatakeTheory

/-- The modules with new labels, none of them marked. -/
def noMarks : ModuleMarks (NewLabels.over.{u + 1} (PlainOperator.moduleObject 0) ⋙
    LabelledOperator.relabel ⋙ PlainOperator.toHecke) (ULift.{u} (Fin 0)) where
  card_points _ := rfl
  card_scalars _ := rfl
  mark _ i := i.down.elim0
  label_mark _ i := i.down.elim0

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- **Sheaves on local systems, pulled back to those with tuples** for all sets of new labels. -/
def aloneSheaves : nerve AloneLabels.{u + 1} ⊗ (Prestack.QCoh (localSystems X W) : SSet.{u + 1}) ⟶
    aloneModules (plainProj (spectralFamily.proj X W)) :=
  pullback.lift
    (pullback.lift ((β_ _ _).hom ≫
        Prestack.underlyingPullback (forgetTuple X W (ULift.{u} (Fin 0))) ▷ _ ≫
        noMarks.tupleReading X W)
      (fst _ _ ≫ nerveMap (NewLabels.over _ ⋙ LabelledOperator.relabel)) rfl)
    (fst _ _) (pullback.lift_snd _ _ _)

end SatakeTheory

namespace MainEquivalence

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) {W W' : Prestack k}
  (r : W ⟶ W')

/-- Restriction of sheaves on local systems, without scalars. -/
abbrev plainRestriction :
    plainPart (spectralFamily.proj X W') ⟶ plainPart (spectralFamily.proj X W) :=
  pulledMap (spectralRestriction X r) (spectralRestriction_proj X r) _

end MainEquivalence

end
