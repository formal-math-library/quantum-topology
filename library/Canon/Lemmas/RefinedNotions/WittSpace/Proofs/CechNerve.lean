/-
Contexts over super vector spaces are the Čech nerve of the map to the Witt space.
-/
import Canon.HigherFusion.FusionTwo.Classification.Witt
import Canon.Lemmas.RefinedNotions.WittSpace.Proofs.Pairs
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.Proofs.Gluing
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.WordModel
import Canon.Lemmas.FurtherProofs.MultifusionClassification.NonzeroNerves
import Canon.Lemmas.FurtherProofs.SimplicialSpaces.Proofs.Effective

/-!
# The Čech nerve of the Witt space

The simplicial category `WittContext k` has the braided fusion categories with Müger centre `sVect`
in level `0`, and the Witt equivalences between two of them in level `1`.  Its realisation is the
Witt space `witt k`, and `wittClass k` is the map `[-]` from level `0` to it.  We prove that the
levels are those of the Čech nerve of this map.  So the paths of the Witt space between braided
fusion categories are the Witt equivalences: realising neither adds nor identifies any.

`B` and `W` are Kan complexes that stand for level `0` and for the Witt space.

## Main results

* `RefinedNotions.WittSpace.isWeakEquivalence_toLifts_wittClass`: all levels;
* `RefinedNotions.WittSpace.exists_isWeakEquivalence_wittEquivalences`: Witt equivalences as paths.
-/

universe u

open CategoryTheory HigherCat HigherFusion Opposite FurtherProofs
open FurtherProofs.MultifusionClassification

namespace RefinedNotions.WittSpace

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {B W : SSet.{u + 1}}
  [SSet.KanComplex B] [SSet.KanComplex W] {v : (wittVertices k).X ⟶ B} {w : (witt k).X ⟶ W}
  {Br : B ⟶ W}

/-- **The simplicial category of contexts is the Čech nerve of the map `[-]`**: `n + 1` braided
fusion categories with all Witt equivalences between them are a map to the Witt space from the
contractible simplicial set of families of elements of `{0, …, n}`, and a braided fusion category
over its value at each element. -/
theorem isWeakEquivalence_toLifts_wittClass (hv : IsWeakEquivalence v) (hw : IsWeakEquivalence w)
    (h : v ≫ Br = (wittClass k).hom ≫ w) (n : ℕ) :
    IsWeakEquivalence (FiniteSets.toLifts (A := contextNerve k) v w Br h ⟨n⟩) :=
  FiniteSets.isWeakEquivalence_toLifts
    (gluesUpToHomotopy_contextNerve_of <| gluesUpToHomotopy_bimoduleNerve fun _ =>
      isWeakEquivalence_toAlgebroids_of fun _ m => (wordModel m).contracts) hv hw h ⟨n⟩

/-- **Witt equivalences are the paths of the Witt space**: the space of Witt equivalences between
two braided fusion categories over `sVect` is the homotopy fibre product of the map `[-]` with
itself, over the braided fusion categories at its ends. -/
theorem exists_isWeakEquivalence_wittEquivalences (hv : IsWeakEquivalence v)
    (hw : IsWeakEquivalence w) (h : v ≫ Br = (wittClass k).hom ≫ w) :
    ∃ f : nerve (WittContext.{u, u} k 1) ⟶ hoPullback Br Br, IsWeakEquivalence f ∧
      f ≫ hoPullback.fst Br Br = nerveMap (WittContext.reindex fun _ => 0) ≫ v ∧
      f ≫ hoPullback.snd Br Br = nerveMap (WittContext.reindex fun _ => 1) ≫ v :=
  exists_isWeakEquivalence_hoPullback (A := contextNerve k)
    (gluesUpToHomotopy_contextNerve_of <| gluesUpToHomotopy_bimoduleNerve fun _ =>
      isWeakEquivalence_toAlgebroids_of fun _ m => (wordModel m).contracts) hv (w := w) hw h

end RefinedNotions.WittSpace
