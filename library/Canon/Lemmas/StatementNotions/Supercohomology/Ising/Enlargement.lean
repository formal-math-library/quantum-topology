import Canon.Lemmas.StatementNotions.Supercohomology.ContextEnlargement
import Canon.Lemmas.StatementNotions.Supercohomology.EnlargedParity
import Canon.Lemmas.StatementNotions.Supercohomology.Ising.WordPassage
import Canon.Lemmas.StatementNotions.Supercohomology.PassagePseudofunctor
import Canon.Lemmas.StatementNotions.Supercohomology.RestrictedPassage

/-!
# Contexts enlarged by an Ising category

The completed products of contexts with an Ising category are enlargements.  The sign `-1` gives
them endomorphisms of order two with a passage.

## Main definitions

* `StatementNotions.IsingCategory.enlargement I`: the enlargement.
* `StatementNotions.IsingCategory.passages I`: the passages.
-/

open CategoryTheory HigherFusion

noncomputable section

namespace StatementNotions.IsingCategory

open FurtherProofs
open FurtherProofs.MultifusionClassification (BimoduleContext)

variable (I : IsingCategory)

theorem isEquivalence_central (i : Fin 1) :
    ((I.context 0).toCentralCat.central.fn i).IsEquivalence :=
  isEquivalence_toChargeUnit I.words _ I.essImage_words i

/-- The completed products of contexts with an Ising category. -/
def enlargement : SimplicialEnlargement invertibleContexts :=
  StatementNotions.enlargement (V := (I.context 0).toCentralCat) (I.context 0).isInvertible
    I.isEquivalence_central

/-- The passages of the enlarged contexts. -/
def passages : EnlargedPassages I.enlargement (-Complex.I) where
  passage {n} X := KappaPassage.enlarge (V := ((I.context 0).toCentralCat.reindex fun _ => 0))
    ((I.kappaPassage 0).reindex fun _ => 0) (X.1 : BimoduleContext ℂ n.unop.len).toCentralCat
  isMap f := KappaPassage.isMap_enlarge _ f.1.1
  isMap_restrict {m _} φ X := KappaPassage.isMap_restrictEnlarged (ω := Fin 1) (fun _ => 0)
    φ.unop.toOrderHom (RelativeProduct.isCompletedDelooping (I.context 0).isInvertible
      I.isEquivalence_central) (X.1 : BimoduleContext ℂ m.unop.len).toCentralCat (I.kappaPassage 0)
  parity {n} _ := KappaPassage.enlarged_map_parity (V := (I.context n.unop.len).toCentralCat) _
    ((I.kappaPassage 0).reindex fun _ => 0) (@conjugates_kappa I n.unop.len) I.half_kappa

end StatementNotions.IsingCategory
