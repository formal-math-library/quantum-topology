import Canon.Lemmas.SatakeTheory.Existence.Rigidity.ColourTuples
import Canon.Lemmas.SatakeTheory.Existence.Strata.Restrictions
import Canon.Lemmas.SatakeTheory.LocalHecke.Proofs.ColourTransport

/-!
# Restrictions of tuples to loci

An operator that restricts one colour of a tuple to a locus, where labels agree along one partition
and are disjoint for another, does so on the tuples of points.

## Main results

* `SatakeTheory.RestrictsTo.exists_tuple`: the tuples of the restriction are those in the locus.
-/

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement
open SatakeTheory.LocalHecke (toInputIdentity)

namespace SatakeTheory

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))
  {Y W : FactorisationOperad.{u + 1}} {f : Y ⟶ W} {r : Fin Y.index.card}

/-- **Tuples restrict** to those whose points agree and are disjoint as prescribed. -/
theorem RestrictsTo.exists_tuple {R C : Setoid (Y.colour r).Label} (hf : RestrictsTo f r R C) :
    ∃ (s : Fin W.index.card) (hs : f.index r = some s), (∀ s', s' = s) ∧
      (W.colour s).size ≤ (Y.colour r).size ∧
      (∀ i j, R i j → i ≠ j → (W.colour s).size < (Y.colour r).size) ∧
      (∀ {B : CommAlgCat.{u} k} (y : (colourTuples X (W.colour s)).obj B) {i j}, R i j →
        ((restrictTuples X (toInputIdentity hs)).app B y).1 i =
          ((restrictTuples X (toInputIdentity hs)).app B y).1 j) ∧
      ∀ {B : CommAlgCat.{u} k} (x : (colourTuples X (Y.colour r)).obj B),
        (∀ i j, R i j → x.1 i = x.1 j) → (∀ i j, ¬ C i j →
          LiesOffGraphs (fun _ : PUnit.{1} => (x.1 i).left) (𝟙 _) (x.1 j).left) →
            ∃ y : (colourTuples X (W.colour s)).obj B,
              (restrictTuples X (toInputIdentity hs)).app B y = x := by
  obtain ⟨s, hs, hsu, hR, hC⟩ := hf.exists_label
  have hsurj := hf.surjective r s hs
  refine ⟨s, hs, hsu, ?_, fun i j h hne => ?_, fun y i j h => congrArg y.1 ((hR i j).2 h),
    fun {B} x hx hx' => ?_⟩
  · simpa using Fintype.card_le_of_surjective _ hsurj
  · simpa using Fintype.card_lt_of_surjective_not_injective _ hsurj fun hinj =>
      hne (hinj ((hR i j).2 h))
  · let g := Function.surjInv hsurj
    have hg : ∀ i, f.label r s hs (g i) = i := Function.surjInv_eq hsurj
    refine ⟨⟨fun i => x.1 (g i), fun i j h => hx' _ _ fun h' => h ?_⟩, Subtype.ext (funext fun i =>
      hx _ _ ((hR _ _).1 (hg _)))⟩
    have := (hC _ _).2 h'
    rwa [hg, hg] at this

end SatakeTheory
