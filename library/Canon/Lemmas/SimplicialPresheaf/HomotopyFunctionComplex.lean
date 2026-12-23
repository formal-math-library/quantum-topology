/-
Local fibrant diagrams of simplicial sets by homotopy function complexes.
-/
import Canon.AlgebraicTopology.SimplicialSpace.GammaSegal
import Canon.Lemmas.ComparisonTheorems.LocalObject.TargetInvariance
import Canon.FurtherNotions.LocalObject

/-!
# Local fibrant diagrams by homotopy function complexes

An injectively fibrant diagram `Z` of simplicial sets is local for a class `S` of maps when these
induce weak equivalences of homotopy function complexes into `Z`.  For such a `Z` this can be tested
with the mapping spaces into `Z` itself.

## Main results

* `CategoryTheory.SimplicialPresheaf.isLocal_iff_homotopyFunctionComplex`
-/

universe u

open CategoryTheory Limits ComparisonTheorems.LocalObject

namespace CategoryTheory.SimplicialPresheaf

variable {J : Type u} [SmallCategory J]

/-- **Local objects by homotopy function complexes**: `IsLocal S Z` says that `Z` is fibrant in the
injective model structure and that each `s : A ⟶ B` in `S` induces a weak equivalence
`map(B, Z) ⟶ map(A, Z)` of homotopy function complexes, formed with any fibrant replacement of
`Z`. -/
theorem isLocal_iff_homotopyFunctionComplex (S : MorphismProperty (J ⥤ SSet.{u}))
    (Z : J ⥤ SSet.{u}) : IsLocal S Z ↔ injectiveFibrations J (terminal.from Z) ∧
      ∀ (R : FibrantReplacement Z) ⦃A B : J ⥤ SSet.{u}⦄ (s : A ⟶ B), S s →
        SSet.weakEquivalences ((homotopyFunctionComplex R).map s.op) :=
  ⟨fun h => ⟨h.1, fun R _ _ s hs => (weakEquivalences_precomp_iff
      (fun A => weakEquivalences_postcomp A R.weakEquivalence h.1 R.fibrant) s).1 (h.2 s hs)⟩,
    fun h => ⟨h.1, fun _ _ s hs =>
      h.2 ⟨Z, 𝟙 Z, fun _ => SSet.KanHomotopy.weakEquivalences_isIso _, h.1⟩ s hs⟩⟩

end CategoryTheory.SimplicialPresheaf
