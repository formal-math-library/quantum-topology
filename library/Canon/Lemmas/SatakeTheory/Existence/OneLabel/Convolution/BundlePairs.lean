import Canon.Lemmas.LanglandsTheory.Tori.DeRhamProducts
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.GraphFamilies

/-!
# Pairs of some of the bundles of a chain

## Main results

* `SatakeTheory.OneLabel.restrict_bundlePair`, `SatakeTheory.OneLabel.deRhamMap_restrict_bundlePair`.
-/

universe u

open CategoryTheory LanglandsStatement
open DerivedGeometry.ClassicalPrestack (deRhamMap)

namespace SatakeTheory.OneLabel

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {I J : Type} (φ : J → I) (i j : J)

/-- Two of some of the bundles. -/
theorem restrict_bundlePair : (LoopChain.restrict (k := k) (H := H) φ).comp (bundlePair k H i j) =
    bundlePair k H (φ i) (φ j) := by
  have e : φ ∘ ![i, j] = ![φ i, φ j] := funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  exact (rfl : _ = LoopChain.restrict (φ ∘ ![i, j])).trans (congrArg LoopChain.restrict e)

/-- Two of some of the bundles, on de Rham prestacks. -/
theorem deRhamMap_restrict_bundlePair {i' j' : I} (hi : φ i = i') (hj : φ j = j') :
    deRhamMap (LoopChain.restrict (k := k) (H := H) φ) ≫ deRhamMap (bundlePair k H i j) =
      deRhamMap (bundlePair k H i' j') := by
  subst hi hj
  exact (LanglandsTheory.deRhamMap_comp_eq _ _).trans (congrArg deRhamMap (restrict_bundlePair φ i j))

end SatakeTheory.OneLabel
