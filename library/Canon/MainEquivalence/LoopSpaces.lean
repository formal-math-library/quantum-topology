import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.BundlePairs
import Canon.MainEquivalence.FacedSpaces

/-!
# Chains of loops as spaces with faces

Chains of two, three and four bundles on a disc are spaces of pairs, triples and quadruples.

## Main definition

* `MainEquivalence.loopSpaces`
-/

universe u

open CategoryTheory HopfAlgebra DerivedGeometry SatakeTheory.OneLabel LanglandsStatement
open DerivedGeometry.ClassicalPrestack (deRhamMap)

noncomputable section

namespace MainEquivalence

/-- The de Rham prestacks of the chains of two, three and four bundles on a disc. -/
@[reducible] def loopSpaces (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H] :
    FacedSpaces (Prestack k) where
  pairs := (loopPrestack k H (Fin 2)).deRham
  triples := (loopPrestack k H (Fin 3)).deRham
  quadruples := (loopPrestack k H (Fin 4)).deRham
  pair i j := deRhamMap (bundlePair k H i j)
  edge i j := deRhamMap (bundlePair k H i j)
  triple a b c := deRhamMap (LoopChain.restrict ![a, b, c])
  triple_pair₀₁ a b c := deRhamMap_restrict_bundlePair ![a, b, c] 0 1 rfl rfl
  triple_pair₁₂ a b c := deRhamMap_restrict_bundlePair ![a, b, c] 1 2 rfl rfl
  triple_pair₀₂ a b c := deRhamMap_restrict_bundlePair ![a, b, c] 0 2 rfl rfl

end MainEquivalence

end
