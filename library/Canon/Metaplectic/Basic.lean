/-
Metaplectic modular categories.
-/
import Canon.Metaplectic.FusionRules
import Canon.TensorCat.FusionRules
import Canon.TensorCat.Unitary

/-!
# Metaplectic modular categories

Let `N > 1` be an odd integer.  A unitary modular category is called `N`-metaplectic when its
fusion rules are those of `SO(N)₂`, and metaplectic when this holds for some such `N`.

## Main definitions

* `Metaplectic.IsMetaplectic N C`: the braided fusion category `C` over `ℂ`, with a given
  dagger, is an `N`-metaplectic modular category.

Unitary modular categories are those of `TensorCat.IsUnitaryModular`; the fusion rules of
`SO(N)₂` are `Metaplectic.fusionCoeff N`.
-/

universe v u

namespace Metaplectic

open CategoryTheory MonoidalCategory TensorCat

/-- A braided fusion category `C` over `ℂ` with a dagger is `N`-metaplectic when `N > 1` is
odd, `C` is a unitary modular category and its fusion rules are those of `SO(N)₂`: some
family `L` of objects indexed by the labels `Label N hN` realises the fusion rules
`fusionCoeff N`, so that the `L a` are the simple objects of `C` up to isomorphism, `L one` is
the unit object and `L c` occurs `fusionCoeff N a b c` times in `L a ⊗ L b`.

Convention: the sources differ on the parity of `N`: Definition 3.1 of Ardonne–Cheng–Rowell–Wang, followed here, asks `N > 1` to be odd, while later authors use the word for even `N` too, where `SO(N)₂` has other fusion rules, not covered here; so `1 < N` and `Odd N` are part of the predicate, `N` is kept as an argument, and a metaplectic modular category is one that is `N`-metaplectic for some `N`.

See more: ardonne-cheng-rowell-wang-metaplectic p.3 -/
def IsMetaplectic (N : ℕ) (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [BraidedCategory C] [IsFusion ℂ C] [DaggerCategory C] : Prop :=
  1 < N ∧ ∃ hN : Odd N, IsUnitaryModular C ∧
    ∃ L : Label N hN → C, HasFusionRules ℂ (fusionCoeff N) L

end Metaplectic
