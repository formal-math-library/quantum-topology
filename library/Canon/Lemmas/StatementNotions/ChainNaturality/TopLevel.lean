/-
A linear map of minus complexes that does not commute with the variable.
-/
import Canon.Lemmas.FloerTheory.VertexSequences

/-!
# Maps to the top level

The minus complex at a vertex has the pairs `[x, i]` with `i < 0` as a basis.  A linear map that
sends every pair to one at the top level `-1` does not commute with the variable `U`.

## Main result

* `StatementNotions.ChainNaturality.not_isEquivariantChainMap_top`.
-/

open FloerAnalysis HeegaardFloer
open scoped Manifold ContDiff

namespace StatementNotions.ChainNaturality

/-- The map that sends every `[x, i]` to `[q x, -1]` is no equivariant chain map. -/
theorem not_isEquivariantChainMap_top {X : BasedThreeManifold} {s s' : X.SpinClass}
    (n : FloerVertex X Flavour.minus s) (m : FloerVertex X Flavour.minus s')
    (x : n.diagram.spinGenerators s) (q : n.diagram.spinGenerators s → m.diagram.spinGenerators s') :
    ¬ IsEquivariantChainMap n.chainU n.chainDifferential m.chainU m.chainDifferential
      (Finsupp.lmapDomain (ZMod 2) (ZMod 2)
        fun p : n.diagram.spinGenerators s × Flavour.minus.levels =>
          (q p.1, ⟨-1, show (-1 : ℤ) < 0 by norm_num⟩)) := fun h => by
  let top : Flavour.minus.levels := ⟨-1, show (-1 : ℤ) < 0 by norm_num⟩
  have h2 : (top : ℤ) - 1 ∈ Flavour.minus.levels := show (-1 - 1 : ℤ) < 0 by norm_num
  have hc := LinearMap.congr_fun h.1 (Finsupp.single (x, top) 1)
  have e₁ := (congrArg (Finsupp.lmapDomain (ZMod 2) (ZMod 2)
    fun p : n.diagram.spinGenerators s × Flavour.minus.levels => (q p.1, top))
      ((FloerTheory.VertexSequences.lowerLevel_single x top).1 h2)).trans Finsupp.mapDomain_single
  have e₂ := (congrArg m.chainU (Finsupp.mapDomain_single (f :=
    fun p : n.diagram.spinGenerators s × Flavour.minus.levels => (q p.1, top)) (a := (x, top))
      (b := (1 : ZMod 2)))).trans ((FloerTheory.VertexSequences.lowerLevel_single (q x) top).1 h2)
  have e := congrArg (fun p : m.diagram.spinGenerators s' × Flavour.minus.levels => (p.2 : ℤ))
    (Finsupp.single_left_injective one_ne_zero ((e₁.symm.trans hc).trans e₂))
  exact absurd (show (-1 : ℤ) = -1 - 1 from e) (by norm_num)

end StatementNotions.ChainNaturality
