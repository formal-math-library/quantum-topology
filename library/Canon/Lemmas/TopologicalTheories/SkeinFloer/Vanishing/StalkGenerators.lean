/-
Canonical generators of the stalks of the vanishing cycles of all families of charts.
-/
import Canon.TopologicalTheories.SkeinFloer.LagrangianPair
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Sheafified.StalkMap

/-!
# Generators of the stalks of vanishing cycles

For a pair whose intersection is covered by open pieces `Z i` with degrees `d i`, a system of
generators chooses, for every family of charts and every critical point over a piece, a generator
of the stalk of the cohomology sheaf of degree `d i`, locally given by a section and preserved by
the maps of families, the other cohomology sheaves having zero stalks there.  It is what the
gluing of the perverse sheaf needs from the local computation.

## Main definitions

* `FarTopology.SkeinFloer.StalkGenerators`.
-/

open CategoryTheory Limits TopologicalSpace Opposite TopCat.Sheaf.Microlocal

noncomputable section

namespace FarTopology.SkeinFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- A natural system of generators of the stalks of the vanishing cycles of all families. -/
structure StalkGenerators (L : PairData V) (k : Type) [Field k] {ι : Type}
    (Z : ι → Opens L.intersection) (d : ι → ℤ) where
  /-- The elements, meant at points over a piece in the degree of the piece. -/
  gen : ∀ (c : ChartFamily L) (z : c.crit) (j : ℤ),
    (moduleStalk k z).obj ((c.vanishingCycles k).homology j)
  /-- Outside the degree of the piece the stalks vanish. -/
  isZero : ∀ (c : ChartFamily L) (z : c.crit) (i : ι) (j : ℤ), c.toIntersection z ∈ Z i →
    j ≠ d i → IsZero ((moduleStalk k z).obj ((c.vanishingCycles k).homology j))
  /-- In the degree of the piece the element generates freely. -/
  bijective : ∀ (c : ChartFamily L) (z : c.crit) (i : ι), c.toIntersection z ∈ Z i →
    Function.Bijective fun a : k => a • gen c z (d i)
  /-- The elements are locally germs of one section. -/
  exists_section : ∀ (c : ChartFamily L) (z : c.crit) (i : ι), c.toIntersection z ∈ Z i →
    ∃ (O : Opens c.crit) (_ : z ∈ O) (s : ((c.vanishingCycles k).homology (d i)).presheaf.obj
      (op O)), ∀ (z' : c.crit) (h' : z' ∈ O), c.toIntersection z' ∈ Z i →
        ((c.vanishingCycles k).homology (d i)).presheaf.germ O z' h' s = gen c z' (d i)
  /-- Maps of families preserve them. -/
  natural : ∀ (c' c : ChartFamily L) (g : ChartFamily.Hom c' c) (z : c'.crit) (i : ι),
    c'.toIntersection z ∈ Z i →
      stalkHomologyMap (g.vanishingCyclesPullback k) z (d i) (gen c (g.critMap z) (d i)) =
        gen c' z (d i)

end FarTopology.SkeinFloer

end
