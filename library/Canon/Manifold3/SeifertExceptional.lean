/-
The exceptional class in the classification of closed Seifert manifolds.
-/
import Canon.Manifold3.ExceptionalList

/-!
# Exceptional Seifert manifolds

Normalised Seifert invariants classify closed oriented Seifert manifolds up to homeomorphism, apart
from the closed manifolds on the exceptional list, which have fibrations that are not isomorphic:
the 3-sphere, `S¹ × S²`, lens spaces, the manifolds fibred both over the sphere and over the
projective plane, and one flat manifold.  It is not the class of a geometry.  The spherical
manifolds over `(2,3,3)`, `(2,3,4)` and `(2,3,5)` have one fibration each and the fibrations of the
3-torus all have the same invariants, so neither is exceptional.

Every exceptional manifold has a fibration over one of a few small bases.  Proofs by cases set all
symbols over these bases apart, whatever their `b`, which is a wider class.

## Main definitions

* `Manifold3.SeifertSymbol.IsExceptional`: the symbol is of one of six kinds, given by its base.
* `Manifold3.IsExceptionalSeifert o`: the manifold oriented by `o` is on the exceptional list.
-/

open scoped Manifold

universe u v

namespace Manifold3

/-- A tuple `(b; ε, g; (α₁, β₁), …, (α_r, β_r))` is **exceptional** when it is of one of six
kinds:

1. `ε = o`, `g = 0`, `r ≤ 2`, as for the 3-sphere, lens spaces and `S² × S¹`;
2. `ε = o`, `g = 0`, `r = 3` and at least two of the `α_i` are `2`, as for prism manifolds;
3. `ε = n`, `g = 1`, `r ≤ 1`, a projective plane as base;
4. `ε = o`, `g = 0`, `r = 4` and all four `α_i` are `2`;
5. `ε = n`, `g = 1`, `r = 2` and both `α_i` are `2`;
6. `ε = n`, `g = 2`, `r = 0`, a Klein bottle as base.

Only `ε`, `g` and the multiplicities enter.  Wilkes's proposition gives a condition that two
distinct fibrations of a closed manifold force; Hatcher's list holds the closed manifolds with
fibrations that are not isomorphic.  The list here is the one outside which the normalised
invariants classify the manifolds; over the last three bases only `b = -2`, `-1` and `0`,
respectively, give `e = 0`.

See more: standard textbooks
Convention: sources differ (Wilkes p.24: covered by S³, S²×R, T³; Hatcher 2.3: shorter list): taken: classification's list by ε, g, α_i (bases of non-isotopic fibrations less T²), not geometry: (2,3,3), (2,3,4), (2,3,5), T³ off: one fibration up to iso; b never enters: 4–6 take Nil, wider than Hatcher's e = 0. -/
def SeifertSymbol.IsExceptional (I : SeifertSymbol) : Prop :=
  (I.orientableBase = true ∧ I.genus = 0 ∧ Multiset.card I.pairs ≤ 2) ∨
  (I.orientableBase = true ∧ I.genus = 0 ∧ Multiset.card I.pairs = 3 ∧
    2 ≤ Multiset.count 2 (I.pairs.map Prod.fst)) ∨
  (I.orientableBase = false ∧ I.genus = 1 ∧ Multiset.card I.pairs ≤ 1) ∨
  (I.orientableBase = true ∧ I.genus = 0 ∧ Multiset.card I.pairs = 4 ∧
    ∀ x ∈ I.pairs, x.1 = 2) ∨
  (I.orientableBase = false ∧ I.genus = 1 ∧ Multiset.card I.pairs = 2 ∧
    ∀ x ∈ I.pairs, x.1 = 2) ∨
  (I.orientableBase = false ∧ I.genus = 2 ∧ Multiset.card I.pairs = 0)

/-- The 3-manifold `M` oriented by `o` is an **exceptional Seifert manifold** when it is on the
exceptional list of the Seifert manifolds whose fibrations are not unique up to isomorphism.  With
boundary it is then the solid torus or the orientable interval bundle over the Klein bottle.
Without boundary it is the 3-sphere, `S¹ × S²` or a lens space, or it is fibred both over the
sphere, with three exceptional fibres of multiplicities `2`, `2`, `n`, and over the projective
plane, or it is the flat manifold fibred both over the sphere and over the Klein bottle.  A manifold
without Seifert fibrations is not exceptional.

A closed manifold with a fibration of one of the six kinds of `SeifertSymbol.IsExceptional` need not
be exceptional.  Of the last three kinds only the flat manifold is, and `RP³ # RP³`, which is of the
third kind, has one fibration only and is not.

See more: cfw-positivity-universal-pairing p.24 ; standard
Convention: membership is by the list, not by geometry (Poincaré sphere, T³ are not members; not Wilkes p.6's trivial geometries), and one fibration on the list suffices, whatever fibration is chosen on the manifold. `o` plays no part: with a manifold its mirror image is exceptional. -/
def IsExceptionalSeifert {H : Type v} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} {M : Type u} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] (_o : Manifold.Orientation I M) : Prop :=
  FurtherTheory.IsExceptionalManifold M

end Manifold3
