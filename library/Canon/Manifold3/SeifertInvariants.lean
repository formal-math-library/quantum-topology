/-
Seifert invariants of Seifert fibrations of closed oriented 3-manifolds.
-/
import Canon.Manifold3.FibredTube
import Canon.Surface.Basic
import Canon.Surface.Nonorientable
import Mathlib.Data.Multiset.MapFold

/-!
# Seifert invariants

The Seifert invariants `(b; ε, g; (α₁, β₁), …, (α_r, β_r))` of a Seifert fibration of a closed
oriented 3-manifold `M` are read off from fibred solid tori around the exceptional fibres
`h₁, …, h_r` and one regular fibre `h₀`, and a section of the circle bundle that remains.  On
the `i`-th torus the curve `q` cut out by the section and a fibre `h` are oriented so that
`q · h = 1` on the boundary of the tube, and then the meridian is homologous to `α q + β h`.
These are the conventions of Orlik's monograph.

Another section gives another tuple: a turn round `h_i` adds `α_i` to `β_i` and takes `1` from `b`.
So exactly one tuple of a fibration is normalised.

## Main definitions

* `Manifold3.SeifertSymbol`: a tuple `(b; ε, g; (α₁, β₁), …, (α_r, β_r))`, unordered in the pairs.
* `Manifold3.SeifertSymbol.IsNormalised`: `0 < β_i < α_i`, coprime.
* `Manifold3.SeifertFibration.HasInvariants o S I`: the symbol `I`, normalised or not, is a Seifert
  invariant of the fibration `S` of `M` oriented by `o`.
-/

open scoped Manifold

universe u

namespace Manifold3

/-- A tuple `(b; ε, g; (α₁, β₁), …, (α_r, β_r))` of Seifert invariants: the integer `b`, whether
the base surface is orientable (`ε = o`) or not (`ε = n`), its genus `g`, the number of
crosscaps in the second case, and the pairs `(α_i, β_i)`, whose order does not matter.

See more: wilkes-profinite-rigidity-seifert p.24
Convention: the base surface of the source is recorded by orientability and genus, and the pairs form a multiset, so that tuples differing by a permutation of the pairs are equal; wider: no condition is put on the data, the source's 0 < β_i < α_i, coprime, being `IsNormalised`. -/
@[ext]
structure SeifertSymbol where
  /-- The integer `b`. -/
  b : ℤ
  /-- `ε = o`: the base surface is orientable. -/
  orientableBase : Bool
  /-- The genus of the base surface, or its number of crosscaps. -/
  genus : ℕ
  /-- The pairs `(α_i, β_i)` of the exceptional fibres. -/
  pairs : Multiset (ℕ × ℤ)

/-- A tuple of Seifert invariants is **normalised** when every pair `(α, β)` of it satisfies
`0 < β < α` and is coprime; the integer `b` is unrestricted.

See more: wilkes-profinite-rigidity-seifert p.24 -/
def SeifertSymbol.IsNormalised (I : SeifertSymbol) : Prop :=
  ∀ x ∈ I.pairs, 0 < x.2 ∧ x.2 < (x.1 : ℤ) ∧ IsCoprime (x.1 : ℤ) x.2

namespace SeifertFibration

variable {M : Type u} [TopologicalSpace M]

/-- The tuple `I` is a **Seifert invariant** of the Seifert fibration `S` of the closed 3-manifold
`M` oriented by `o`.  The space of fibres is the closed surface of orientability `ε` and genus
`g` of `I`.  For some positively parametrised disjoint tubes around a regular fibre `h₀` and
around all the exceptional fibres `h₁, …, h_r`, and some section `σ` outside them, the meridian
of the `i`-th tube is homologous on its boundary to `α_i Q_i + β_i H_i`; here `Q_i` is the curve
in which `σ` meets the torus, `H_i` a fibre, with `Q_i · H_i = 1` on the boundary of the tube;
and `b = β₀`, the pairs of `I` being the `(α_i, β_i)` with `i ≥ 1`.

As `σ` is arbitrary, `I` may be normalised or not.  The normalised invariants of `S` are the one
`I` which satisfies `I.IsNormalised` too; the others have the same `b + ∑ β_i / α_i` and the same
`β_i` modulo `α_i`.

Taking the boundary of the remainder instead of that of the tubes amounts to reversing `o`.

See more: standard textbooks
Convention: wider: 0 < β_i < α_i is dropped; Orlik's orientations: each torus is oriented as boundary of its tube, outward vector first, Q·H = 1 there, meridian = αQ + βH, b = β₀, so π₁ has a_i^α h^β; homology classes on a torus are read as homotopy classes; M is topologically fibred and oriented through a C¹ atlas. -/
def HasInvariants [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
    (o : Manifold.Orientation (𝓡 3) M) (S : SeifertFibration M) (I : SeifertSymbol) : Prop :=
  (if I.orientableBase then Surface.IsOfType (Quotient S.fibres) I.genus 0 0
    else Surface.IsNonorientableOfGenus (Quotient S.fibres) I.genus) ∧
  ∃ (r : ℕ) (V : Fin (r + 1) → S.FibredTube) (σ : Set M) (β : Fin (r + 1) → ℤ),
    S.IsTubeSystem V ∧ (∀ i, (V i).IsPositive o) ∧ S.IsSectionOff V σ ∧
      (∀ i, (V i).HasBoundaryPair σ (β i)) ∧ I.b = β 0 ∧
      I.pairs = Finset.univ.val.map fun i : Fin r => ((V i.succ).α, β i.succ)

end SeifertFibration

end Manifold3
