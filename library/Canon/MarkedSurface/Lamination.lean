/-
Marked surfaces, their integer laminations, and the bangles, bands and bracelets that the
laminations label in the skein algebra at `q = 1`.
-/
import Canon.MarkedSurface.Skein
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Marked surfaces, integer laminations, bangles, bands and bracelets

A marked surface `(S, M)` is a surface `S`, possibly with boundary, together with a finite set
`M` of marked points of `S`.

An integer lamination of a marked surface `(S, M)` is a finite collection of simple loops and
simple arcs, none of them removable by the reductions of the skein algebra, no two of them
meeting or isotopic, each with a positive integer multiplicity.  It labels three elements of the
skein algebra `Sk(Σ)`: the product of the powers of its curves (the bangle), and the products in
which the `a`-th power of a loop is replaced by the Chebyshev polynomial `U_a` (the band) or
`T_a` (the bracelet) of the loop.

A lamination is recorded as a finitely supported function `μ` from subsets of `S` to `ℕ`: its
support is the set of curves and its values are the multiplicities.

## Main definitions

* `MarkedSurface.IsMarkedSurface I S M`: the surface `S`, modelled on `I`, with the set `M` of
  marked points is a marked surface.
* `MarkedSurface.IsIntegerLamination M μ`: the weighted collection `μ` is an integer lamination.
* `MarkedSurface.bangle M μ`, `MarkedSurface.band M μ`, `MarkedSurface.bracelet M μ`: the three
  elements of the skein algebra labelled by `μ`.
-/

open scoped Manifold ContDiff

namespace MarkedSurface

/-- The pair `(S, M)` is a *marked surface*: `S` is a surface, possibly with boundary, and `M`
is a finite set of points of `S`, the *marked points*.  A marked point may lie on the boundary
of `S` or in its interior; the marked points in the interior are the *punctures*.  There may be
no marked point at all.

A surface is here a Hausdorff, second countable smooth manifold modelled on `I`, where `I` is a
model with corners on a real vector space of dimension two.

See more: thurston-positive-basis-skein p.2
Convention: the surface is not asked to be connected, which the source assumes for convenience, nor to be compact or oriented: these are separate hypotheses where they are needed. -/
structure IsMarkedSurface {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (S : Type*) [TopologicalSpace S]
    [T2Space S] [SecondCountableTopology S] [ChartedSpace H S] [IsManifold I ∞ S] (M : Set S) :
    Prop where
  /-- The surface has dimension two. -/
  finrank_eq_two : Module.finrank ℝ E = 2
  /-- There are finitely many marked points. -/
  finite : M.Finite

variable {S : Type*} [TopologicalSpace S]

/-- The finitely supported function `μ` from subsets of `S` to `ℕ` is an *integer lamination*
of the marked surface `(S, M)`: an unordered finite collection of pairs `(a, C)`, where `C` runs
over the support of `μ` and `a = μ C` is a positive integer, such that

* each `C` is a connected irreducible diagram: `C` is irreducible, and `C` without the marked
  points is connected (so `C` is a single simple loop, or a single simple arc between marked
  points);
* two different `C`, `C'` of the collection meet at most in marked points;
* two different `C`, `C'` of the collection are not ambient isotopic.

The zero function is the empty lamination.

See more: thurston-positive-basis-skein p.5
Convention: two arcs of a lamination may share marked end points; elsewhere the curves of a lamination are disjoint. -/
def IsIntegerLamination (M : Set S) (μ : Set S →₀ ℕ) : Prop :=
  (∀ C ∈ μ.support, IsIrreducible M C ∧ IsConnected (C \ M)) ∧
    ∀ C ∈ μ.support, ∀ C' ∈ μ.support, C ≠ C' → C ∩ C' ⊆ M ∧ ¬ AmbientIsotopic M C C'

/-- The *bangle* `Bang(μ)` of a weighted collection `μ` of curves: the product over the curves
`C` of `μ` of the powers `⟨C⟩ ^ μ C` of their classes in the skein algebra.  For the empty
collection it is `1`.

See more: thurston-positive-basis-skein p.5
Convention: the product is taken for every finitely supported `μ`, an integer lamination or not: outside the source's laminations it is this same product, and a set that is no curve diagram enters with the class `0` of `SkeinAlgebra.mk`. -/
noncomputable def bangle (M : Set S) (μ : Set S →₀ ℕ) : SkeinAlgebra M :=
  μ.prod fun C a => SkeinAlgebra.mk M C ^ a

open Classical in
/-- The *band* `Band(μ)` of a weighted collection `μ` of curves: the product over the curves `C`
of `μ`, with `a = μ C`, of `U_a(⟨C⟩)` if `C` contains no marked point (a loop), and of `⟨C⟩ ^ a`
if `C` contains a marked point (an arc).  Here `U_a` is the Chebyshev polynomial with `U_0 = 1`,
`U_1 = z`, `U_(n+1) = z U_n - U_(n-1)`, which is `Polynomial.Chebyshev.S ℤ a`.  For the empty
collection the band is `1`.

For a loop `C` the element `U_a(⟨C⟩)` is the average of the classes of the `a!` diagrams that are
made of `a` parallel copies of `C`, cut at a gap, by joining their ends with the permutations of `a`
letters (`LaminationSanity.eq_band_of_isBand`).

See more: thurston-positive-basis-skein p.5
Convention: a loop contributes the Chebyshev polynomial of the second kind in its class (Proposition 4.8 of the source), not an average of diagrams; if `μ` is no integer lamination the same product is taken, a set that is no curve diagram having class `0`. -/
noncomputable def band (M : Set S) (μ : Set S →₀ ℕ) : SkeinAlgebra M :=
  μ.prod fun C a =>
    if C ∩ M = ∅ then Polynomial.aeval (SkeinAlgebra.mk M C) (Polynomial.Chebyshev.S ℤ a)
    else SkeinAlgebra.mk M C ^ a

open Classical in
/-- The *bracelet* `Brac(μ)` of a weighted collection `μ` of curves: the product over the curves
`C` of `μ`, with `a = μ C`, of `T_a(⟨C⟩)` if `C` contains no marked point (a loop), and of
`⟨C⟩ ^ a` if `C` contains a marked point (an arc).  Here `T_a` is the Chebyshev polynomial with
`T_0 = 2`, `T_1 = z`, `T_(n+1) = z T_n - T_(n-1)`, which is `Polynomial.Chebyshev.C ℤ a`.  For
the empty collection the bracelet is `1`.

For a loop `C` the element `T_a(⟨C⟩)` is the class of a diagram, the closed curve that goes `a`
times around `C` and crosses itself `a - 1` times (`LaminationSanity.mk_eq_bracelet_of_isBracelet`).
On a compact oriented surface it is the class of any taut loop that is freely homotopic to `C` run
through `a` times (`FurtherNotions.Bracelet.mk_eq_bracelet_of_isTaut`).

See more: thurston-positive-basis-skein p.5
Convention: a loop contributes the Chebyshev polynomial of the first kind in its class (Proposition 4.4), not a diagram wound around it; weight `0` means absent, so `Brac_0(L) = 2` is no value here; if `μ` is no integer lamination the same product is taken, a set that is no curve diagram having class `0`. -/
noncomputable def bracelet (M : Set S) (μ : Set S →₀ ℕ) : SkeinAlgebra M :=
  μ.prod fun C a =>
    if C ∩ M = ∅ then Polynomial.aeval (SkeinAlgebra.mk M C) (Polynomial.Chebyshev.C ℤ a)
    else SkeinAlgebra.mk M C ^ a

end MarkedSurface
