/-
Collar-gluings as data: a map to the interval `[-1, 1]` and the open cover that it records.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.FiberBundle.Trivialization

/-!
# Collar-gluings and the open covers they record

A collar-gluing of a manifold `M` is a continuous map `f` from `M` to the closed interval
`[-1, 1]` which, over the open interval `(-1, 1)`, is a bundle of manifolds. Ayala and Francis
record such a map as an open cover of `M` by two pieces: the part `M′` of `M` below the level
`1` and the part `M″` above the level `-1`. The two pieces overlap in the collar, the part of
`M` strictly between the two levels, which is a product of the level set `M₀` over `0` with a
line.

## Main definitions

* `Manifold.CollarGluing n M`: the collar-gluings of the `n`-manifold `M`.
* `Manifold.CollarGluing.left`, `Manifold.CollarGluing.right`: the
  two pieces `M′` and `M″` of the cover.
* `Manifold.CollarGluing.core`: the level set `M₀` over `0`.

The property of a real function to be a collar-gluing is
`FactorizationHomology.IsCollarGluing`; the tests prove that a collar-gluing in the present
sense is a function with that property.
-/

namespace Manifold

/-- A *collar-gluing* of the manifold `M` of dimension `n`. It consists of a continuous real
function `f` on `M` such that

* `M` is a topological manifold of dimension `n`: a Hausdorff space with a countable basis of
  its topology and an atlas of charts with values in `ℝ^n`;
* `f` takes its values in the closed interval `[-1, 1]`;
* over the open interval, `f` is a bundle of manifolds of dimension `n - 1`: the level set
  `f ⁻¹' {0}` has an atlas of charts with values in `ℝ^(n - 1)`, and every point of `(-1, 1)`
  lies in the base set of a local trivialisation of the restriction `f ⁻¹' (-1, 1) → (-1, 1)`
  of `f` whose fibre is this level set.

The function decomposes `M` into the two open pieces `CollarGluing.left` and
`CollarGluing.right`, which overlap in a product of `CollarGluing.core` with a line.

See more: ayala-francis-factorization-homology p.18
Convention: stated for every topological n-manifold M: the B-framing of M does not enter the definition, and a collar-gluing of a B-framed manifold is one of its underlying manifold; the fibre of the bundle is taken to be the level set over 0, of dimension n - 1 (0 when n = 0). -/
structure CollarGluing (n : ℕ) (M : Type*) [TopologicalSpace M] where
  /-- The map `f` to the interval, as a continuous real function. -/
  toContinuousMap : C(M, ℝ)
  /-- The values of `f` lie in the closed interval `[-1, 1]`. -/
  mem_Icc (x : M) : toContinuousMap x ∈ Set.Icc (-1 : ℝ) 1
  /-- `M` is a Hausdorff space. -/
  t2Space : T2Space M
  /-- The topology of `M` has a countable basis. -/
  secondCountableTopology : SecondCountableTopology M
  /-- `M` has an atlas of charts with values in `ℝ^n`. -/
  nonempty_chartedSpace : Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin n)) M)
  /-- The level set of `f` over `0` has an atlas of charts with values in `ℝ^(n - 1)`. -/
  nonempty_chartedSpace_zero :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin (n - 1))) (toContinuousMap ⁻¹' {(0 : ℝ)}))
  /-- Over the open interval `(-1, 1)` the map `f` is locally trivial, with fibre its level set
  over `0`. -/
  exists_trivialization (t : Set.Ioo (-1 : ℝ) 1) :
    ∃ e : Bundle.Trivialization (toContinuousMap ⁻¹' {(0 : ℝ)})
      ((Set.Ioo (-1 : ℝ) 1).restrictPreimage toContinuousMap), t ∈ e.baseSet

namespace CollarGluing

variable {n : ℕ} {M : Type*} [TopologicalSpace M]

/-- The first piece `M′ = f ⁻¹' [-1, 1)` of the open cover of `M` recorded by a collar-gluing
with map `f`: the points of `M` at which `f` does not take the value `1`. -/
def left (c : CollarGluing n M) : Set M :=
  c.toContinuousMap ⁻¹' Set.Ico (-1 : ℝ) 1

/-- The second piece `M″ = f ⁻¹' (-1, 1]` of the open cover of `M` recorded by a collar-gluing
with map `f`: the points of `M` at which `f` does not take the value `-1`. -/
def right (c : CollarGluing n M) : Set M :=
  c.toContinuousMap ⁻¹' Set.Ioc (-1 : ℝ) 1

/-- The level set `M₀ = f ⁻¹' {0}` of a collar-gluing with map `f`, a submanifold of `M` of
dimension one less; the overlap of the two pieces of the cover is a product of `M₀` with a
line. -/
def core (c : CollarGluing n M) : Set M :=
  c.toContinuousMap ⁻¹' {(0 : ℝ)}

end CollarGluing

end Manifold
