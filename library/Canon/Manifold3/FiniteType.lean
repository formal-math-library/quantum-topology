/-
Finite type invariants of integral homology 3-spheres: alternating sums over the sublinks of a
framed link and over the subfamilies of a family of Y-graphs, and the three filtrations of the
free module on the set of homology spheres which they span.
-/
import Canon.Clasper.YSurgery
import Canon.Manifold3.HomologySphere
import Canon.Knot.UnitFramed
import Canon.Knot.Seifert
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Algebra.Module.Submodule.Ker

/-!
# Finite type invariants of integral homology 3-spheres

Let `ℳ` be the set of oriented integral homology 3-spheres, taken up to orientation-preserving
diffeomorphism, and let `R` be a commutative ring.  A framed link `L` in a homology sphere `M`
gives an element of the free module `Rℳ`: the alternating sum `[M, L]` of the manifolds obtained
from `M` by surgery along the sublinks of `L`.  A family of disjoint Y-graphs, with solid tori
around the framed links of its members, gives an element in the same way.  The alternating sums
of the algebraically split links with `d` components and framings `±1`, those of the boundary
links with `d` components and framings `±1`, and those of the families of `d` Y-graphs span
three families of submodules of `Rℳ`, indexed by `d`.  A linear form on `Rℳ` is a finite type
invariant of degree `d`, with respect to one of them, when it vanishes on the submodule of index
`d + 1`.

## Main definitions

* `Manifold3.HomologySphereClass`: the set `ℳ`; `Manifold3.HomologySphereClass.mk M h` is the
  class of `M`.  The free module `Rℳ` is `Manifold3.HomologySphereClass →₀ R`.
* `Manifold3.IsAlgebraicallySplit L`: the link `L` lies in an integral homology sphere and each
  of its components is null-homologous in the complement of each other component.
* `Knot.Link.IsBoundaryLink L`: the components of `L` bound disjoint Seifert surfaces.
* `Manifold3.IsLinkBracket R T x`: `x` is the alternating sum `[M, L]` of the link `L` framed
  by the tube `T`.
* `Clasper.GraphClasper.IsYGraph G`: the graph clasper `G` is a Y-graph.
* `Manifold3.IsYBracket R S κ x`: `x` is the alternating sum of the family `S` of disjoint
  Y-graphs, whose framed links are given by the solid tori `κ`.
* `Manifold3.asFiltration R d`, `Manifold3.boundaryFiltration R d`, `Manifold3.yFiltration R d`:
  the three submodules of index `d`.
* `Manifold3.IsFiniteTypeOfDegree F d v`: `F` is one of the three filtrations and the linear
  form `v` vanishes on its submodule of index `d + 1`; these are the finite type invariants of
  `F^as`-degree `d`, of `F^b`-degree `d` and of `F^Y`-degree `d`.

A framed link is a link with a tube around it, and it is unit-framed when the framing of each
component is `1` or `-1` (`Knot.Tube.HasUnitFraming`, in `Canon.Knot.UnitFramed`).  Surgery is a
relation between oriented manifolds and not a construction, so the alternating sums are
described by relations as well.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

/-- The set `ℳ` of oriented integral homology 3-spheres: the closed oriented 3-manifolds which
are integral homology spheres (`Manifold3.IsIntegralHomologySphere`), two of them being
identified when some orientation-preserving diffeomorphism carries one to the other.

See more: ohtsuki-problems-invariants p.145
Convention: manifolds are smooth and are identified by orientation-preserving diffeomorphisms; in dimension three this gives the same classes as orientation-preserving homeomorphisms. -/
def HomologySphereClass : Type 1 :=
  Quot fun M N : {M : BordismB.ClosedOrientedManifold 3 //
      IsIntegralHomologySphere (𝓡 3) M.carrier} =>
    M.1.orientation.Diffeomorphic N.1.orientation

/-- The class in `ℳ` of the oriented integral homology 3-sphere `M`. -/
def HomologySphereClass.mk (M : BordismB.ClosedOrientedManifold 3)
    (h : IsIntegralHomologySphere (𝓡 3) M.carrier) : HomologySphereClass :=
  Quot.mk _ ⟨M, h⟩

section Links

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}

/-- A point of a component of a link does not lie on another component. -/
theorem apply_notMem_range_of_ne (L : Knot.Link (𝓡 3) M n) {i j : Fin n} (h : i ≠ j) (t : ℝ) :
    L j t ∉ Set.range (L i) := by
  rintro ⟨s, hs⟩
  exact h (L.injective hs).1

/-- The point `L j 0` of the component `j` of a link, as a point of the complement of another
component `i`: the base point of the loop `Manifold3.componentLoop`. -/
def linkingBase (L : Knot.Link (𝓡 3) M n) {i j : Fin n} (h : i ≠ j) : ↥(Set.range (L i))ᶜ :=
  ⟨L j 0, apply_notMem_range_of_ne L h 0⟩

/-- The component `j` of a link, as a loop in the complement of another component `i`:
`s ↦ L j (2πs)` for `s` in the unit interval. -/
def componentLoop (L : Knot.Link (𝓡 3) M n) {i j : Fin n} (h : i ≠ j) :
    Path (linkingBase L h) (linkingBase L h) where
  toFun s := ⟨L j (2 * Real.pi * s), apply_notMem_range_of_ne L h _⟩
  continuous_toFun :=
    Continuous.subtype_mk ((L.contMDiff j).continuous.comp (by fun_prop)) _
  source' := by
    apply Subtype.ext
    simp [linkingBase]
  target' := by
    apply Subtype.ext
    have h0 := L.periodic j 0
    simpa [linkingBase] using h0

/-- The class of the component `j` of a link in the first homology of the complement of another
component `i`, the abelianisation of the fundamental group of that complement at the point
`L j 0`.  When the ambient manifold is an integral homology sphere, this group is infinite
cyclic, generated by the class of a meridian of the component `i`, and the class of the
component `j` is its linking number with the component `i` times the generator. -/
def linkingHomology (L : Knot.Link (𝓡 3) M n) {i j : Fin n} (h : i ≠ j) :
    Abelianization (FundamentalGroup ↥(Set.range (L i))ᶜ (linkingBase L h)) :=
  Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (componentLoop L h)))

/-- The link `L` is **algebraically split**: it lies in an integral homology 3-sphere, and
any two distinct components have linking number zero.  In full: the ambient manifold `M` is an
integral homology sphere and, for any two distinct components, the second one is null-homologous
in the complement of the first one, that is, its class in the abelianised fundamental group of
that complement is trivial.

See more: ohtsuki-problems-invariants p.145
Convention: linking number zero is read as each component being null-homologous (abelianised fundamental group) in the complement of each other one, in an integral homology sphere the vanishing of linking numbers; outside integral homology spheres, where the source does not define it, it is false by default. -/
def IsAlgebraicallySplit (L : Knot.Link (𝓡 3) M n) : Prop :=
  IsIntegralHomologySphere (𝓡 3) M ∧ ∀ (i j : Fin n) (h : i ≠ j), linkingHomology L h = 1

end Links

end Manifold3

namespace Knot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}

/-- The link `L` in the 3-manifold `M` is a **boundary link**: its components bound pairwise
disjoint surfaces.  In full: there are subsets `F i` of `M`, one for each component, such that
`F i` is a Seifert surface of the `i`-th component (a compact connected orientable surface
smoothly embedded in `M` whose boundary is that component) and the surfaces of distinct
components do not meet.

See more: ohtsuki-problems-invariants p.145
Convention: the surfaces are Seifert surfaces, so each is connected and orientable and bounds exactly one component; the ambient space is any 3-manifold, the source's case being an integral homology sphere. -/
def Link.IsBoundaryLink (L : Link (𝓡 3) M n) : Prop :=
  ∃ F : Fin n → Set M, (∀ i, IsSeifertSurface (L.component i) (F i)) ∧
    Pairwise fun i j => Disjoint (F i) (F j)

end Knot

namespace Clasper

/-- The graph clasper `G` is a **Y-graph**: it has one node and three leaves, no disk-leaf, and
its underlying surface is connected.  So it consists of three annuli joined by three bands to a
central disc.  Its associated framed link has six components: three forming Borromean rings
around the node, each clasped with a knot running around one of the leaves; surgery on the
Y-graph is surgery along this link.

See more: ohtsuki-problems-invariants p.43 ; ohtsuki-problems-invariants p.145
Convention: a Y-graph is given as a graph clasper for the empty link in the sense of Habiro, an embedded surface made of three leaves, one node and three edges; the six-component framed link of the source's figure is the framed link associated with this clasper. -/
def GraphClasper.IsYGraph {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}
    (G : GraphClasper o γ) : Prop :=
  G.numNodes = 1 ∧ G.numLeaves = 3 ∧ G.numDiskLeaves = 0 ∧ IsConnected G.carrier

end Clasper

namespace Manifold3

/-- `IsLinkBracket R T x` says that the element `x` of the free `R`-module on the set of
integral homology spheres is the **alternating sum** `[M, L]` of the link `L` in the closed
oriented 3-manifold `M`, framed by the tube `T`: the sum over all sublinks `L'` of `L` of
`(-1) ^ #L'` times the class of the manifold obtained from `M` by surgery along `L'`, where
`#L'` is the number of components of `L'`.

In full: there are integral homology spheres `W s`, one for each set `s` of components, such
that `W s` is obtained from `M` by surgery along the solid tori `T i` with `i` in `s`, each
framed by its parallel, and `x` is the sum over all `s` of `(-1) ^ |s|` times the basis element
of the class of `W s`.  For the empty set the manifold `W ∅` is `M` up to orientation-preserving
diffeomorphism.  Surgery asks that the solid tori be positively oriented in `M`, so only tubes of
this kind have an alternating sum; every framing of `L` is given by one of them.

See more: ohtsuki-problems-invariants p.145
Convention: surgery is a relation, so the alternating sum is described as a relation too; it holds only if the results of all the surgeries are integral homology spheres, which is the case when `M` is one and the link is algebraically split with framings `±1`. -/
def IsLinkBracket (R : Type*) [CommRing R] {M : BordismB.ClosedOrientedManifold 3} {d : ℕ}
    {L : Knot.Link (𝓡 3) M.carrier d} (T : Knot.Tube L) (x : HomologySphereClass →₀ R) : Prop :=
  ∃ (W : Finset (Fin d) → BordismB.ClosedOrientedManifold 3)
    (hW : ∀ s, IsIntegralHomologySphere (𝓡 3) (W s).carrier),
    (∀ s : Finset (Fin d),
      Clasper.IsTubeSurgery M.orientation (fun i : s => T i) (W s).orientation) ∧
    x = ∑ s : Finset (Fin d),
      (-1 : R) ^ s.card • Finsupp.single (HomologySphereClass.mk (W s) (hW s)) 1

/-- `IsYBracket R S κ x` says that the element `x` of the free `R`-module on the set of integral
homology spheres is the **alternating sum** `[M, G]` of the family `G = (S 0, …, S (d - 1))` of
disjoint Y-graphs in the closed oriented 3-manifold `M`, the framed link of each member `S i`
being given by the solid tori `κ i`: the sum over all subfamilies `G'` of `G` of `(-1) ^ #G'`
times the class of the manifold obtained from `M` by surgery along the solid tori of the members
of `G'`.

In full: each `S i` is a Y-graph and `κ i` is a system of solid tori around its associated
framed link inside a regular neighbourhood `U i`, the neighbourhoods of distinct members being
disjoint, and there are integral homology spheres `W s`, one for each set `s` of indices, such
that `W s` is obtained from `M` by surgery along the solid tori of the members `S i` with `i`
in `s`, and `x` is the sum over all `s` of `(-1) ^ |s|` times the basis element of the class of
`W s`.

See more: ohtsuki-problems-invariants p.145
Convention: a Y-graph is given with solid tori around its associated framed link, as a framed link is given with its tube (`Manifold3.IsLinkBracket`); the neighbourhoods carrying them are disjoint for distinct members; surgery is a relation, so the alternating sum is a relation too. -/
def IsYBracket (R : Type*) [CommRing R] {M : BordismB.ClosedOrientedManifold 3} {d : ℕ}
    (S : Fin d → Clasper.GraphClasper M.orientation (∅ : Set M.carrier))
    (κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → M.carrier)
    (x : HomologySphereClass →₀ R) : Prop :=
  ∃ (U : Fin d → Set M.carrier)
    (W : Finset (Fin d) → BordismB.ClosedOrientedManifold 3)
    (hW : ∀ s, IsIntegralHomologySphere (𝓡 3) (W s).carrier),
    (∀ i, (S i).IsYGraph ∧ (S i).IsSurgeryTube (U i) (κ i)) ∧
    Pairwise (fun i j => Disjoint (U i) (U j)) ∧
    (∀ s : Finset (Fin d), Clasper.IsTubeSurgery M.orientation
      (fun p : (Σ i : s, Fin (S i).numEdges × Bool) => κ p.1 p.2) (W s).orientation) ∧
    x = ∑ s : Finset (Fin d),
      (-1 : R) ^ s.card • Finsupp.single (HomologySphereClass.mk (W s) (hW s)) 1

/-- The submodule `F_d^as(Rℳ)` of the free `R`-module on the set of integral homology spheres:
the span of the alternating sums `[M, L]`, where `M` is an integral homology sphere and `L` is
an algebraically split link with `d` components in `M`, framed with framings `±1`.

See more: ohtsuki-problems-invariants p.145 -/
def asFiltration (R : Type*) [CommRing R] (d : ℕ) : Submodule R (HomologySphereClass →₀ R) :=
  Submodule.span R {x | ∃ (M : BordismB.ClosedOrientedManifold 3)
    (L : Knot.Link (𝓡 3) M.carrier d) (T : Knot.Tube L),
    IsIntegralHomologySphere (𝓡 3) M.carrier ∧ IsAlgebraicallySplit L ∧
      T.HasUnitFraming ∧ IsLinkBracket R T x}

/-- The submodule `F_d^b(Rℳ)` of the free `R`-module on the set of integral homology spheres:
the span of the alternating sums `[M, L]`, where `M` is an integral homology sphere and `L` is
a boundary link with `d` components in `M`, framed with framings `±1`.

See more: ohtsuki-problems-invariants p.145 -/
def boundaryFiltration (R : Type*) [CommRing R] (d : ℕ) :
    Submodule R (HomologySphereClass →₀ R) :=
  Submodule.span R {x | ∃ (M : BordismB.ClosedOrientedManifold 3)
    (L : Knot.Link (𝓡 3) M.carrier d) (T : Knot.Tube L),
    IsIntegralHomologySphere (𝓡 3) M.carrier ∧ L.IsBoundaryLink ∧
      T.HasUnitFraming ∧ IsLinkBracket R T x}

/-- The submodule `F_d^Y(Rℳ)` of the free `R`-module on the set of integral homology spheres:
the span of the alternating sums `[M, G]`, where `M` is an integral homology sphere and `G` is a
family of `d` disjoint Y-graphs in `M`, with any solid tori around their framed links.

See more: ohtsuki-problems-invariants p.145 -/
def yFiltration (R : Type*) [CommRing R] (d : ℕ) : Submodule R (HomologySphereClass →₀ R) :=
  Submodule.span R {x | ∃ (M : BordismB.ClosedOrientedManifold 3)
    (S : Fin d → Clasper.GraphClasper M.orientation (∅ : Set M.carrier))
    (κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → M.carrier),
    IsIntegralHomologySphere (𝓡 3) M.carrier ∧ IsYBracket R S κ x}

/-- The linear form `v` on the free `R`-module on the set of integral homology spheres is a
**finite type invariant of `F`-degree `d`**, where `F` is one of the three filtrations of that
module, the filtration `F^as` by algebraically split links, the filtration `F^b` by boundary
links or the filtration `F^Y` by Y-graphs: it vanishes on the submodule `F (d + 1)`.  These are
the finite type invariants of `F^as`-degree `d`, of `F^b`-degree `d` and of `F^Y`-degree `d`.

See more: ohtsuki-problems-invariants p.146
Convention: the filtration is an argument `F`, a family of submodules which must be `Manifold3.asFiltration R`, `Manifold3.boundaryFiltration R` or `Manifold3.yFiltration R`; for any other family the notion does not hold. -/
def IsFiniteTypeOfDegree {R : Type*} [CommRing R]
    (F : ℕ → Submodule R (HomologySphereClass →₀ R)) (d : ℕ)
    (v : (HomologySphereClass →₀ R) →ₗ[R] R) : Prop :=
  (F = asFiltration R ∨ F = boundaryFiltration R ∨ F = yFiltration R) ∧
    F (d + 1) ≤ LinearMap.ker v

end Manifold3
