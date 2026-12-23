/-
Cyclotomic finite type invariants of oriented connected 3-manifolds, after Habiro.
-/
import Canon.DehnSurgery.Links
import Canon.Manifold3.FiniteType
import Canon.Manifold.OrientedManifold

/-!
# Cyclotomic finite type invariants of oriented connected 3-manifolds

Let `𝓜` be the set of oriented connected 3-manifolds, taken up to orientation-preserving
diffeomorphism, and `ℤ𝓜` the free abelian group on it.  A link `L = L₁ ∪ … ∪ L_k` in such a
manifold `M` whose components are null-homologous, with a rational framing `1 / m i` on each
component, gives the alternating sum

`[M; L₁, …, L_k] = ∑_{L' ⊆ L} (-1) ^ |L'| M_{L'}`

of the manifolds obtained from `M` by surgery along the sublinks of `L`.  For a function `d` with
finite support from the positive integers to the natural numbers, the alternating sums of the
algebraically split links with exactly `d n` components of framing `± 1 / n`, for every `n`,
generate a subgroup `F_d` of `ℤ𝓜`.  A homomorphism from `ℤ𝓜` to an abelian group is of cyclotomic
finite type when it vanishes on one of the subgroups `F_d`.  The construction parallels the
filtration of Ohtsuki on the integral homology spheres (`Manifold3.asFiltration`), where all the
framings are `±1`.

## Main definitions

* `Manifold3.IsCyclotomicFiniteType.ManifoldClass`: the set `𝓜` of classes of oriented connected
  3-manifolds.
* `Manifold3.IsCyclotomicFiniteType.IsBracket T m x`: the element `x` of `ℤ𝓜` is the alternating
  sum of the link framed by the tube `T` and the integers `m`.
* `Manifold3.IsCyclotomicFiniteType.IsAdmissible T m`: the link with the tube `T` and the
  integers `m` is admissible surgery data.
* `Manifold3.IsCyclotomicFiniteType.filtration d`: the subgroup `F_d`.
* `Manifold3.IsCyclotomicFiniteType f`: the homomorphism `f` is of cyclotomic finite type.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

namespace IsCyclotomicFiniteType

/-- The set `𝓜` of oriented connected 3-manifolds: the oriented 3-manifolds
(`Manifold.OrientedManifold`, compact or not) which are connected, two of them being identified
when some orientation-preserving diffeomorphism carries one to the other. -/
def ManifoldClass : Type 1 :=
  Quot fun M N : {M : Manifold.OrientedManifold.{0} (𝓡 3) // ConnectedSpace M.carrier} =>
    M.1.orientation.Diffeomorphic N.1.orientation

/-- The class in `𝓜` of the connected oriented 3-manifold `M`. -/
def ManifoldClass.mk (M : Manifold.OrientedManifold.{0} (𝓡 3)) (h : ConnectedSpace M.carrier) :
    ManifoldClass :=
  Quot.mk _ ⟨M, h⟩

/-- `IsBracket T m x` says that the element `x` of the free abelian group `ℤ𝓜` is the
alternating sum `[M; L₁, …, L_k]` of the link `L = L₁ ∪ … ∪ L_k` in the oriented 3-manifold
`M`, the component `L i` carrying the framing `1 / m i` with respect to the meridian and the
parallel of the tube `T`: the sum over all sublinks `L'` of `L`, the empty one included, of
`(-1) ^ |L'|` times the class of the manifold `M_{L'}` obtained from `M` by surgery along `L'`,
where `|L'|` is the number of components of `L'`.

In full: there are connected oriented 3-manifolds `W s`, one for each set `s` of components,
such that `W s` is obtained from `M` by the Dehn surgery along `T` with the coefficient
`1 / m i` on the components `i` in `s` and the coefficient `1 / 0`, which leaves a component
alone, on the others, and `x` is the sum over all `s` of `(-1) ^ |s|` times the basis element of
the class of `W s`.  The orientation of `W s` is the one that agrees with the orientation of `M`
away from the link.  There is such a sum only if `M` is connected and the tube `T` preserves the
orientation of `M`, as `Manifold3.IsOrientedDehnSurgery` requires. -/
def IsBracket {M : Manifold.OrientedManifold.{0} (𝓡 3)} {k : ℕ}
    {L : Knot.Link (𝓡 3) M.carrier k} (T : Knot.Tube L) (m : Fin k → ℤ)
    (x : ManifoldClass →₀ ℤ) : Prop :=
  ∃ (W : Finset (Fin k) → Manifold.OrientedManifold.{0} (𝓡 3))
    (hW : ∀ s, ConnectedSpace (W s).carrier),
    (∀ s : Finset (Fin k), IsOrientedDehnSurgery M.orientation T (fun _ => 1)
      (fun i => if i ∈ s then m i else 0) (W s).orientation) ∧
    x = ∑ s : Finset (Fin k),
      (-1 : ℤ) ^ s.card • Finsupp.single (ManifoldClass.mk (W s) (hW s)) 1

/-- `IsAdmissible T m` says that the link `L = L₁ ∪ … ∪ L_k` with the tube `T` and the integers
`m i` is admissible surgery data: the tube is zero-framed, the link is algebraically split, and
every `m i` is non-zero.

A zero-framed tube is the way a link with null-homologous components is given here: the parallel
of each component is null-homologous in the complement of that component, and the framing
`1 / m i` of the component `L i` is measured from this parallel. -/
def IsAdmissible {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {k : ℕ} {L : Knot.Link (𝓡 3) M k} (T : Knot.Tube L) (m : Fin k → ℤ) : Prop :=
  T.IsZeroFramed ∧ DehnSurgery.IsAlgebraicallySplitLink L ∧ ∀ i, m i ≠ 0

/-- The subgroup `F_d` of the free abelian group `ℤ𝓜` on the set of oriented connected
3-manifolds, for a function `d` with finite support from the positive integers to the natural
numbers: the subgroup generated by the alternating sums `[M; L₁, …, L_k]`
(`Manifold3.IsCyclotomicFiniteType.IsBracket`) of admissible surgery data
(`Manifold3.IsCyclotomicFiniteType.IsAdmissible`) on connected manifolds `M`, with exactly `d n`
components of framing `1 / n` or `-1 / n` for every positive integer `n`. -/
def filtration (d : ℕ+ →₀ ℕ) : AddSubgroup (ManifoldClass →₀ ℤ) :=
  AddSubgroup.closure {x | ∃ (M : Manifold.OrientedManifold.{0} (𝓡 3)) (k : ℕ)
    (L : Knot.Link (𝓡 3) M.carrier k) (T : Knot.Tube L) (m : Fin k → ℤ),
    ConnectedSpace M.carrier ∧ IsAdmissible T m ∧
      (∀ n : ℕ+, (Finset.univ.filter fun i => (m i).natAbs = n).card = d n) ∧
      IsBracket T m x}

end IsCyclotomicFiniteType

/-- The homomorphism `f` from the free abelian group `ℤ𝓜` on the set `𝓜` of oriented connected
3-manifolds to the abelian group `A` is of **cyclotomic finite type**: it vanishes on the
subgroup `F_d` of `ℤ𝓜` for some function `d` with finite support from the positive integers to
the natural numbers, that is, `f(F_d) = 0`.

Here `𝓜` is the set of connected oriented 3-manifolds, compact or not, up to
orientation-preserving diffeomorphism (`Manifold3.IsCyclotomicFiniteType.ManifoldClass`), and
`F_d` (`Manifold3.IsCyclotomicFiniteType.filtration`) is generated by the alternating sums
`[M; L₁, …, L_k] = ∑_{L' ⊆ L} (-1) ^ |L'| M_{L'}`, the sum over all sublinks `L'` of `L`, of the
manifolds `M_{L'}` obtained from `M` by surgery along `L'`, where `L` is a link in `M` with
null-homologous components, algebraically split, each component carrying a framing `1 / m` with
`m` a non-zero integer, and exactly `d n` components have the framing `1 / n` or `-1 / n`, for
every positive integer `n`.

See more: habiro-unified-wrt p.61
See more: habiro-unified-wrt p.60
Convention: 3-manifolds are smooth manifolds modelled on `ℝ³`, Hausdorff and second countable, compact or not; diffeomorphisms stand for homeomorphisms, with the same classes in dimension 3; a link with null-homologous components and framings `1 / m i` is a link with a zero-framed tube and integers `m i`. -/
def IsCyclotomicFiniteType {A : Type*} [AddCommGroup A]
    (f : (IsCyclotomicFiniteType.ManifoldClass →₀ ℤ) →+ A) : Prop :=
  ∃ d : ℕ+ →₀ ℕ, (IsCyclotomicFiniteType.filtration d).map f = ⊥

end Manifold3
