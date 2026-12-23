import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Normal
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Patterns of spanning discs and vertex coordinates

With respect to some meridians, given as sets of edges, the pattern of a spanning disc is acyclic
and has one point on each meridian. Where the edges are too coarse for that, as in an arbitrary
triangulation, one asks for an odd number of points instead, and possibly for one point on some of
the meridians. Among these patterns one prefers the least weight and then the most uneven
distribution over the edges. Coordinates are a vertex when every integer solution of the matching
equations with the same support is proportional to them, and primitive when they have no common
divisor but one.

## Main definitions

* `Canon.TetraComplex.HasEqualParity`: the hypothesis on the meridians.
* `Canon.TetraComplex.Pattern.IsSpanning`, `Canon.TetraComplex.Pattern.IsEssential`,
  `Canon.TetraComplex.Pattern.IsOddSpanning`, `Canon.TetraComplex.Pattern.IsLeast`.
* `Canon.TetraComplex.IsVertexVector`: coordinates on an extremal ray.
* `Canon.TetraComplex.IsPrimitive`: coordinates without a common divisor.
-/

namespace Canon.TetraComplex

variable {V : Type*} [LinearOrder V] (K : TetraComplex V)

/-- The meridians consist of edges on the boundary, and every edge function mod 2 which is even on
each rim has the same total on all of them. -/
structure HasEqualParity (M : Finset (Finset (Finset V))) : Prop where
  mem_edges : ∀ μ ∈ M, ∀ e ∈ μ, e ∈ K.edges
  isBoundaryEdge : ∀ μ ∈ M, ∀ e ∈ μ, ∃ F ∈ K.trianglesAt e, (K.tetsAt F).card = 1
  sum_eq : ∀ n : Finset V → ZMod 2, (∀ F ∈ K.triangles, ∑ e ∈ F.powersetCard 2, n e = 0) →
    ∀ μ ∈ M, ∀ μ' ∈ M, ∑ e ∈ μ, n e = ∑ e ∈ μ', n e

/-- The arcs round the corner `a` of the face `F` of `s` left by signed coordinates. -/
def arcTotal (x : Finset V → Finset V → ℤ) (s F : Finset V) (a : V) : ℤ :=
  ∑ U ∈ discParts s with (U ∩ F = {a} ∨ U ∩ F = F.erase a), x s U

/-- Coordinates on an extremal ray: each integer solution of the matching equations that vanishes
where they do is proportional to them. -/
def IsVertexVector (v : Finset V → Finset V → ℕ) : Prop :=
  ∀ x : Finset V → Finset V → ℤ,
    (∀ s ∈ K.tets, ∀ U ∈ discParts s, v s U = 0 → x s U = 0) →
    (∀ s ∈ K.tets, ∀ t ∈ K.tets, ∀ F : Finset V, F.card = 3 → F ⊆ s → F ⊆ t → ∀ a ∈ F,
      arcTotal x s F a = arcTotal x t F a) →
    ∀ s ∈ K.tets, ∀ U ∈ discParts s, ∀ t ∈ K.tets, ∀ W ∈ discParts t,
      x s U * v t W = x t W * v s U

/-- Coordinates with no common divisor but one, as at the first integral point of a ray. -/
def IsPrimitive (v : Finset V → Finset V → ℕ) : Prop :=
  ∀ d : ℕ, (∀ s ∈ K.tets, ∀ U ∈ discParts s, d ∣ v s U) → d = 1

variable {K}

namespace Pattern

/-- The pattern of a spanning disc: acyclic, with one point on each meridian. -/
def IsSpanning (P : K.Pattern) (M : Finset (Finset (Finset V))) : Prop :=
  P.IsAcyclic ∧ ∀ μ ∈ M, P.countOn μ = 1

/-- The pattern of an essential disc: acyclic, with an odd number of points on each meridian in `M`
and a single one on those that are in `U` as well. -/
structure IsEssential (P : K.Pattern) (M U : Finset (Finset (Finset V))) : Prop where
  isAcyclic : P.IsAcyclic
  odd : ∀ μ ∈ M, (P.countOn μ : ZMod 2) = 1
  single : ∀ μ ∈ M, μ ∈ U → P.countOn μ = 1

/-- Spanning patterns are the essential ones with a single point on every meridian. -/
theorem isEssential_self_iff {P : K.Pattern} {M : Finset (Finset (Finset V))} :
    P.IsEssential M M ↔ P.IsSpanning M :=
  ⟨fun h => ⟨h.isAcyclic, fun μ hμ => h.single μ hμ hμ⟩,
    fun h => ⟨h.1, fun μ hμ => by rw [h.2 μ hμ, Nat.cast_one], fun μ hμ _ => h.2 μ hμ⟩⟩

/-- The pattern of an essential disc seen by one set of edges: acyclic, with an odd number of
points on it. -/
def IsOddSpanning (P : K.Pattern) (μ : Finset (Finset V)) : Prop :=
  P.IsAcyclic ∧ (P.countOn μ : ZMod 2) = 1

/-- Odd spanning patterns are the essential ones for a single set of edges. -/
theorem isEssential_singleton_iff {P : K.Pattern} {μ : Finset (Finset V)} :
    P.IsEssential {μ} ∅ ↔ P.IsOddSpanning μ :=
  ⟨fun h => ⟨h.isAcyclic, h.odd μ (Finset.mem_singleton_self μ)⟩,
    fun h => ⟨h.1, fun ν hν => (Finset.mem_singleton.1 hν).symm ▸ h.2,
      fun _ _ hU => absurd hU (Finset.notMem_empty _)⟩⟩

/-- Among the essential patterns one of least weight, and among those one with the greatest sum of
squares of the numbers of points on the edges. -/
def IsLeast (P : K.Pattern) (M U : Finset (Finset (Finset V))) : Prop :=
  P.IsEssential M U ∧ ∀ Q : K.Pattern, Q.IsEssential M U → P.weight ≤ Q.weight ∧
    (Q.weight = P.weight → ∑ e ∈ K.edges, Q.count e ^ 2 ≤ ∑ e ∈ K.edges, P.count e ^ 2)

end Pattern

end Canon.TetraComplex
