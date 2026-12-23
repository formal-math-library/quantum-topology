/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.StateSum.ManifoldInvariant

/-!
# Signs on the top simplices of a triangulation

An orientation `TriangulationB.Orientation` is a choice of signs whose chain is a cycle, so it
exists only for closed manifolds.  For a manifold with boundary the chain
`TriangulationB.signedChain T ε` of a choice of signs `ε` is a fundamental cycle relative to the
boundary; `TriangulationB.signedOrderings T ε` lists the positive orderings of the tetrahedra.
For the signs of an orientation they are `Orientation.singularChain` and
`Orientation.positiveOrderings`.
-/

namespace TriangulationB

universe w

variable {X : Type w} [TopologicalSpace X] (T : TriangulationB X)

/-- The singular chain `∑ ε Δ • Δ` of signs on the `d`-simplices of a triangulation. -/
noncomputable def signedChain {d : ℕ} (ε : T.Simplex d → ℤˣ) :
    AlgebraicTopology.singularChain X d :=
  ∑ s : T.Simplex d, Finsupp.single s.toSSet ((ε s : ℤˣ) : ℤ)

/-- The positively ordered tetrahedra for signs on the tetrahedra of a triangulation: the
permutations, of sign `ε Δ`, of the increasing orders of the tetrahedra `Δ`. -/
def signedOrderings (ε : T.Simplex 3 → ℤˣ) : Set (Fin 4 → Fin T.numVertices) :=
  {p | ∃ (s : T.Simplex 3) (π : Equiv.Perm (Fin 4)),
    p = s.vertex ∘ π ∧ Equiv.Perm.sign π = ε s}

variable {T}

theorem Orientation.signedChain_sign {d : ℕ} (o : T.Orientation d) :
    T.signedChain o.sign = o.singularChain :=
  rfl

theorem Orientation.signedOrderings_sign (o : T.Orientation 3) :
    T.signedOrderings o.sign = o.positiveOrderings :=
  rfl

end TriangulationB
