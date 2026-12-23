import Canon.Lemmas.Port.Topology.SingularHomology.GermLocal

/-!
# Cochains of a complement that vanish near the closed set

Let `D` be a closed subset of a space `X`, both acyclic, such that near each point of `D` there
are arbitrarily small acyclic pairs. Then every cocycle of `X \ D` that is locally zero at `D` is
the coboundary of one that is locally zero at `D`: extension by zero identifies their cohomology
with that of `X` relative to the germs at `D`.

## Main results

* `Port.exists_locallyZero_coboundary_eq_of_acyclic`
* `Port.eq_zero_of_locallyZero_of_acyclic`
-/

noncomputable section

open Finsupp Set Filter Topology

namespace Port

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R] {D : Set X}
  {x₀ : X} {k : ℕ}

/-- The chains of a space modulo those at a point are acyclic, for the trivial twist. -/
abbrev IsPointAcyclic (R : Type) [CommRing R] {Z : Type} [TopologicalSpace Z] (z : Z) : Prop :=
  (EdgeTwist.trivial Z R).IsRelAcyclic univ {z}

open scoped Classical in
/-- A cochain of a subspace extended by zero. -/
def extendCochain (W : Set X) (φ : SingularSimplex W k → R) (σ : SingularSimplex X k) : R :=
  if h : range σ ⊆ W then φ ⟨fun t ↦ ⟨σ t, h ⟨t, rfl⟩⟩, σ.continuous.subtype_mk _⟩ else 0

end Port
