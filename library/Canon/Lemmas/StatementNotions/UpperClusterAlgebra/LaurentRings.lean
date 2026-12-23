/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Cluster.SemifieldSeed
import Canon.StatementNotions.UpperClusterAlgebra

/-!
# Upper cluster algebras over the group ring

Over the group ring of the coefficients, the upper cluster algebra of a seed is the intersection of
the rings of Laurent polynomials of the seeds reachable from it.

## Main results

* `StatementNotions.UpperClusterAlgebra.mem_upperClusterAlgebra_iff`
-/

open Cluster ClusterAlgebra

namespace StatementNotions.UpperClusterAlgebra

variable {P : Type*} [CoefficientSemifield P] {F : Type*} [Field F]
  [Algebra (MonoidAlgebra ℤ P) F] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The cluster that a list of mutations makes of a seed, from its data and from the seed. -/
theorem foldl_mutate_fst (S : SemifieldSeed P F ι) (ks : List ι) :
    (ks.foldl (upperClusterAlgebra.mutate (MonoidAlgebra.of ℤ P)) (S.x, S.y, S.B)).1 =
      (ks.foldl SemifieldSeed.mutate S).x := by
  induction ks generalizing S with
  | nil => rfl
  | cons k ks ih => exact ih (S.mutate k)

/-- The seeds reachable from a seed are those that lists of mutations make of it. -/
theorem reachable_iff_exists_foldl {S T : SemifieldSeed P F ι} :
    S.Reachable T ↔ ∃ ks : List ι, ks.foldl SemifieldSeed.mutate S = T := by
  constructor
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨[], rfl⟩
    | head h _ ih =>
      obtain ⟨⟨k, rfl⟩, ks, rfl⟩ := h, ih
      exact ⟨k :: ks, rfl⟩
  · rintro ⟨ks, rfl⟩
    induction ks generalizing S with
    | nil => exact .refl
    | cons k ks ih => exact .head ⟨k, rfl⟩ ih

/-- **The upper cluster algebra over the group ring** is the intersection of the rings of Laurent
polynomials in the clusters of all seeds. -/
theorem mem_upperClusterAlgebra_iff {S : SemifieldSeed P F ι} {z : F} :
    z ∈ upperClusterAlgebra (MonoidAlgebra.of ℤ P) S.algebraicIndependent S.generates S.y
        S.skewSymmetrizable ↔ ∀ T, S.Reachable T → z ∈ T.laurentRing := by
  simp only [upperClusterAlgebra, foldl_mutate_fst, Algebra.mem_iInf, reachable_iff_exists_foldl,
    forall_exists_index, forall_apply_eq_imp_iff]
  rfl

end StatementNotions.UpperClusterAlgebra
