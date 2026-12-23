import Canon.Lemmas.SharedLemmas.Switch.FiniteClusterType.MakeSource
import Canon.Lemmas.SharedLemmas.Switch.FiniteClusterType.SeedValue

/-!
# The finite type criterion for cluster algebras

The finite type criterion of Fomin and Zelevinsky, proved with the roots of Cartan data of finite
type, the symmetrized form of their root data and the A-mutations of cluster ensembles.
-/

namespace Cluster

open ClusterAlgebra SharedLemmas.ClusterType

universe u v

/-- **The finite type criterion.** The set of cluster variables of the cluster algebra of the seed
`S₀` is finite if and only if some seed reachable from `S₀` has an exchange matrix whose Cartan
counterpart is a Cartan matrix of finite type.

Route: if the counterpart has finite type, the columns of the C-matrices stay frames of roots of its
Cartan datum (`SharedLemmas.ClusterType.Frame.mutation`), and a seed is determined by its frame
through the rank two periodicity and confluence (`SharedLemmas.ClusterType.finite_reachable`).
Conversely, the cluster variables have values at positive real points, which follow the A-mutations
of cluster ensembles; with finitely many values every acyclic part of every reachable matrix is
dominant (`SharedLemmas.ClusterType.hereditary_of_finite`), so that a matrix with a counterpart of
finite type is reachable (`SharedLemmas.ClusterType.exists_reach_isFiniteTypeCartan`). -/
theorem finite_clusterVariables_iff_exists_isFiniteTypeCartan_switched {P : Type u}
    [CoefficientSemifield P] {F : Type v} [Field F] [Algebra (MonoidAlgebra ℤ P) F] {n : ℕ}
    (S₀ : SemifieldSeed P F (Fin n)) :
    S₀.clusterVariables.Finite ↔
      ∃ S, S₀.Reachable S ∧ S.B.cartanCounterpart.IsFiniteTypeCartan := by
  constructor
  · intro hfin
    obtain ⟨d, hd, hskew⟩ := S₀.skewSymmetrizable
    obtain ⟨B', hr, hB'⟩ := exists_reach_isFiniteTypeCartan (⟨hd, hskew⟩ :
      FiniteType.Symmetrizes d S₀.B) (hereditary_of_finite hfin)
    obtain ⟨S, hS, rfl⟩ := SemifieldSeed.exists_reachable_B hr
    exact ⟨S, hS, hB'⟩
  · rintro ⟨S, hS, h⟩
    rw [← hS.clusterVariables_eq]
    exact SemifieldSeed.finite_clusterVariables_of_finite_reachable (finite_setOf_reachable S h)

end Cluster
