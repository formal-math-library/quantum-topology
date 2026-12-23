import Canon.Lemmas.Links3.Proofs.Cluster.QuantumSeed
import Canon.Published.Cluster.Relabelling
import Canon.Published3.QuantumCluster.MutationFactor

/-!
# Renumbered quantum seeds and the factors of quantum mutations

The renumberings of quantum seeds and the factors of the quantum mutation of cluster X-coordinates
are the same in the proofs and in the official notions.

## Main results

* `Published3.Links.QuantumMutation.isReindexing_agreement`
* `Published3.Links.QuantumMutation.xMutationProd_agreement`
* `Published3.Links.QuantumMutation.xMutationFactor_agreement`
-/

namespace Published3.Links.QuantumMutation

open Published.Cluster (relabelQuantumSeed)
open Published3.Links.QuantumSeed (seedEquiv)

/-- **Renumbered quantum seeds.** A seed of the proofs is another one renumbered by some permutation
exactly when the official seed with the same matrices and frame is a relabelling of the other. -/
theorem isReindexing_agreement {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F]
    [Algebra k F] {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}
    (S S' : Canon.QuantumSeed v F ex) :
    (∃ σ, Canon.QuantumSeed.IsReindexing σ S S') ↔
      ∃ (σ : Equiv.Perm ι) (hσ : ∀ i, σ i ∈ ex ↔ i ∈ ex),
        seedEquiv S' = relabelQuantumSeed σ hσ (seedEquiv S) :=
  exists_congr fun σ => Cluster.QuantumSeed.isReindexing_iff_eq_reorder (Equiv.refl ι)
    (fun _ => Iff.rfl) σ S S'

variable {R : Type*} [CommRing R]

/-- **The product in a quantum mutation.** -/
theorem xMutationProd_agreement {D : Type*} [Semiring D] [Algebra R D] (q : Rˣ) (a : ℕ) (x : D) :
    Canon.xMutationProd q a x = QuantumCluster.mutationProduct (q : R) x a :=
  rfl

/-- **The factor of a quantum mutation.** The factor of the proofs for the generator `i` and the
direction `k` is the official one for the generator `X k` and the entry `ε i k`. -/
theorem xMutationFactor_agreement [IsDomain R] {ι : Type*} [Fintype ι] [DecidableEq ι] (q : Rˣ)
    (ε : Matrix ι ι ℤ) (k i : ι) :
    Canon.xMutationFactor q ε k i = QuantumCluster.mutationFactor (q : R)
      (Canon.BasedQuantumTorus.toFractionRing q ε (Canon.BasedQuantumTorus.gen q ε k)) (ε i k) :=
  rfl

end Published3.Links.QuantumMutation
