/-
Freezing a quantum seed in its two presentations.
-/
import Canon.Bridge.Proofs.MullerSkein.Seed
import Canon.Cluster.Freezing

/-!
# Freezing a quantum seed

`Canon/Bridge/Proofs/MullerSkein/Seed.lean` translates the seeds `Canon.QuantumSeed` into the seeds
`Cluster.QuantumSeed`. Under this translation the seed frozen at one mutable index is the seed whose
exchange matrix has lost the column of this index, with the same frame and the same compatibility
matrix.

## Main results

* `SharedLemmasB.FrozenSeed.ofOther_eq_freeze_iff`: the two ways to freeze one index agree.
-/

namespace SharedLemmasB.FrozenSeed

open Cluster.QuantumSeed

variable {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}

/-- A seed with one mutable index less is the translation of the frozen seed exactly if its
exchange matrix is that of the seed without the column of the index, and its frame and its
compatibility matrix are those of the seed. -/
theorem ofOther_eq_freeze_iff (Q : Canon.QuantumSeed v F ex) (i : ι)
    (R : Canon.QuantumSeed v F (ex.erase i)) :
    ofOther (Equiv.refl ι) (fun _ => Iff.rfl) R =
        (ofOther (Equiv.refl ι) (fun _ => Iff.rfl) Q).freeze (ex.erase i) (ex.erase_subset i) ↔
      (∀ j l, R.B j l = Q.B j ⟨l, Finset.mem_of_mem_erase l.2⟩) ∧ R.Λ = Q.Λ ∧ R.M = Q.M := by
  refine ⟨fun h => ⟨fun j l => congrFun₂ (congrArg Cluster.QuantumSeed.B h) j l,
    congrArg Cluster.QuantumSeed.Λ h, congrArg Cluster.QuantumSeed.M h⟩, ?_⟩
  obtain ⟨B, Λ, M⟩ := R
  rintro ⟨hB, rfl, rfl⟩
  obtain rfl : B = fun j (l : ex.erase i) => Q.B j ⟨l, Finset.mem_of_mem_erase l.2⟩ := funext₂ hB
  rfl

end SharedLemmasB.FrozenSeed
