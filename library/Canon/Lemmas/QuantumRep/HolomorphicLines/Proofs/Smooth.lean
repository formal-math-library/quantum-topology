/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumRep.HolomorphicLines.Proofs.Coprime
import Canon.Lemmas.QuantumRep.HolomorphicLines.Proofs.GenusTwo

/-!
# The holomorphic line bundles on a smooth moduli space

Where the moduli space of flat connections is a manifold, for coprime rank and degree and for
projective space, every holomorphic line bundle on it is a power of the prequantum line bundle.

## Main result

* `QuantumRep.SUn.QuantumModuli.exists_isPowerFrame`
-/

open FlatConnection
open scoped MatrixGroups

noncomputable section

namespace QuantumRep.SUn.QuantumModuli

variable {g n : ℕ} {d : ZMod n} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {ι : Type*}

/-- **The prequantum line bundle generates the Picard group**: where the moduli space is a manifold,
every holomorphic line bundle `E` on the complex manifold of a point of Teichmüller space is
isomorphic to a power of the prequantum line bundle, which has frames that change like those of
`E`. -/
theorem exists_isPowerFrame (Q : QuantumModuli g n d) (hQ : HasSmoothModuli g n d)
    (hh : IsTeichmullerPoint h) {E : VectorBundleCore ℂ (SpecialUnitaryModuli g n d) ℂ ι}
    (hE : Q.IsHolomorphicLine h hh E) :
    ∃ (k : ℤ) (w : ι → Q.Total → ℂ), (∀ i, Q.IsPowerFrame h hh k (E.baseSet i) (w i)) ∧
      ∀ i j p, Q.proj p ∈ E.baseSet i ∩ E.baseSet j →
        w i p = E.coordChange i j (Q.proj p) 1 * w j p := by
  obtain ⟨-, hd⟩ | ⟨rfl, rfl, rfl⟩ := hQ
  · exact exists_isPowerFrame_of_coprime hd hE
  · exact exists_isPowerFrame_genusTwo Q hh E hE

end QuantumRep.SUn.QuantumModuli
