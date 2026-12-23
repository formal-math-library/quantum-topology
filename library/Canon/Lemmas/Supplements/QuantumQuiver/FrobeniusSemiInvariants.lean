/-
Quantum Frobenius on the functions of the open locus of a quiver is equivariant.
-/
import Canon.Lemmas.Supplements.QuantumQuiver.FrobeniusLocus
import Canon.Lemmas.FurtherNotions.QuantumQuiver.FrobeniusEmbeddings
import Canon.Lemmas.FurtherNotions.QuantumQuiver.FullEquivariance
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.SemiInvariantDual
import Canon.Lemmas.ShortProofs.QuiverReduction.ChartTransport

/-!
# Quantum Frobenius and the actions of `GL_d`

The quantum group of `GL_d` acts on `D_q(Mat(Q, d))°`, and through quantum Frobenius on the
functions of `M_fr(Q, d)°`.  Quantum Frobenius on these functions respects the two actions, so it
takes semi-invariants to semi-invariants.

## Main results

* `Supplements.isFrobeniusEquivariant_locusFrobenius`: it respects the actions.
* `Supplements.intertwinesMomentMaps_locusFrobenius`: it takes the classical moment map to the
  quantum one.
* `Supplements.locusFrobenius_mem_semiInvariants`: semi-invariants go to semi-invariants.
-/

open QuantumGroup SourceTargetQuiver ShortProofs.QuiverReduction FurtherNotions.QuantumQuiver

namespace Supplements

variable {Q : SourceTargetQuiver.{0, 0}} {d : Q.I₀ → ℕ} [DecidableEq Q.I₀] [Fintype Q.I₀]
  [Fintype Q.I₁] [LinearOrder Q.I₁] {q : ℂˣ} {ℓ : ℕ} (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
  (hq : IsPrimitiveRoot (q : ℂ) ℓ)

/-- **Quantum Frobenius on `O(M_fr(Q, d)°)` is equivariant.** -/
theorem isFrobeniusEquivariant_locusFrobenius :
    IsFrobeniusEquivariant (FramedLocusRing.action Q d)
      (DetLocalizedQuantumQuiverAlgebra.action Q d q) (locusFrobenius Q d hℓ hℓ1 hq) :=
  locusFrobenius_eq (Q := Q) (d := d) hℓ hℓ1 hq ▸
    (isFrobeniusEquivariant_frobeniusEmbedding hℓ hℓ1 hq
      fun v => isLusztigFrobenius_gl hℓ hℓ1 hq (d v)).comp _ isMomentChart_momentChart.equivariant

/-- **It takes the classical moment map to the quantum one.** -/
theorem intertwinesMomentMaps_locusFrobenius :
    IntertwinesMomentMaps hℓ hℓ1 hq (locusFrobenius_comm (Q := Q) (d := d) hℓ hℓ1 hq)
      (locusFrobenius_injective hℓ hℓ1 hq) :=
  intertwinesMomentMaps_iff.2 ⟨isFrobeniusEquivariant_locusFrobenius hℓ hℓ1 hq, fun v =>
    ⟨_, isPowerMatrix_reflectionFrobenius hℓ hℓ1 hq (d v),
      exists_momentMap_locusFrobenius hℓ hℓ1 hq v⟩⟩

/-- **Quantum Frobenius takes the semi-invariants of the fibre over `ξ ^ ℓ` to those of
`D_q / I_q`.** -/
theorem locusFrobenius_mem_semiInvariants {ξ : Q.I₀ → ℂˣ} {θ : Q.I₀ → ℤ} (m : ℕ)
    (z : FramedLocusRing ℂ Q d) (hz : z ∈ (FramedLocusRing.action Q d).semiInvariants
      (FramedLocusRing.fibreIdeal ℂ Q d fun v => (ξ v : ℂ) ^ ℓ) θ m) :
    locusFrobenius Q d hℓ hℓ1 hq z ∈ QuantumGlModuleAlgebra.semiInvariants
      (DetLocalizedQuantumQuiverAlgebra.isStandardAction_action Q d q) hℓ hℓ1 hq ξ θ m := by
  have H := (isMomentChart_momentChart (Q := Q) (d := d)).isInvariantChart
    (fun v => (ξ v : ℂ) ^ ℓ) θ
  rw [locusFrobenius_eq]
  exact frobeniusEmbedding_mem_semiInvariants hℓ hℓ1 hq
    (fun w => FurtherProofs.QuiverAzumaya.isQuantumFrobenius_vertex hℓ hℓ1 hq (d w))
    (fun _ hy => ShortProofs.QuiverMoment.frobeniusEmbedding_mem_momentIdeal hℓ hℓ1 hq ξ hy)
    (map_mem_semiInvariants H.equivariant H.le_comap hz)

end Supplements
