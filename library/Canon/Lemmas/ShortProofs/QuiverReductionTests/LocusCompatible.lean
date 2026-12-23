/-
The order of a quiver is compatible with the two reductions.
-/
import Canon.Lemmas.ShortProofs.QuiverReduction.ChartTransport
import Canon.Lemmas.ShortProofs.QuiverReduction.FrobeniusLocus
import Canon.Lemmas.ShortProofs.QuiverReductionTests.SheafExample

/-!
# The functions on the open locus and the two reductions

A central embedding of `O(M_fr(Q, d)°)` in `D_q(Mat(Q, d))°` that intertwines the moment maps takes
the ideal of a fibre into the quantum moment ideal, and quantum Frobenius takes semi-invariants to
semi-invariants.

## Main results

* `ShortProofs.QuiverReductionTests.frobeniusLocus_mem_semiInvariants`: `Fr` takes `S` into `R`.
* `ShortProofs.QuiverReductionTests.reductionCompatible`: all that the sheaf of `R` asks of `Fr`.
-/

noncomputable section

open QuantumGroup SourceTargetQuiver

namespace ShortProofs.QuiverReductionTests

variable {Q : SourceTargetQuiver.{0, 0}} [DecidableEq Q.I₀] [LinearOrder Q.I₁] [Fintype Q.I₁]
  {d : Q.I₀ → ℕ} {q : ℂˣ} {ℓ : ℕ} {hℓ : Odd ℓ} {hℓ1 : 1 < ℓ} {hq : IsPrimitiveRoot (q : ℂ) ℓ}
  {ξ : Q.I₀ → ℂˣ} {θ : Q.I₀ → ℤ}

variable (hℓ hℓ1 hq) in
/-- **Quantum Frobenius takes the semi-invariants of the fibre over `ξ ^ ℓ` to those of
`D_q / I_q`.** -/
theorem frobeniusLocus_mem_semiInvariants [Fintype Q.I₀] (m : ℕ) (z : FramedLocusRing ℂ Q d)
    (hz : z ∈ (FramedLocusRing.action Q d).semiInvariants
      (FramedLocusRing.fibreIdeal ℂ Q d fun v => (ξ v : ℂ) ^ ℓ) θ m) :
    QuiverReduction.frobeniusLocus Q d hℓ hℓ1 hq z ∈ QuantumGlModuleAlgebra.semiInvariants
      (DetLocalizedQuantumQuiverAlgebra.isStandardAction_action Q d q) hℓ hℓ1 hq ξ θ m := by
  have H := (QuiverReduction.isMomentChart_momentChart (Q := Q) (d := d)).isInvariantChart
    (fun v => (ξ v : ℂ) ^ ℓ) θ
  exact (frobeniusCompatible hℓ hℓ1 hq ξ θ).semi m _
    (QuiverReduction.map_mem_semiInvariants H.equivariant H.le_comap hz)

/-- An order with its moment maps and semi-invariants is compatible with the two reductions. -/
theorem reductionCompatible
    {Fr : FramedLocusRing ℂ Q d →ₐ[ℂ] DetLocalizedQuantumQuiverAlgebra q Q d}
    {hFr : ∀ z a, Fr z * a = a * Fr z} {hi : Function.Injective Fr}
    (hμ : IntertwinesMomentMaps hℓ hℓ1 hq hFr hi)
    (hS : ∀ m, ∀ z ∈ (FramedLocusRing.action Q d).semiInvariants
      (FramedLocusRing.fibreIdeal ℂ Q d fun v => (ξ v : ℂ) ^ ℓ) θ m,
      Fr z ∈ QuantumGlModuleAlgebra.semiInvariants
        (DetLocalizedQuantumQuiverAlgebra.isStandardAction_action Q d q) hℓ hℓ1 hq ξ θ m) :
    QuiverSheaf.ReductionCompatible hℓ hℓ1 hq ξ θ (FramedLocusRing.action Q d)
      (FramedLocusRing.fibreIdeal ℂ Q d fun v => (ξ v : ℂ) ^ ℓ) Fr where
  central z := Subalgebra.mem_center_iff.2 fun b => (hFr z b).symm
  fibre _ hz := QuiverReduction.mem_momentIdeal_of_intertwinesMomentMaps hμ ξ hz
  semi := hS

end ShortProofs.QuiverReductionTests

end
