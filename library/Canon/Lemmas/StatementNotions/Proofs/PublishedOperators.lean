/-
The published formula for Hitchin's connection defines operators.
-/
import Canon.Lemmas.FurtherNotions.HitchinFormula.Proofs.Existence
import Canon.Lemmas.StatementNotions.PublishedOperators

/-!
# The published formula for Hitchin's connection has a meaning

Let `n` and `d` be coprime, or let `(g, n, d) = (2, 2, 0)`.  The moduli space has Ricci potentials
with the published constant, and they are smooth in the point of Teichmüller space.  So there are
operators with the published formula.  For `(2, 2, 0)` they give no connection in the Verlinde
bundles: `FurtherProofs.not_preservesVerlindeBundle_of_hasPublishedFormula`.

## Main results

* `StatementNotions.exists_areRicciPotentials_contDiff`: the potentials.
* `StatementNotions.exists_hasPublishedFormula_of_smooth`: the operators.
-/

open FurtherTheory.Faithful FlatConnection FurtherNotions.HitchinFormula FurtherNotions.HitchinOperator
open QuantumRep.SUn
open scoped ContDiff MatrixGroups

noncomputable section

namespace StatementNotions

variable {g n : ℕ} {d : ZMod n} (Q : QuantumModuli g n d)
  (hd : Nat.Coprime d.val n ∨ (g = 2 ∧ n = 2 ∧ d = 0))
include hd

/-- A smooth moduli space has Ricci potentials that are smooth in the point of Teichmüller space. -/
theorem exists_areRicciPotentials_contDiff {N : ℕ} (C : TeichmullerCoordinates g N) :
    ∃ (F : (SurfaceGroupExtension g →* SL(2, ℝ)) → irreducibleModuli g n d → ℝ)
      (φ : EuclideanSpace ℝ (Fin N) → irreducibleModuli g n d → ℝ), Q.AreRicciPotentials F ∧
        (∀ m, ContDiff ℝ ∞ fun y => φ y m) ∧
          ∀ h, IsTeichmullerPoint h → ∀ m, 2 * F h m = φ (C.coord h) m := by
  have : NeZero n := ⟨Q.rank_pos.ne'⟩
  let := Q.charted
  obtain hd | ⟨rfl, rfl, rfl⟩ := hd
  · have hirr := irreducibleModuli_eq_univ (g := g) hd
    obtain ⟨F, hF⟩ := exists_areRicciPotentials Q C hirr rfl
    obtain ⟨φ, hφ, -, hFφ⟩ := exists_isDensityFamily_two_mul C hirr rfl hF
    exact ⟨F, φ, hF, fun m => contMDiff_iff_contDiff.1
      (hφ.contMDiff.comp (contMDiff_id.prodMk (contMDiff_const (c := m)))), hFφ⟩
  · obtain ⟨F, hF⟩ := exists_areRicciPotentials_genusTwo Q C
    exact ⟨F, fun y m => 2 * F (C.lift y) m, hF, fun m => contMDiff_iff_contDiff.1
      ((contMDiff_two_mul_potential C hF).comp (contMDiff_id.prodMk (contMDiff_const (c := m)))),
      fun h hh m => by rw [potential_eq_lift C hF hh]⟩

/-- **Operators with the published formula exist** on the smooth moduli spaces. -/
theorem exists_hasPublishedFormula_of_smooth (k : ℕ+) : ∃ u, HasPublishedFormula Q k u := by
  obtain ⟨N, ⟨C⟩⟩ := exists_teichmullerCoordinates Q.two_le_genus
  obtain ⟨F, φ, hF, hφ, hFφ⟩ := exists_areRicciPotentials_contDiff Q hd C
  exact exists_hasPublishedFormula C k (fun σ => hF σ.1 σ.2)
    (D := fun h V m => 2⁻¹ * ∑ a, C.dcoord h V a *
      deriv (fun τ : ℝ => φ (C.coord h + τ • EuclideanSpace.single a 1) m) 0)
    fun c hc t m => ((hasDerivAt_comp_coord C (hφ m) hc t).const_mul 2⁻¹).congr_of_eventuallyEq
      (.of_forall fun τ => by simp only [← hFφ _ (hc.1 τ) m, inv_mul_cancel_left₀ (two_ne_zero' ℝ)])

end StatementNotions

end
