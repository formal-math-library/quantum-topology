/-
Hitchin's connection exists over the moduli spaces of coprime rank and degree, and his formula
determines it.
-/
import Canon.Lemmas.Supplements.QuantumRep.FormulaEquivalence
import Canon.Lemmas.FurtherNotions.HitchinFormula.RotatedCurve
import Canon.Lemmas.FurtherNotions.HitchinOperator.FormulaOperator
import Canon.Lemmas.FurtherNotions.HitchinOperator.RicciExists
import Canon.Lemmas.QuantumRep.HitchinOperator
import Canon.Lemmas.QuantumRep.SUnCoprime

/-!
# Existence and uniqueness of Hitchin's connection

For coprime rank and degree the moduli space is a compact manifold.  There the Kähler metrics have
Ricci potentials, and Hitchin's formula gives the operators of his connection.  They do not depend
on the metrics, the Ricci potentials, the squares of vector fields and the turned path that the
formula names.

## Main results

* `Supplements.exists_isHitchinFormula_of_potentials`: operators with Hitchin's formula exist
  where there are smooth Ricci potentials.
* `Supplements.exists_isProjectiveHitchinConnection`: the connection exists.
* `Supplements.eq_of_hasExplicitFormula`: the formula determines its operators.
-/

open FurtherTheory.Faithful FlatConnection QuantumRep.SUn
open FurtherNotions.HitchinFormula FurtherNotions.HitchinOperator
open scoped ContDiff Manifold MatrixGroups

noncomputable section

namespace Supplements

variable {g n N : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {k : ℕ+}

/-- **Operators with Hitchin's formula exist** for functions that depend smoothly on the point of
Teichmüller space. -/
theorem exists_isFormulaFamily_of_contDiff (C : TeichmullerCoordinates g N)
    {F : (SurfaceGroupExtension g →* SL(2, ℝ)) → irreducibleModuli g n d → ℝ}
    {φ : EuclideanSpace ℝ (Fin N) → irreducibleModuli g n d → ℝ}
    (hφ : ∀ m, ContDiff ℝ ∞ fun y => φ y m)
    (hFφ : ∀ h, IsTeichmullerPoint h → ∀ m, 2 * F h m = φ (C.coord h) m) (k : ℕ+) :
    ∃ u, IsFormulaFamily Q k F u :=
  exists_isFormulaFamily C k
    (D := fun h V m => 2⁻¹ * ∑ a, C.dcoord h V a *
      deriv (fun τ : ℝ => φ (C.coord h + τ • EuclideanSpace.single a 1) m) 0)
    (fun c hc t m => ((hasDerivAt_comp_coord C (hφ m) hc t).const_mul 2⁻¹).congr_of_eventuallyEq
      (.of_forall fun τ => by
        simp only [← hFφ _ (hc.1 τ) m, inv_mul_cancel_left₀ (two_ne_zero' ℝ)]))
    fun _ hc t => exists_isRotatedVariation Q hc t

/-- **Operators with Hitchin's formula exist**, where there are Ricci potentials that depend
smoothly on the point of Teichmüller space. -/
theorem exists_isHitchinFormula_of_potentials (C : TeichmullerCoordinates g N)
    {F : (SurfaceGroupExtension g →* SL(2, ℝ)) → irreducibleModuli g n d → ℝ}
    {φ : EuclideanSpace ℝ (Fin N) → irreducibleModuli g n d → ℝ} (hF : Q.AreRicciPotentials F)
    (hφ : ∀ m, ContDiff ℝ ∞ fun y => φ y m)
    (hFφ : ∀ h, IsTeichmullerPoint h → ∀ m, 2 * F h m = φ (C.coord h) m) (k : ℕ+) :
    ∃ u, Q.IsHitchinFormula k u :=
  (exists_isFormulaFamily_of_contDiff C hφ hFφ k).imp fun _ hu => hu.isHitchinFormula hF

/-- **Hitchin's connection exists** for coprime rank and degree. -/
theorem exists_isProjectiveHitchinConnection (Q : QuantumModuli g n d) (hn : 2 ≤ n)
    (hd : Nat.Coprime d.val n) (k : ℕ+) : ∃ u, Q.IsProjectiveHitchinConnection k u := by
  have : NeZero n := ⟨by omega⟩
  let := Q.charted
  obtain ⟨N, ⟨C⟩⟩ := exists_teichmullerCoordinates Q.two_le_genus
  have hirr := irreducibleModuli_eq_univ (g := g) hd
  obtain ⟨F, hF⟩ := exists_areRicciPotentials Q C hirr rfl
  obtain ⟨φ, hφ, -, hFφ⟩ := exists_isDensityFamily_two_mul C hirr rfl hF
  obtain ⟨u, hu⟩ := exists_isHitchinFormula_of_potentials C hF (fun m => contMDiff_iff_contDiff.1
    (hφ.contMDiff.comp (contMDiff_id.prodMk (contMDiff_const (c := m))))) hFφ k
  have hM : HasSmoothModuli g n d := .inl ⟨hn, hd⟩
  have hu' := (hasExplicitFormula_iff_isHitchinFormula hn).2 hu
  exact ⟨u, QuantumModuli.isHitchinOperator_iff.2
    ⟨(hasHeatLaws_of_isHitchinFormula C hirr rfl hu).toIsConnectionForm, fun _ => hu'⟩,
    fun _ => hu', fun h => (h hM).elim, fun h => (h hM).elim, fun h => (h hM).elim⟩

/-- **Hitchin's formula determines his connection** for coprime rank and degree: at every tangent
vector of Teichmüller space two families of operators with the formula agree on the smooth
sections. -/
theorem eq_of_hasExplicitFormula (hn : 2 ≤ n) (hd : Nat.Coprime d.val n)
    {u u' : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
      (Q.CircleBundle → ℂ) →ₗ[ℂ] (Q.CircleBundle → ℂ)}
    (hu : Q.HasExplicitFormula k u) (hu' : Q.HasExplicitFormula k u')
    {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} (hc : IsSmoothMarkingCurve c) (t : ℝ)
    {s : Q.CircleBundle → ℂ} (hs : s ∈ Q.smoothSections k) :
    u (c t) (markingVelocity c t) s = u' (c t) (markingVelocity c t) s := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨N, ⟨C⟩⟩ := exists_teichmullerCoordinates Q.two_le_genus
  exact eq_of_isHitchinFormula C (irreducibleModuli_eq_univ hd) rfl
    ((hasExplicitFormula_iff_isHitchinFormula hn).1 hu)
    ((hasExplicitFormula_iff_isHitchinFormula hn).1 hu') hc t hs

end Supplements

end
