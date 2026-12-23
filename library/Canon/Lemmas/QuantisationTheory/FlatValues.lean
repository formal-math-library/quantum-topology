import Canon.Lemmas.QuantisationTheory.FlatLines
import Canon.Lemmas.FurtherProofs.LaszloTransport.ProjectiveSections

/-!
# The values of a flat section of the projectivised Verlinde bundle

The values of a flat section at a point of Teichmüller space are the non-zero vectors of one line of
the fibre there, the value of the section in the projectivised fibre.

* `QuantisationTheory.FlatLines.isValueAt_iff_mk_eq_line`.
-/

noncomputable section

namespace QuantisationTheory.FlatLines

open FlatConnection QuantumRep.SUn
open scoped MatrixGroups LinearAlgebra.Projectivization

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {k : ℕ+}
  {u : (SurfaceGroupExtension g →* SL(2, ℝ)) →
    (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
        ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ) →ₗ[ℂ]
        ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ)}
  {hu : Q.IsProjectiveHitchinConnection k u}
  {h : SurfaceGroupExtension g →* SL(2, ℝ)}

/-- **The value of a section of a projective bundle.** At a point of Teichmüller space the vectors
that `QuantumModuli.IsValueAt` admits for a flat section are exactly the non-zero vectors of the
line that the section has in the fibre there. -/
theorem isValueAt_iff_mk_eq_line (hh : IsTeichmullerPoint h) {x : Q.FlatProjectiveSection k u hu}
    {v : Q.verlindeFibre k h hh} (hv : v ≠ 0) :
    QuantumModuli.IsValueAt Q k u hu h x v.1 ↔ Projectivization.mk ℂ v hv = line hh x := by
  refine ⟨fun hx => (line_eq_of_isValueAt hh hv hx).symm, fun e => ?_⟩
  induction x using Quotient.inductionOn with
  | _ T =>
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).1 e
    have hs : (a : ℂ) • T.1 h = v.1 := congrArg Subtype.val ha
    exact ⟨⟨(a : ℂ) • T.1, LaszloTransport.isCovariantConstant_smul T.2 a.ne_zero⟩,
      Quotient.sound fun h' _ => ⟨(a⁻¹ : ℂˣ), by simp [smul_smul]⟩, hs⟩

end QuantisationTheory.FlatLines
