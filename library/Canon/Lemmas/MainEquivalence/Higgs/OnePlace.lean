import Canon.Lemmas.ClassicalLanglands.CurveField.Duality.Basic
import Canon.Lemmas.MainEquivalence.Connected.PoleClass

/-!
# Classes of the cohomology of a bundle at one place

Let two rational sections of a bundle be regular on one chart of a curve each, up to one place `P`.
The pairing of the class of their difference with a section of the dual bundle with values in the
differentials is a residue at `P`.

## Main results

* `CurveField.IsLatticeFamily.formPairing_poleAdele`
-/

open AlgebraicSet KaehlerDifferential

namespace CurveField

variable {k K V : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Field K] [Algebra k K]
  [IsCurveField k K] [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V]
  {L : Place k K → Submodule k V} {t : K}

/-- **Classes at one place** pair with the dual sections by a residue there. -/
theorem IsLatticeFamily.formPairing_poleAdele (hL : IsLatticeFamily L) {φ : V →ₗ[K] Ω[K⁄k]}
    (hφ : φ ∈ dualForms L) {P : Place k K} {w₀ w₁ v w : V} (hv : w₀ + v = w₁)
    (h₀ : ∀ x ≠ P, t ∈ x.ring → w₀ ∈ L x) (h₁ : ∀ x ≠ P, t ∉ x.ring → w₁ ∈ L x)
    (hw₀ : t ∈ P.ring → w = w₀) (hw₁ : t ∉ P.ring → w = w₁) :
    formPairing hL φ (poleAdele L t v) = placeResidue P (φ w) := by
  classical
  have hfin : (Function.support fun x ↦ placeResidue x (φ w₀)).Finite :=
    finite_setOf_placeResidue_ne_zero _
  have h (x : Place k K) : (poleAdele L t v).1 x + w₀ = if t ∈ x.ring then w₀ else w₁ := by
    split_ifs with hx
    · rw [poleAdele_of_mem L t v hx, zero_add]
    · rw [poleAdele_of_notMem L t v hx, add_comm, hv]
  rw [formPairing_apply, ← add_zero (∑ᶠ x, _), ← finsum_placeResidue_eq_zero (φ w₀),
    ← finsum_add_distrib (hL.finite_support_placeResidue φ (poleAdele L t v).2) hfin]
  simp only [← map_add, h]
  rw [finsum_eq_single _ P fun x hx ↦ ?_]
  · split_ifs with hP
    · rw [hw₀ hP]
    · rw [hw₁ hP]
  · refine placeResidue_eq_zero (hφ x _ ?_)
    split_ifs with ht
    · exact h₀ x hx ht
    · exact h₁ x hx ht

end CurveField
