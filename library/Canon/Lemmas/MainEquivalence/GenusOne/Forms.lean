import Canon.Lemmas.ClassicalLanglands.CurveField.Descent.Sections
import Canon.Lemmas.ClassicalLanglands.CurveField.Duality.Canonical

/-!
# The form without zeros on a curve of genus one

## Main result

* `CurveField.exists_form_of_genus_eq_one`
-/

open AlgebraicSet KaehlerDifferential Module

namespace CurveField

variable {k K : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Field K] [Algebra k K]
  [IsCurveField k K]

/-- **A curve of genus one has a form without zeros and poles.** -/
theorem exists_form_of_genus_eq_one (hg : genus k K = 1) :
    ∃ η : Ω[K⁄k], η ≠ 0 ∧ ∀ (x : Place k K) f, f • η ∈ regularForms x ↔ f ∈ x.ring := by
  have h := finrank_dualForms (isLatticeFamily_regular (k := k) (K := K))
  have := Module.nontrivial_of_finrank_pos (R := k) (zero_lt_one.trans_eq (hg.symm.trans h.symm))
  obtain ⟨φ, hφ⟩ := exists_ne (0 : dualForms (regular : Place k K → Submodule k K))
  have hη : φ.1 1 ≠ 0 := fun h1 ↦ hφ (Subtype.ext (LinearMap.ext_ring h1))
  have h0 : formDivisor (φ.1 1) = 0 := by
    refine eq_zero_of_degree_eq_zero (fun x ↦ ?_) (by rw [degree_formDivisor hη, hg]; rfl)
    have h1 := (smul_mem_regularForms_iff x hη 1).1 (by simpa using φ.2 x 1 (one_mem x.ring))
    rw [mem_ordGE, or_iff_right one_ne_zero, ord_one] at h1
    rw [formDivisor_apply]
    omega
  refine ⟨_, hη, fun x f ↦ ?_⟩
  rw [smul_mem_regularForms_iff x hη, ← formDivisor_apply, h0, Finsupp.coe_zero, Pi.zero_apply,
    neg_zero, ordGE_zero]
  rfl

end CurveField
