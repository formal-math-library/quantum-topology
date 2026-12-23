/-
Residue fields of integrally closed local rings in algebraically closed fields.
-/
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Residue fields that are algebraically closed

An integrally closed local ring whose field of fractions is algebraically closed has an
algebraically closed residue field.
-/

open Polynomial

/-- **The residue field is algebraically closed** if the field of fractions is. -/
theorem IsLocalRing.isAlgClosed_residueField (R K : Type*) [CommRing R] [IsLocalRing R]
    [IsIntegrallyClosed R] [Field K] [Algebra R K] [IsFractionRing R K] [IsAlgClosed K] :
    IsAlgClosed (ResidueField R) := by
  refine .of_exists_root _ fun p hp hi ↦ ?_
  obtain ⟨q, hq, hd, hm⟩ := lifts_and_degree_eq_and_monic
    (p.mem_lifts_of_surjective (f := residue R) residue_surjective) hp
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero K q (hd ▸ (degree_pos_of_irreducible hi).ne')
  obtain ⟨r, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 ⟨q, hm, hx⟩
  refine ⟨residue R r, ?_⟩
  rw [aeval_algebraMap_apply, FaithfulSMul.algebraMap_eq_zero_iff] at hx
  rw [← hq, eval_map, eval₂_hom, ← coe_aeval_eq_eval, hx, map_zero]
