/-
The forms of the coordinates as chain maps, and primitives of maps that are zero on cohomology.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.CohomologicalFields
import Canon.Lemmas.QuantisationTheory.BVBFV.DiscSpace.AcyclicPair
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.DualClasses
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Existence
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Primitives of chain maps into forms

A chain map from a complex of real vector spaces that carries cycles to boundaries is homotopic
to zero.  The forms of the coefficient vectors of a space of residual fields, in all degrees, give
chain maps into the families of forms with Dirichlet conditions.

## Main definitions

* `QuantisationTheory.BVBFV.familyDeriv`: the exterior derivative of a family of forms.
* `QuantisationTheory.BVBFV.differentialBSigned`: the differential of the dual forms.

## Main results

* `QuantisationTheory.BVBFV.exists_homotopy`: homotopies to zero.
* `QuantisationTheory.BVBFV.familyDeriv_formA`, `QuantisationTheory.BVBFV.familyDeriv_formB`.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical
open Module Manifold BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open AcyclicPair

/-- **A chain map carrying cycles to boundaries is homotopic to zero.** -/
theorem exists_homotopy {C F : Type*} [AddCommGroup C] [Module ℝ C] [AddCommGroup F] [Module ℝ F]
    (D : C →ₗ[ℝ] C) (d : F →ₗ[ℝ] F) (f : C →ₗ[ℝ] F) (hD : ∀ v, D (D v) = 0)
    (hcomm : ∀ v, d (f v) = f (D v)) (hcyc : ∀ z, D z = 0 → f z ∈ LinearMap.range d) :
    ∃ A : C →ₗ[ℝ] F, ∀ v, f v = d (A v) + A (D v) := by
  obtain ⟨s, hs⟩ := D.rangeRestrict.exists_rightInverse_of_surjective D.range_rangeRestrict
  obtain ⟨h, hh⟩ := LinearMap.exists_extend s
  have hDh : ∀ v, D (h (D v)) = D v := fun v => by
    have e : h (D v) = s ⟨D v, LinearMap.mem_range_self D v⟩ :=
      LinearMap.congr_fun hh ⟨D v, LinearMap.mem_range_self D v⟩
    rw [e]
    exact congrArg Subtype.val (LinearMap.congr_fun hs ⟨D v, LinearMap.mem_range_self D v⟩)
  obtain ⟨u, hu⟩ := d.rangeRestrict.exists_rightInverse_of_surjective d.range_rangeRestrict
  obtain ⟨Θ, hΘ⟩ := LinearMap.exists_extend
    (u ∘ₗ LinearMap.codRestrict (LinearMap.range d) (f ∘ₗ (LinearMap.ker D).subtype)
      fun z => hcyc z.1 (LinearMap.mem_ker.1 z.2))
  have hdΘ : ∀ z, D z = 0 → d (Θ z) = f z := fun z hz => by
    rw [show Θ z = _ from LinearMap.congr_fun hΘ ⟨z, LinearMap.mem_ker.2 hz⟩]
    exact congrArg Subtype.val (LinearMap.congr_fun hu ⟨f z, hcyc z hz⟩)
  refine ⟨(Θ + (f ∘ₗ h - Θ) ∘ₗ (D ∘ₗ h)) ∘ₗ (LinearMap.id - h ∘ₗ D), fun v => ?_⟩
  have hz : D (v - h (D v)) = 0 := by rw [map_sub, hDh, sub_self]
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.id_apply,
    hD, map_zero, sub_zero]
  have h1 : d (Θ (v - h (D v)) + (f (h (D (h (v - h (D v))))) - Θ (D (h (v - h (D v)))))) =
      f v - f (h (D v)) := by
    rw [map_add, map_sub d, hdΘ _ hz, hcomm, hdΘ _ (hD _), hDh, sub_self, add_zero, map_sub]
  have h2 : Θ (D v) + (f (h (D (h (D v)))) - Θ (D (h (D v)))) = f (h (D v)) := by
    rw [hDh, add_sub_cancel]
  rw [h1, h2, sub_add_cancel]

variable {n : ℕ} {P : PolarisedManifold n}

/-- The exterior derivative of a family of forms with Dirichlet conditions on a union of
components, one in each degree. -/
def familyDeriv {s : Set P.N} (hs : IsClopen s) :
    (∀ q, relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s q) →ₗ[ℝ]
      ∀ q, relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s q :=
  LinearMap.pi fun q =>
    match q with
    | 0 => 0
    | q + 1 => (LinearMap.codRestrict _ (relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s q)
        fun ν => extDeriv_mem_relativeForms hs ν) ∘ₗ LinearMap.proj q

variable (W : ResidualSpace P)

/-- Forms of homogeneous coefficients of another degree vanish. -/
theorem formA_eq_zero_of_ne {p q : ℕ} (h : p ≠ q) {a : W.Res → ℝ} (ha : IsHomogeneous W p a) :
    formA W q a = 0 :=
  relativeForms_ext fun x w => (formA_apply W q a x w).trans <| Finset.sum_eq_zero fun r _ => by
    by_cases hr : W.deg r = p
    · exact mul_eq_zero_of_right _ (wedgeValue_singleton_of_ne (hr ▸ h) _ w)
    · rw [ha r hr, zero_mul]

/-- Only the coefficients of one degree enter its form. -/
theorem formA_filter (q : ℕ) (a : W.Res → ℝ) :
    formA W q (fun r => if W.deg r = q then a r else 0) = formA W q a :=
  relativeForms_ext fun x w => by
    rw [formA_apply, formA_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : W.deg r = q
    · rw [if_pos hr]
    · have h0 := fun c : ℝ => mul_eq_zero_of_right c
        (wedgeValue_singleton_of_ne hr ((W.chi r).1 x) w)
      exact (h0 _).trans (h0 _).symm

/-- The differential of a coordinate vector is a row of its matrix. -/
theorem differentialA_single (r : W.Res) :
    differentialA W (Pi.single r 1) = W.differential r :=
  funext fun s => by simp [differentialA_apply, Pi.single_apply, Finset.sum_ite_eq']

/-- Linear maps of coefficient vectors agree if they do on coordinate vectors. -/
theorem eq_of_single {F : Type*} [AddCommGroup F] [Module ℝ F] {f g : (W.Res → ℝ) →ₗ[ℝ] F}
    (h : ∀ r, f (Pi.single r 1) = g (Pi.single r 1)) (v : W.Res → ℝ) : f v = g v := by
  rw [pi_eq_sum_univ' v]
  simp only [map_sum, map_smul, h]

/-- **The forms of the `A`-fields are a chain map.** -/
theorem familyDeriv_formA (v : W.Res → ℝ) :
    familyDeriv P.isClopen_aPart (LinearMap.pi (formA W) v) =
      LinearMap.pi (formA W) (differentialA W v) := by
  refine eq_of_single W (f := familyDeriv P.isClopen_aPart ∘ₗ LinearMap.pi (formA W))
    (g := LinearMap.pi (formA W) ∘ₗ differentialA W) (fun r => funext fun q => ?_) v
  simp only [LinearMap.comp_apply, LinearMap.pi_apply, differentialA_single]
  cases q with
  | zero => exact (formA_eq_zero_of_ne W (by omega) (isHomogeneous_differential W r)).symm
  | succ q =>
    refine Subtype.ext ?_
    show relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart q
      (formA W q (Pi.single r 1)) = _
    by_cases h : W.deg r = q
    · subst h
      rw [extDeriv_formA W _ _ (isHomogeneous_single (W := W) (r := r) rfl), differentialA_single]
    · rw [formA_eq_zero_of_ne W h (isHomogeneous_single (W := W) (r := r) rfl), map_zero,
        formA_eq_zero_of_ne W (by omega) (isHomogeneous_differential W r)]
      rfl

/-- The part of the boundary of the `B`-fields is open and closed. -/
theorem isClopen_bPart_boundary (P : PolarisedManifold n) : IsClopen P.bPart :=
  P.isClopen_aPart.compl

/-- The differential of the dual forms, on coefficients. -/
def differentialBSigned : (W.Res → ℝ) →ₗ[ℝ] W.Res → ℝ :=
  LinearMap.pi fun r => (-1 : ℝ) ^ (n + 1 + W.deg r) • LinearMap.proj r ∘ₗ differentialB W

theorem differentialBSigned_apply (b : W.Res → ℝ) (r : W.Res) :
    differentialBSigned W b r = (-1 : ℝ) ^ (n + 1 + W.deg r) * differentialB W b r := by
  simp [differentialBSigned]

/-- It squares to zero. -/
theorem differentialBSigned_differentialBSigned (b : W.Res → ℝ) :
    differentialBSigned W (differentialBSigned W b) = 0 := by
  funext q
  rw [differentialBSigned_apply, differentialB_apply]
  refine mul_eq_zero_of_right _ ?_
  simp only [differentialBSigned_apply, differentialB_apply, Finset.mul_sum]
  have h : ∀ r s, W.differential q r * ((-1) ^ (n + 1 + W.deg r) * (W.differential r s * b s)) =
      (-1) ^ (n + 1 + (W.deg q + 1)) * b s * (W.differential q r * W.differential r s) :=
    fun r s => by
      by_cases hr : W.deg r = W.deg q + 1
      · rw [hr]; ring
      · rw [W.differential_eq_zero q r hr]; ring
  simp only [h]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, differential_comp, mul_zero, Finset.sum_const_zero]

/-- **The forms of the `B`-fields are a chain map.** -/
theorem familyDeriv_formB (v : W.Res → ℝ) :
    familyDeriv (isClopen_bPart_boundary P) (LinearMap.pi (formB W) v) =
      LinearMap.pi (formB W) (differentialBSigned W v) := by
  refine eq_of_single W (f := familyDeriv (isClopen_bPart_boundary P) ∘ₗ LinearMap.pi (formB W))
    (g := LinearMap.pi (formB W) ∘ₗ differentialBSigned W) (fun s => funext fun q => ?_) v
  simp only [LinearMap.comp_apply, LinearMap.pi_apply]
  have hs := W.deg_le s
  have hzero : ∀ q', n + 1 - W.deg s + 1 ≠ q' →
      formB W q' (differentialBSigned W (Pi.single s 1)) = 0 := fun q' hq =>
    relativeForms_ext fun x w => (formB_apply W q' _ x w).trans <| Finset.sum_eq_zero fun r _ => by
      by_cases hr : n + 1 - W.deg r = q'
      · have hD : W.differential r s = 0 := W.differential_eq_zero r s (by omega)
        simp [differentialBSigned_apply, differentialB_apply, Pi.single_apply, hD]
      · exact mul_eq_zero_of_right _ (wedgeValue_singleton_of_ne hr _ w)
  cases q with
  | zero => exact (hzero 0 (by omega)).symm
  | succ q =>
    refine Subtype.ext ?_
    show relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart q
      (formB W q (Pi.single s 1)) = _
    rw [formB_single]
    by_cases h : n + 1 - W.deg s = q
    · subst h
      refine funext fun x => ContinuousAlternatingMap.ext fun w => ?_
      rw [chiDualTerm, dif_pos rfl]
      refine (W.extDeriv_chiDual s x w).trans ?_
      refine Eq.trans ?_ (formB_apply W _ _ x w).symm
      refine Finset.sum_congr rfl fun r _ => ?_
      simp [differentialBSigned_apply, differentialB_apply, Pi.single_apply]
    · rw [chiDualTerm, dif_neg h, map_zero, hzero (q + 1) (by omega)]
      rfl

end QuantisationTheory.BVBFV

end
