import Canon.Lemmas.QuantumAffine.FundamentalModule
import Canon.Lemmas.QuantumAffine.KirillovReshetikhin.KeyLemma
import Canon.Lemmas.QuantumAffine.ScreeningImage
import Canon.Lemmas.QuantumGroup.QuantumAffine.LoweringSimple

/-!
# Kirillov–Reshetikhin modules

They exist for all parameters, and their q-characters are string characters.
-/

open AddMonoidAlgebra

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine LoweringWord

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- The q-character of a Kirillov–Reshetikhin module is a string character. -/
theorem isStringCharacter_qCharacter (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q) {i : I} {k : ℕ}
    {a : ℂˣ} {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (QuantumAffine C q) V]
    [IsScalarTower ℂ (QuantumAffine C q) V] (hV : IsKirillovReshetikhin C q V i k a) :
    IsStringCharacter C q i k a (qCharacter C q V) := by
  have : FiniteDimensional ℂ V := hV.1
  refine ⟨screeningOperator_qCharacter C hC hq hV.2.1, mem_supported'.mpr fun m hm => ?_⟩
  obtain ⟨h1, h2⟩ := qCharacter_kirillovReshetikhin hC hq hV
  rw [coeff_sub, Finsupp.sub_apply, coeff_single, sub_eq_zero]
  rcases eq_or_ne m (stringExponent (qPow C q i) i k a) with rfl | hne
  · rw [h1, Finsupp.single_eq_same]
  · rw [Finsupp.single_eq_of_ne hne]
    by_contra h
    obtain ⟨hk, y, hy, he⟩ := h2 m h hne
    exact hm ⟨_, ⟨hk, rfl⟩, y, hy, he⟩

/-- Kirillov–Reshetikhin modules exist. -/
theorem exists_isKirillovReshetikhin (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I) (m : ℕ) (a : ℂˣ) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : Module (QuantumAffine C q) V)
      (_ : IsScalarTower ℂ (QuantumAffine C q) V), IsKirillovReshetikhin C q V i m a := by
  obtain ⟨V, _, _, _, _, hf, hs, h1, v, hv⟩ := exists_simple_typeOne_of_points.{0} (C := C) hC hq
    (N := fun j => if j = i then m else 0)
    (fun j t => ((a * qPow C q i ^ (2 * (t : ℕ)) * qPow C q j : ℂˣ) : ℂ)) fun j t => Units.ne_zero _
  refine ⟨V, inferInstance, inferInstance, inferInstance, inferInstance, hf, h1, hs, v, ?_⟩
  convert hv using 1
  funext j
  rcases eq_or_ne j i with rfl | hj
  · rw [if_pos rfl, krPolynomial, pointPolynomial, Fin.prod_univ_eq_prod_range
      (fun t => (1 : Polynomial ℂ) - Polynomial.C
        (((a * qPow C q j ^ (2 * t) * qPow C q j : ℂˣ) : ℂ) / (qPow C q j : ℂ)) * Polynomial.X),
      if_pos rfl]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [Units.val_mul _ (qPow C q j), mul_div_cancel_right₀ _ (qPow C q j).ne_zero]
  · have h0 : (if j = i then m else 0) = 0 := if_neg hj
    have : IsEmpty (Fin (if j = i then m else 0)) := by rw [h0]; infer_instance
    rw [if_neg hj, pointPolynomial, Finset.univ_eq_empty, Finset.prod_empty]

end QuantumGroup.QuantumAffine
