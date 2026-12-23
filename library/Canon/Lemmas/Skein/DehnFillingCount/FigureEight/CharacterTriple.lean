/-
Three characters of the figure-eight group over one trace of the meridian.
-/
import Canon.Lemmas.Skein.DehnFillingCount.FigureEight.Representations
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Three characters over a trace of the meridian

Over a general eigenvalue `m` of the meridian `a` the figure-eight group has three characters: the
abelian one and the two at the roots of Riley's relation. The determinant of their values at `1`,
at the longitude and at the product of `a` with the longitude is, up to sign, `x ^ 3 (x ^ 2 - 4)`
times the Vandermonde determinant of their values at `a b⁻¹`, `x = m + m⁻¹`.

## Main results

* `Skein.FigureEightFilling.exists_character_triple`
-/

open Matrix

namespace Skein

namespace FigureEightFilling

open FigureEightPresentation

/-- A pair with the figure-eight relation is the image of `a` and `b`, and its longitude word
that of the longitude. -/
theorem Related.exists_hom {G : Type*} [Group G] {A B : G} (hr : Related A B) :
    ∃ r : Grp →* G, r a = A ∧ r b = B ∧ r longitude = longitudeWord A B := by
  refine ⟨FigureEightPresentation.lift A B hr, lift_a A B hr, lift_b A B hr, ?_⟩
  simp [longitude, longitudeWord, lift_a A B hr, lift_b A B hr]

/-- The character of the diagonal representation at the meridian, at `a b⁻¹`, at the longitude and
at the products of `a` with it. -/
theorem exists_character_abelian {m n : ℂ} (h : m * n = 1) :
    ∃ r : Grp →* SpecialLinearGroup (Fin 2) ℂ,
      (r a : Matrix (Fin 2) (Fin 2) ℂ).trace = m + n ∧
      (r (a * b⁻¹) : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 ∧
      (r longitude : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 ∧
      (r (a * longitude) : Matrix (Fin 2) (Fin 2) ℂ).trace = m + n ∧
      (r (a * longitude⁻¹) : Matrix (Fin 2) (Fin 2) ℂ).trace = m + n := by
  obtain ⟨r, hra, hrb, hrl⟩ :=
    Related.exists_hom (A := upperMatrix m n 0 h) (B := upperMatrix m n 0 h) (by simp [Related])
  rw [longitudeWord_self] at hrl
  exact ⟨r, by rw [hra, trace_upperMatrix], by simp [hra, hrb], by simp [hrl],
    by rw [map_mul, hrl, mul_one, hra, trace_upperMatrix],
    by rw [map_mul, map_inv, hrl, inv_one, mul_one, hra, trace_upperMatrix]⟩

/-- The character at a root `t` of Riley's relation at the meridian, at `a b⁻¹`, at the longitude
and at the products of `a` with it. -/
theorem exists_character_riley {m n t : ℂ} (h : m * n = 1) (ht : rileyRel m n t = 0) :
    ∃ r : Grp →* SpecialLinearGroup (Fin 2) ℂ,
      (r a : Matrix (Fin 2) (Fin 2) ℂ).trace = m + n ∧
      (r (a * b⁻¹) : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 - t ∧
      (r longitude : Matrix (Fin 2) (Fin 2) ℂ).trace =
        longitudeEntry m n t + longitudeEntry n m t ∧
      (r (a * longitude) : Matrix (Fin 2) (Fin 2) ℂ).trace =
        m * longitudeEntry m n t + n * longitudeEntry n m t ∧
      (r (a * longitude⁻¹) : Matrix (Fin 2) (Fin 2) ℂ).trace =
        m * longitudeEntry n m t + n * longitudeEntry m n t := by
  have ht' : rileyRel m n (1 * t) = 0 := by rwa [one_mul]
  obtain ⟨h10, h00⟩ := longitudeWord_apply h ht'
  rw [one_mul] at h00
  obtain ⟨r, hra, hrb, hrl⟩ := (related_of_rileyRel_eq_zero h ht').exists_hom
  set Z := longitudeWord (upperMatrix m n 1 h) (lowerMatrix m n t h)
  have h11 : (Z : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = longitudeEntry n m t := by
    have hdet := Z.2
    rw [Matrix.det_fin_two, h10, mul_zero, sub_zero, h00] at hdet
    have he := longitudeEntry_mul_swap_eq_one h ht
    exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one he) (hdet.trans he.symm)
  refine ⟨r, by rw [hra, trace_upperMatrix], ?_, ?_, ?_, ?_⟩
  · simp only [map_mul, map_inv, hra, hrb, SpecialLinearGroup.coe_mul,
      SpecialLinearGroup.coe_inv, coe_upperMatrix, coe_lowerMatrix, adjugate_fin_two_of,
      mul_fin_two, trace_fin_two_of]
    linear_combination 2 * h
  · rw [hrl, trace_fin_two, h00, h11]
  · rw [map_mul, hrl, hra, SpecialLinearGroup.coe_mul, trace_fin_two, mul_apply, mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_two, h10, h00, h11]
    simp [coe_upperMatrix]
  · rw [map_mul, map_inv, hrl, hra, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv,
      adjugate_fin_two, trace_fin_two, mul_apply, mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [h10, h00, h11, coe_upperMatrix]

/-- **Three characters over one trace of the meridian.** -/
theorem exists_character_triple {c : Grp} (hc : c = longitude ∨ c = longitude⁻¹) {m n : ℂ}
    (h : m * n = 1) (h₁ : m ^ 2 + n ^ 2 ≠ 3) (h₂ : m ^ 2 + n ^ 2 ≠ -1) :
    ∃ r : Fin 3 → Grp →* SpecialLinearGroup (Fin 2) ℂ,
      (∀ k, (r k a : Matrix (Fin 2) (Fin 2) ℂ).trace = m + n) ∧
      (Matrix.of fun (i k : Fin 3) =>
        (r k (a * b⁻¹) : Matrix (Fin 2) (Fin 2) ℂ).trace ^ (i : ℕ)).det ≠ 0 ∧
      (Matrix.of fun (i k : Fin 3) => ![1, (r k longitude : Matrix (Fin 2) (Fin 2) ℂ).trace,
          (r k (a * c) : Matrix (Fin 2) (Fin 2) ℂ).trace] i).det ^ 2 =
        ((m + n) ^ 3 * ((m + n) ^ 2 - 4)) ^ 2 *
          (Matrix.of fun (i k : Fin 3) =>
            (r k (a * b⁻¹) : Matrix (Fin 2) (Fin 2) ℂ).trace ^ (i : ℕ)).det ^ 2 := by
  set u := m ^ 2 + n ^ 2 with hu
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((u - 3) * (u + 1)) two_pos
  have hs0 : s ≠ 0 := fun e => by
    subst e
    rcases mul_eq_zero.1 ((zero_pow two_ne_zero).symm.trans hs).symm with e | e
    · exact h₁ (by linear_combination e)
    · exact h₂ (by linear_combination e)
  set t₁ := (3 - u + s) / 2 with ht₁
  set t₂ := (3 - u - s) / 2 with ht₂
  have hsum : t₁ + t₂ = 3 - u := by rw [ht₁, ht₂]; ring
  have hprod : t₁ * t₂ = 3 - u := by rw [ht₁, ht₂]; linear_combination (-1 / 4) * hs
  have hne : t₁ - t₂ ≠ 0 := by rwa [ht₁, ht₂, show (3 - u + s) / 2 - (3 - u - s) / 2 = s by ring]
  have hr₁ : rileyRel m n t₁ = 0 := by
    unfold rileyRel; rw [← hu]; linear_combination t₁ * hsum - hprod
  have hr₂ : rileyRel m n t₂ = 0 := by
    unfold rileyRel; rw [← hu]; linear_combination t₂ * hsum - hprod
  obtain ⟨r₀, a₀, y₀, l₀, p₀, q₀⟩ := exists_character_abelian h
  obtain ⟨r₁, a₁, y₁, l₁, p₁, q₁⟩ := exists_character_riley h hr₁
  obtain ⟨r₂, a₂, y₂, l₂, p₂, q₂⟩ := exists_character_riley h hr₂
  have hV : (Matrix.of fun (i k : Fin 3) =>
      (![r₀, r₁, r₂] k (a * b⁻¹) : Matrix (Fin 2) (Fin 2) ℂ).trace ^ (i : ℕ)).det =
        (3 - u) * (t₁ - t₂) := by
    rw [det_fin_three]
    simp only [of_apply, cons_val_zero, cons_val_one, cons_val, y₀, y₁, y₂, Fin.val_zero,
      Fin.val_one, Fin.val_two]
    linear_combination (t₁ - t₂) * hprod
  refine ⟨![r₀, r₁, r₂], fun k => by fin_cases k <;> simp [a₀, a₁, a₂], ?_, ?_⟩
  · rw [hV]
    exact mul_ne_zero (fun e => h₁ (by linear_combination -e)) hne
  · have hf : ∀ t : ℂ, longitudeEntry m n t + longitudeEntry n m t - 2 =
        (u - 3) * (m + n) ^ 2 := fun t => by
      rw [longitudeEntry_add_swap m n t h, ← hu]
      linear_combination (-2 * (u - 3)) * h + (u - 3) * hu
    have he : ∀ t t' : ℂ, longitudeEntry m n t - longitudeEntry m n t' =
        (n ^ 2 - m ^ 2) * (t - t') := fun t t' => by unfold longitudeEntry; ring
    have he' : ∀ t t' : ℂ, longitudeEntry n m t - longitudeEntry n m t' =
        (m ^ 2 - n ^ 2) * (t - t') := fun t t' => by unfold longitudeEntry; ring
    have hf2 : longitudeEntry m n t₂ + longitudeEntry n m t₂ =
        longitudeEntry m n t₁ + longitudeEntry n m t₁ := by
      linear_combination hf t₂ - hf t₁
    have key : ((u - 3) * (m + n) ^ 2 * ((m - n) * (n ^ 2 - m ^ 2) * (t₁ - t₂))) ^ 2 =
        ((m + n) ^ 3 * ((m + n) ^ 2 - 4)) ^ 2 * ((3 - u) * (t₁ - t₂)) ^ 2 := by
      rw [show (m + n) ^ 2 - 4 = (m - n) ^ 2 by linear_combination 4 * h]
      ring
    rw [hV, ← key]
    rcases hc with rfl | rfl <;> rw [det_fin_three] <;> simp only [of_apply, cons_val_zero,
      cons_val_one, cons_val, l₀, l₁, l₂, p₀, p₁, p₂, q₀, q₁, q₂]
    · rw [← neg_sq]
      congr 1
      linear_combination
        -((m * longitudeEntry m n t₂ + n * longitudeEntry n m t₂ -
          m * longitudeEntry m n t₁ - n * longitudeEntry n m t₁) * hf t₁ +
        (u - 3) * (m + n) ^ 2 * (m * he t₂ t₁ + n * he' t₂ t₁) +
        (m + n - (m * longitudeEntry m n t₁ + n * longitudeEntry n m t₁)) * hf2)
    · congr 1
      linear_combination
        (m * longitudeEntry n m t₂ + n * longitudeEntry m n t₂ -
          m * longitudeEntry n m t₁ - n * longitudeEntry m n t₁) * hf t₁ +
        (u - 3) * (m + n) ^ 2 * (m * he' t₂ t₁ + n * he t₂ t₁) +
        (m + n - (m * longitudeEntry n m t₁ + n * longitudeEntry m n t₁)) * hf2

end FigureEightFilling

end Skein
