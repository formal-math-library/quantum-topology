import Canon.Other.Proofs.CharacterVariety.Representation
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Pairs in normal form

If the value of a representation at `μ` has the eigenvalue `m` and the traces of `μ` and `g₀`
make two numbers `c` and `δ` non-zero, there is a basis in which `μ` goes to `!![m, 1; 0, m⁻¹]`
and `g₀` to a matrix with vanishing first entry; the entries of every value are then rational in
`m` and in traces.

## Main results

* `Canon.CharacterVariety.entries_of_normalForm`: the entries by traces.
* `Canon.CharacterVariety.exists_conj_normalForm`: the existence of the normal form.
-/

noncomputable section

open Matrix
open scoped MatrixGroups

namespace Canon.CharacterVariety

variable {G : Type*} [Group G] {μ g₀ : G} {τ : G →* SL(2, ℂ)} {m c d : ℂ}

/-- In normal form the traces of `μ`, `g₀`, their product and its product with a further element
determine the entries of the further element. -/
theorem entries_of_normalForm (hm : m ≠ 0) (hc : c ≠ 0) (hμ : (τ μ).1 = !![m, 1; 0, m⁻¹])
    (hg₀ : (τ g₀).1 = !![0, -c⁻¹; c, d]) (g : G) :
    (c ^ 2 - (m - m⁻¹) * c * d + (m - m⁻¹) ^ 2) * (τ g).1 0 0 =
        c * (τ (μ * g₀ * g)).1.trace - c * (τ (g₀ * g)).1.trace * m⁻¹ -
          ((τ (μ * g)).1.trace - (τ g).1.trace * m⁻¹) * (c * d - (m - m⁻¹)) ∧
      (τ g).1 1 0 =
        (τ (μ * g)).1.trace - (τ g).1.trace * m⁻¹ - (m - m⁻¹) * (τ g).1 0 0 ∧
      (τ g).1 1 1 = (τ g).1.trace - (τ g).1 0 0 ∧
      c * (τ g).1 0 1 = (τ (g₀ * g)).1.trace + (τ g).1 1 0 * c⁻¹ - (τ g).1 1 1 * d := by
  have h2 : (τ (μ * g)).1.trace = m * (τ g).1 0 0 + (τ g).1 1 0 + m⁻¹ * (τ g).1 1 1 := by
    rw [map_mul, SpecialLinearGroup.coe_mul, hμ, trace_fin_two]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h3 : (τ (g₀ * g)).1.trace =
      -c⁻¹ * (τ g).1 1 0 + c * (τ g).1 0 1 + d * (τ g).1 1 1 := by
    rw [map_mul, SpecialLinearGroup.coe_mul, hg₀, trace_fin_two]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have h4 : (τ (μ * g₀ * g)).1.trace = c * (τ g).1 0 0 + (d - m * c⁻¹) * (τ g).1 1 0 +
      m⁻¹ * c * (τ g).1 0 1 + m⁻¹ * d * (τ g).1 1 1 := by
    rw [map_mul, map_mul, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, hμ, hg₀,
      trace_fin_two]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring
  rw [trace_fin_two (τ g).1, h2, h3, h4]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals first | ring1 | (field_simp; ring)

/-- Two representations in the same normal form with the same character are equal. -/
theorem eq_of_normalForm {τ' : G →* SL(2, ℂ)} (hm : m ≠ 0) (hc : c ≠ 0)
    (hδ : c ^ 2 - (m - m⁻¹) * c * d + (m - m⁻¹) ^ 2 ≠ 0) (hμ : (τ μ).1 = !![m, 1; 0, m⁻¹])
    (hg₀ : (τ g₀).1 = !![0, -c⁻¹; c, d]) (hμ' : (τ' μ).1 = !![m, 1; 0, m⁻¹])
    (hg₀' : (τ' g₀).1 = !![0, -c⁻¹; c, d]) (h : ∀ g, (τ g).1.trace = (τ' g).1.trace) :
    τ = τ' := by
  ext g i j
  obtain ⟨e00, e10, e11, e01⟩ := entries_of_normalForm hm hc hμ hg₀ g
  obtain ⟨f00, f10, f11, f01⟩ := entries_of_normalForm hm hc hμ' hg₀' g
  simp only [h] at e00 e10 e11 e01
  have z : (τ g).1 0 0 = (τ' g).1 0 0 := mul_left_cancel₀ hδ (e00.trans f00.symm)
  have y : (τ g).1 1 0 = (τ' g).1 1 0 := by rw [e10, f10, z]
  have v : (τ g).1 1 1 = (τ' g).1 1 1 := by rw [e11, f11, z]
  have w : (τ g).1 0 1 = (τ' g).1 0 1 :=
    mul_left_cancel₀ hc (by rw [e01, f01, y, v])
  fin_cases i <;> fin_cases j <;> assumption

/-- A pair in normal form is irreducible. -/
theorem isIrreducible_of_normalForm (hc : c ≠ 0)
    (hδ : c ^ 2 - (m - m⁻¹) * c * d + (m - m⁻¹) ^ 2 ≠ 0) (hμ : (τ μ).1 = !![m, 1; 0, m⁻¹])
    (hg₀ : (τ g₀).1 = !![0, -c⁻¹; c, d]) : IsIrreducible τ := by
  rintro ⟨v, hv, h⟩
  obtain ⟨a, ha⟩ := h μ
  obtain ⟨b, hb⟩ := h g₀
  rw [hμ] at ha
  rw [hg₀] at hb
  have a0 : m * v 0 + v 1 = a * v 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun ha 0
  have a1 : m⁻¹ * v 1 = a * v 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun ha 1
  have b0 : -c⁻¹ * v 1 = b * v 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hb 0
  have b1 : c * v 0 + d * v 1 = b * v 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hb 1
  rcases eq_or_ne (v 1) 0 with h1 | h1
  · refine hv (funext (Fin.forall_fin_two.2 ⟨?_, h1⟩))
    simpa [h1, hc] using b1
  · obtain rfl : a = m⁻¹ := (mul_right_cancel₀ h1 a1).symm
    have hv1 : v 1 = -(m - m⁻¹) * v 0 := by linear_combination a0
    have hbc : v 0 * (b * c - (m - m⁻¹)) = 0 := by
      linear_combination -c * b0 - hv1 - v 1 * mul_inv_cancel₀ hc
    have hv0 : v 0 ≠ 0 := fun h => h1 (by rw [hv1, h, mul_zero])
    obtain hb' := (mul_eq_zero.1 hbc).resolve_left hv0
    refine hδ ((mul_eq_zero.1 ?_).resolve_left hv0)
    linear_combination c * b1 - (c * d - c * b) * hv1 - v 0 * (m - m⁻¹) * hb'

/-- An eigenvector of the value at `μ` extends to the basis of the normal form. -/
theorem exists_conj_normalForm (σ : G →* SL(2, ℂ)) {v : Fin 2 → ℂ} (hv : v ≠ 0) (hm : m ≠ 0)
    (hσ : (σ μ).1 *ᵥ v = m • v)
    (hc : c = (σ (μ * g₀)).1.trace - (σ g₀).1.trace * m⁻¹) (hc0 : c ≠ 0)
    (hd : d = (σ g₀).1.trace)
    (hδ : c ^ 2 - (m - m⁻¹) * c * d + (m - m⁻¹) ^ 2 ≠ 0) :
    ∃ A : SL(2, ℂ), (∃ s : ℂ, A.1 *ᵥ ![1, 0] = s • v) ∧
      (A⁻¹ * σ μ * A).1 = !![m, 1; 0, m⁻¹] ∧ (A⁻¹ * σ g₀ * A).1 = !![0, -c⁻¹; c, d] := by
  obtain ⟨A', s', hA'⟩ : ∃ A' : SL(2, ℂ), ∃ s : ℂ, A'.1 *ᵥ ![1, 0] = s • v := by
    rcases eq_or_ne (v 0) 0 with h | h
    · have h' : v 1 ≠ 0 := fun h' => hv (funext (Fin.forall_fin_two.2 ⟨h, h'⟩))
      exact ⟨⟨!![0, -(v 1)⁻¹; v 1, 0], by simp [det_fin_two_of, h']⟩, 1, by
        ext i; fin_cases i <;> simp [h]⟩
    · exact ⟨⟨!![v 0, 0; v 1, (v 0)⁻¹], by simp [det_fin_two_of, h]⟩, 1, by
        ext i; fin_cases i <;> simp⟩
  set X := A'⁻¹ * σ μ * A' with hXdef
  set Y := A'⁻¹ * σ g₀ * A' with hYdef
  have hX : X.1 *ᵥ ![1, 0] = m • ![1, 0] := by
    rw [hXdef, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, ← mulVec_mulVec,
      ← mulVec_mulVec, hA', mulVec_smul, hσ, smul_comm, ← hA', mulVec_smul, mulVec_mulVec,
      ← SpecialLinearGroup.coe_mul, inv_mul_cancel]
    simp
  have hX00 : X.1 0 0 = m := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hX 0
  have hX10 : X.1 1 0 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hX 1
  have hX11 : X.1 1 1 = m⁻¹ := by
    have h := X.2
    rw [det_fin_two, hX00, hX10, mul_zero, sub_zero] at h
    exact eq_inv_of_mul_eq_one_right h
  have htr : ∀ Z : SL(2, ℂ), (A'⁻¹ * Z * A').1.trace = Z.1.trace := fun Z => by
    rw [SpecialLinearGroup.coe_mul, trace_mul_comm, ← SpecialLinearGroup.coe_mul,
      mul_inv_cancel_left]
  have hYd : Y.1 0 0 + Y.1 1 1 = d := by rw [hd, ← htr, ← trace_fin_two]
  have hXY : c = X.1 0 1 * Y.1 1 0 + (m - m⁻¹) * Y.1 0 0 := by
    have h : (σ (μ * g₀)).1.trace = (X * Y).1.trace := by
      rw [map_mul, ← htr, hXdef, hYdef]
      congr 2
      simp [mul_assoc]
      rfl
    rw [hc, h, ← hd, ← hYd, SpecialLinearGroup.coe_mul, trace_fin_two]
    simp [Matrix.mul_apply, Fin.sum_univ_two, hX00, hX10, hX11]
    ring
  have hY := Y.2
  rw [det_fin_two] at hY
  have hY10 : Y.1 1 0 ≠ 0 := fun h => hδ (by
    rw [hXY, ← hYd, h]; rw [h] at hY; linear_combination -(m - m⁻¹) ^ 2 * hY)
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (c / Y.1 1 0) two_pos
  have ht' : t ^ 2 * Y.1 1 0 = c := by rw [ht]; field_simp
  obtain ⟨B, hB⟩ : ∃ B : SL(2, ℂ), B.1 = !![t, t * Y.1 0 0 / c; 0, t * Y.1 1 0 / c] :=
    ⟨⟨_, by rw [det_fin_two_of]; field_simp; linear_combination ht'⟩, rfl⟩
  refine ⟨A' * B, ⟨s' * t, ?_⟩, ?_, ?_⟩
  · rw [SpecialLinearGroup.coe_mul, ← mulVec_mulVec, mul_comm s', mul_smul, ← hA', ← mulVec_smul]
    congr 1
    ext i; fin_cases i <;> simp [hB]
  all_goals
    rw [_root_.mul_inv_rev]
  · rw [show B⁻¹ * A'⁻¹ * σ μ * (A' * B) = B⁻¹ * X * B by simp only [hXdef, mul_assoc]]
    clear_value X Y
    simp only [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, hB, adjugate_fin_two_of]
    rw [eta_fin_two X.1, hX00, hX10, hX11, mul_fin_two, mul_fin_two]
    have hk : m * (m * Y.1 0 0 + X.1 0 1 * Y.1 1 0) - Y.1 0 0 = c * m := by
      linear_combination -m * hXY + Y.1 0 0 * mul_inv_cancel₀ hm
    congr <;> field_simp <;>
      first | linear_combination t ^ 2 * Y.1 1 0 * hk + c * m * ht' | grind
  · rw [show B⁻¹ * A'⁻¹ * σ g₀ * (A' * B) = B⁻¹ * Y * B by simp only [hYdef, mul_assoc]]
    clear_value X Y
    simp only [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv]
    rw [eta_fin_two Y.1, hB, adjugate_fin_two_of, mul_fin_two, mul_fin_two]
    congr <;> field_simp <;> grind

end Canon.CharacterVariety
