import Canon.Other.Proofs.Lemmas.Manifold.SpecialUnitaryExp
import Mathlib.Algebra.Lie.TraceForm
import Mathlib.LinearAlgebra.Trace

/-!
# The Killing form of the traceless skew-Hermitian matrices of size two

It is four times the trace form.
-/

noncomputable section

open Matrix

namespace Canon

attribute [local instance] LieRing.ofAssociativeRing

/-- The element `∑ aᵢ Pᵢ` of `su(2)`, `Pᵢ` the Pauli matrices times `i`. -/
def suElement (a : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![a 2 * Complex.I, a 0 * Complex.I + a 1; a 0 * Complex.I - a 1, -(a 2 * Complex.I)]

theorem suElement_mem (a : Fin 3 → ℝ) : suElement a ∈ skewTraceless 2 := by
  refine mem_skewTraceless.2 ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [suElement, Complex.ext_iff]
  · simp [suElement, Matrix.trace_fin_two]

/-- Coordinates on `su(2)`. -/
def suCoordinates : (Fin 3 → ℝ) ≃ₗ[ℝ] skewTraceless 2 where
  toFun a := ⟨suElement a, suElement_mem a⟩
  map_add' a b := Subtype.ext <| by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [suElement] <;> ring
  map_smul' r a := Subtype.ext <| by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [suElement, Complex.real_smul] <;> ring
  invFun X := ![((X : Matrix (Fin 2) (Fin 2) ℂ) 0 1).im, ((X : Matrix (Fin 2) (Fin 2) ℂ) 0 1).re,
    ((X : Matrix (Fin 2) (Fin 2) ℂ) 0 0).im]
  left_inv a := by
    funext i
    fin_cases i <;> simp [suElement]
  right_inv X := Subtype.ext <| by
    obtain ⟨hs, ht⟩ := mem_skewTraceless.1 X.2
    have h00 := congrFun (congrFun hs 0) 0
    have h10 := congrFun (congrFun hs 1) 0
    rw [Matrix.trace_fin_two] at ht
    simp [Complex.ext_iff] at h00 h10 ht
    ext i j
    fin_cases i <;> fin_cases j <;> simp [suElement, Complex.ext_iff] <;>
      (try constructor) <;> linarith

theorem suCoordinates_coe (a : Fin 3 → ℝ) :
    ((suCoordinates a : skewTraceless 2) : Matrix (Fin 2) (Fin 2) ℂ) = suElement a := rfl

/-- The Killing form of `su(2)` is four times the trace form. -/
theorem killingForm_skewTraceless_two (X : (skewTraceless 2)) : killingForm ℝ
    (skewTraceless 2) X X =
    4 * (Matrix.trace ((X : Matrix (Fin 2) (Fin 2) ℂ) * (X : Matrix (Fin 2) (Fin 2) ℂ))).re := by
  obtain ⟨x, rfl⟩ := suCoordinates.surjective X
  let C : Matrix (Fin 3) (Fin 3) ℝ :=
    !![0, 2 * x 2, -2 * x 1; -2 * x 2, 0, 2 * x 0; 2 * x 1, -2 * x 0, 0]
  have hC : ∀ a, ⁅suCoordinates x, suCoordinates a⁆ = suCoordinates (C *ᵥ a) := fun a ↦
    Subtype.ext <| by
    rw [LieSubalgebra.coe_bracket, Ring.lie_def, suCoordinates_coe, suCoordinates_coe,
      suCoordinates_coe]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [suElement, C, Matrix.mul_apply, Fin.sum_univ_two, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, Complex.ext_iff] <;> (try constructor) <;> ring
  have hT : (LieAlgebra.ad ℝ (skewTraceless 2) (suCoordinates x)) ∘ₗ
    (LieAlgebra.ad ℝ (skewTraceless 2) (suCoordinates x)) =
      suCoordinates.conj (Matrix.toLin' (C * C)) := by
    refine LinearMap.ext fun Y ↦ ?_
    obtain ⟨a, rfl⟩ := suCoordinates.surjective Y
    simp [LieAlgebra.ad_apply, hC, LinearEquiv.conj_apply, Matrix.mulVec_mulVec]
  rw [killingForm_apply_apply, hT, LinearMap.trace_conj', Matrix.trace_toLin'_eq, suCoordinates_coe]
  simp [C, suElement, Matrix.trace_fin_two, Matrix.trace_fin_three, Matrix.mul_apply,
    Fin.sum_univ_three, Fin.sum_univ_two]
  ring

end Canon

end
