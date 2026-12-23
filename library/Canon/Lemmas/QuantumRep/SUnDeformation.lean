/-
Two one-parameter families of irreducible representations in genus two and odd degree.
-/
import Canon.Geometry.Manifold.FlatConnection.SUnModuli
import Canon.Geometry.Manifold.FlatConnection.Toeplitz
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Diagonal deformations of a representation in genus two

The first handle goes to two anticommuting elements of `SU(2)`; one generator of the second
handle moves along the diagonal torus.
-/

noncomputable section

namespace QuantumRep.SUn.Deformation

open FlatConnection Matrix Complex
open scoped Real

/-- The diagonal matrix `diag(i, -i)`. -/
def quatI : specialUnitaryGroup (Fin 2) ℂ :=
  ⟨!![I, 0; 0, -I], by
    rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
    refine ⟨?_, by simp [det_fin_two]⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- The matrix with rows `(0, 1)` and `(-1, 0)`. -/
def quatJ : specialUnitaryGroup (Fin 2) ℂ :=
  ⟨!![0, 1; -1, 0], by
    rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
    refine ⟨?_, by simp [det_fin_two]⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- The diagonal matrix `diag(exp(it), exp(-it))`. -/
def diagonalPhase (t : ℝ) : specialUnitaryGroup (Fin 2) ℂ :=
  ⟨!![exp (t * I), 0; 0, exp (-(t * I))], by
    rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
    refine ⟨?_, by simp [det_fin_two, ← exp_add]⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, ← exp_conj, ← exp_add]⟩

/-- In genus two: `a₁ ↦ diag(i, -i)`, `b₁` to the other quaternion, and the generator number `v`
of the second handle to `diag(exp(it), exp(-it))`, the other one to `1`. -/
def deformationValue (v : Fin 2) (t : ℝ) :
    Option (Fin 2 × Fin 2) → specialUnitaryGroup (Fin 2) ℂ
  | none => (specialUnitaryCentre 2 1).1
  | some (0, 0) => quatI
  | some (0, 1) => quatJ
  | some (1, w) => if w = v then diagonalPhase t else 1

/-- The central element of `SU(2)` in odd degree is `-1`. -/
theorem centre_val : ((specialUnitaryCentre 2 1).1 : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
  show Complex.exp (((2 * π * ((ZMod.val (1 : ZMod 2) : ℕ) : ℝ) / ((2 : ℕ) : ℝ) : ℝ) : ℂ) * I) •
      (1 : Matrix (Fin 2) (Fin 2) ℂ) = -1
  have h1 : ((2 * π * ((ZMod.val (1 : ZMod 2) : ℕ) : ℝ) / ((2 : ℕ) : ℝ) : ℝ) : ℂ) = π := by
    rw [show ZMod.val (1 : ZMod 2) = 1 from rfl]
    push_cast
    ring
  rw [h1, exp_pi_mul_I, neg_smul, one_smul]

/-- The deformations have the relation of the surface with holonomy `-1`. -/
theorem deformationValue_mem (v : Fin 2) (t : ℝ) :
    deformationValue v t ∈ centralHolonomyVariety 2 _ (specialUnitaryCentre 2 1) := by
  refine ⟨fun r hr => ?_, rfl⟩
  rcases hr with rfl | ⟨x, rfl⟩
  · rw [FreeGroup.map.mk, map_mul, map_inv, FreeGroup.lift_apply_of, FreeGroup.lift_mk,
      mul_inv_eq_one]
    have hq : quatI * quatJ * quatI⁻¹ * quatJ⁻¹ = (specialUnitaryCentre 2 1).1 := by
      refine Subtype.ext ?_
      rw [centre_val]
      show !![I, 0; 0, -I] * !![0, 1; -1, 0] * star !![I, 0; 0, -I] *
        star !![(0 : ℂ), 1; -1, 0] = -1
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.star_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    fin_cases v <;>
      simpa [surfaceWord, List.finRange_succ, deformationValue, mul_assoc] using hq
  · have h : deformationValue v t none * deformationValue v t (some x) =
        deformationValue v t (some x) * deformationValue v t none :=
      (Subgroup.mem_center_iff.1 (specialUnitaryCentre 2 1).2 _).symm
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of, h]
    group

/-- The deformations are irreducible. -/
theorem deformationValue_irreducible (v : Fin 2) (t : ℝ) :
    IsIrreducible (deformationValue v t) := by
  refine ⟨two_pos, fun W hW => or_iff_not_imp_left.2 fun hne => ?_⟩
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).1 hne
  have hI := fun u (hu : u ∈ W) => hW (some (0, 0)) u hu
  have hJ := fun u (hu : u ∈ W) => hW (some (0, 1)) u hu
  have h0 : (![w 0, 0] : Fin 2 → ℂ) ∈ W := by
    have e : (![w 0, 0] : Fin 2 → ℂ) = (1 / 2 : ℂ) • (w - I • ((quatI : Matrix _ _ ℂ) *ᵥ w)) := by
      ext i
      fin_cases i <;> simp [quatI, Matrix.vecHead, Matrix.vecTail, ← mul_assoc]
      ring
    exact e ▸ W.smul_mem _ (W.sub_mem hw (W.smul_mem _ (hI w hw)))
  have h1 : (![0, w 1] : Fin 2 → ℂ) ∈ W := by
    have e : (![0, w 1] : Fin 2 → ℂ) = w - ![w 0, 0] := by
      ext i
      fin_cases i <;> simp
    exact e ▸ W.sub_mem hw h0
  obtain ⟨he0, he1⟩ : (![1, 0] : Fin 2 → ℂ) ∈ W ∧ (![0, 1] : Fin 2 → ℂ) ∈ W := by
    by_cases hz : w 0 = 0
    · have hz1 : w 1 ≠ 0 := fun hz1 => hw0 (funext fun i => by fin_cases i <;> assumption)
      have he1 : (![0, 1] : Fin 2 → ℂ) ∈ W := by
        simpa [hz1] using W.smul_mem (w 1)⁻¹ h1
      refine ⟨?_, he1⟩
      have e : (quatJ : Matrix _ _ ℂ) *ᵥ ![0, 1] = ![1, 0] := by
        ext i
        fin_cases i <;> simp [quatJ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      exact e ▸ hJ _ he1
    · have he0 : (![1, 0] : Fin 2 → ℂ) ∈ W := by
        simpa [hz] using W.smul_mem (w 0)⁻¹ h0
      refine ⟨he0, ?_⟩
      have e : (quatJ : Matrix _ _ ℂ) *ᵥ ![1, 0] = -![0, 1] := by
        ext i
        fin_cases i <;> simp [quatJ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      exact neg_mem_iff.1 (e ▸ hJ _ he0)
  refine eq_top_iff.2 fun u _ => ?_
  have e : u = u 0 • ![1, 0] + u 1 • ![0, 1] := by
    ext i
    fin_cases i <;> simp
  exact e ▸ W.add_mem (W.smul_mem _ he0) (W.smul_mem _ he1)

end QuantumRep.SUn.Deformation

end
