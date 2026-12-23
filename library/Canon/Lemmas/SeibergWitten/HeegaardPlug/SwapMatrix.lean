/-
Rotations which lead to the exchange of two handles.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.UnitInterval

/-!
# The exchange of two indices

Two indices are exchanged by a matrix with determinant one, so with one sign. Rotations in the plane
of the two indices lead to it from the identity.

## Main definition

* `SeibergWitten.HeegaardPlug.swapMatrix i h`: the exchange of `i` and `h`.

## Main result

* `SeibergWitten.HeegaardPlug.exists_continuous_swapMatrix`: **the rotations.**
-/

open Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {ι : Type*} [DecidableEq ι]

/-- **The exchange of two indices**: a signed permutation with determinant one. -/
def swapMatrix (i h : ι) : Matrix ι ι ℝ := fun k l =>
  if i = h then (if k = l then 1 else 0)
  else if k = h ∧ l = i then 1 else if k = i ∧ l = h then -1
  else if k = l ∧ k ≠ i ∧ k ≠ h then 1 else 0

/-- The rotation with the cosine `c` and the sine `s` in the plane of the indices `i` and `h`. -/
private def planeRotation (i h : ι) (c s : ℝ) : Matrix ι ι ℝ :=
  1 + (c - 1) • (.single i i 1 + .single h h 1) + s • (.single h i 1 - .single i h 1)

private theorem planeRotation_apply (i h : ι) (c s : ℝ) (k l : ι) : planeRotation i h c s k l =
    (if k = l then 1 else 0) + (c - 1) * ((if i = k ∧ i = l then 1 else 0) +
      (if h = k ∧ h = l then 1 else 0)) + s * ((if h = k ∧ i = l then 1 else 0) -
        (if i = k ∧ h = l then 1 else 0)) := by
  simp only [planeRotation, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, single_apply,
    one_apply, smul_eq_mul]

private theorem planeRotation_mul [Fintype ι] {i h : ι} (hih : i ≠ h) {c s : ℝ}
    (hcs : c ^ 2 + s ^ 2 = 1) : planeRotation i h c s * planeRotation i h c (-s) = 1 := by
  obtain ⟨P, hP⟩ : ∃ P : Matrix ι ι ℝ, P = .single i i 1 + .single h h 1 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : Matrix ι ι ℝ, A = .single h i 1 - .single i h 1 := ⟨_, rfl⟩
  have hPP : P * P = P := by simp [hP, mul_add, add_mul, hih, hih.symm]
  have hAA : A * A = -P := by
    simp only [hA, hP, mul_sub, sub_mul]
    simp [hih, hih.symm]
    abel
  have hPA : P * A = A := by
    simp only [hA, hP, mul_sub, add_mul]
    simp [hih, hih.symm]
  have hAP : A * P = A := by
    simp only [hA, hP, mul_add, sub_mul]
    simp [hih, hih.symm, sub_eq_add_neg]
  rw [planeRotation, planeRotation, ← hP, ← hA]
  calc _ = 1 + (c ^ 2 + s ^ 2 - 1) • P := by
        simp only [mul_add, add_mul, mul_one, one_mul, smul_mul_smul_comm, mul_smul, hPP, hAA, hPA,
          hAP]
        module
    _ = 1 := by rw [hcs, sub_self, zero_smul, add_zero]

/-- **Rotations lead from the identity to the exchange** of two indices. They mix only these. -/
theorem exists_continuous_swapMatrix [Fintype ι] (i h : ι) : ∃ B : unitInterval → Matrix ι ι ℝ,
    Continuous B ∧ B 0 = 1 ∧ B 1 = swapMatrix i h ∧ ∀ θ, B θ ∈ orthogonalGroup ι ℝ ∧
      ∀ k l, B θ k l ≠ 0 → k = l ∨ k = i ∧ l = h ∨ k = h ∧ l = i := by
  rcases eq_or_ne i h with rfl | hih
  · refine ⟨fun _ => 1, continuous_const, rfl, ?_, fun θ => ⟨one_mem _, fun k l hkl => .inl ?_⟩⟩
    · ext k l
      simp [swapMatrix, one_apply]
    · by_contra hne
      exact hkl (one_apply_ne hne)
  refine ⟨fun θ => planeRotation i h (Real.cos (Real.pi / 2 * θ)) (Real.sin (Real.pi / 2 * θ)), ?_,
    by simp [planeRotation], ?_, fun θ => ⟨?_, fun k l hkl => ?_⟩⟩
  · unfold planeRotation
    fun_prop
  · ext k l
    simp only [planeRotation_apply, swapMatrix, if_neg hih, Set.Icc.coe_one, mul_one,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    by_cases h2 : k = i <;> by_cases h3 : k = h <;> by_cases h4 : l = i <;> by_cases h5 : l = h <;>
      aesop
  · have h1 (c s : ℝ) : (planeRotation i h c s)ᵀ = planeRotation i h c (-s) := by
      ext k l
      rw [transpose_apply, planeRotation_apply, planeRotation_apply]
      simp only [and_comm (a := _ = l), eq_comm (a := l)]
      ring
    rw [mem_orthogonalGroup_iff, h1]
    exact planeRotation_mul hih (Real.cos_sq_add_sin_sq _)
  · by_contra hne
    push Not at hne
    refine hkl ?_
    have h5 : ¬ (i = k ∧ i = l) := fun h => hne.1 (h.1.symm.trans h.2)
    have h6 : ¬ (h = k ∧ h = l) := fun h => hne.1 (h.1.symm.trans h.2)
    have h7 : ¬ (h = k ∧ i = l) := fun h => hne.2.2 h.1.symm h.2.symm
    have h8 : ¬ (i = k ∧ h = l) := fun h => hne.2.1 h.1.symm h.2.symm
    simp [planeRotation_apply, hne.1, h5, h6, h7, h8]

end SeibergWitten.HeegaardPlug
