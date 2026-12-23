/-
Unit spinors over the axes of the handles of an aligned field.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.AlignedField
import Canon.Lemmas.SeibergWitten.SpinorFlow.SpinorLines

/-!
# Spinors over the axes of the handles

The spinor line bundle of a vector field is trivial near the axis of a handle. If the direction of
the vector field is constant on the handles of an aligned field, we may choose a spinor for each
handle, and all surfaces in the aligned field have the same spinors there.

## Main definitions

* `SeibergWitten.HeegaardPlug.AlignedField.axisSpinor N n j`: the spinor for the handle `j`.
* `SeibergWitten.HeegaardPlug.AlignedField.axisSection N n j`: the section that it gives.
-/

open Manifold FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}

/-- A unit spinor that takes the direction `n` at the zero of the handle `j` to the direction
opposite to the axis of the handle. -/
def AlignedField.axisSpinor (N : AlignedField F A H P ν ε δ μ B) (n : M → Fin 3 → ℝ)
    (j : Fin g ⊕ Fin g) : ℍ[ℝ] :=
  Classical.epsilon fun x => ‖x‖ = 1 ∧
    imQ ![zeroSign j, 0, 0] * x = -(x * imQ (n (N.handle j 0)))

/-- The component of the spinor for the handle `j` that takes the direction `n` to that of the
field. It is zero on the axis of the handle. -/
def AlignedField.axisSection (N : AlignedField F A H P ν ε δ μ B) (n : M → Fin 3 → ℝ)
    (j : Fin g ⊕ Fin g) (y : M) : ℍ[ℝ] :=
  alphaPart ((√(N.field y ⬝ᵥ N.field y))⁻¹ • N.field y) (n y) (N.axisSpinor n j)

/-- **The spinor over the axis of a handle** exists. -/
theorem AlignedField.axisSpinor_spec {n : M → Fin 3 → ℝ} {j : Fin g ⊕ Fin g}
    (h : n (N.handle j 0) ⬝ᵥ n (N.handle j 0) = 1) : ‖N.axisSpinor n j‖ = 1 ∧
      imQ ![zeroSign j, 0, 0] * N.axisSpinor n j = -(N.axisSpinor n j * imQ (n (N.handle j 0))) :=
  Classical.epsilon_spec (SpinorFlow.exists_unit_spinor_neg (v := ![(zeroSign j : ℝ), 0, 0])
    (by cases j <;> simp [zeroSign]) h)

/-- A multiple of the spinor for a handle gives a multiple of the section and the same unit
spinors. -/
theorem AlignedField.eq_smul_axisSection (hμ : 0 < μ) {n : M → Fin 3 → ℝ} {j : Fin g ⊕ Fin g}
    {y : M} {s : ℍ[ℝ]} (hs : s = alphaPart ((√(N.field y ⬝ᵥ N.field y))⁻¹ • N.field y) (n y)
      ((2 * μ) • N.axisSpinor n j)) : s = (2 * μ) • N.axisSection n j y ∧ ∀ c : ℝ,
        (c / ‖s‖) • s = (c / ‖N.axisSection n j y‖) • N.axisSection n j y := by
  have h : s = (2 * μ) • N.axisSection n j y := by
    rw [hs, axisSection]
    simp only [alphaPart, mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_comm (2 * μ)]
  have hμ' : 0 < 2 * μ := by positivity
  refine ⟨h, fun c => ?_⟩
  rw [h, norm_smul, smul_smul, Real.norm_of_nonneg hμ'.le, div_mul_eq_mul_div, mul_comm c,
    mul_div_mul_left _ _ hμ'.ne']

end SeibergWitten.HeegaardPlug
