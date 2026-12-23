/-
The direction of a smooth vector field without zeros is a smooth map to the space of triples.
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Canon.SeibergWitten.Dirac
import Canon.Lemmas.Manifold.FrameCoeff

/-!
# The direction of a smooth vector field

For a vector field `u` on a three-manifold with a smooth frame, `SeibergWitten.direction he u`
is the unit vector of the coordinates of `u` in the frame: the complex structure of the spinors
of the spin-c structure of `u`.  If `u` is smooth and has no zeros, the direction is a smooth
map to the space of triples of real numbers (`SeibergWitten.contMDiff_direction`): the
coordinates of a smooth field in a smooth frame are smooth (`Manifold.contMDiff_frame_coeff`),
and `y ↦ y / |y|` is smooth away from the origin (`SeibergWitten.contDiffAt_inv_sqrt_smul`).
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace SeibergWitten

/-- The map `y ↦ y / |y|` of the space of triples is smooth away from the origin. -/
theorem contDiffAt_inv_sqrt_smul {y : Fin 3 → ℝ} (hy : ∑ j, y j ^ 2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun z : Fin 3 → ℝ => (Real.sqrt (∑ j, z j ^ 2))⁻¹ • z) y := by
  have h1 : ContDiffAt ℝ ∞ (fun z : Fin 3 → ℝ => ∑ j, z j ^ 2) y :=
    ContDiffAt.sum fun j _ =>
      ((ContinuousLinearMap.proj j : (Fin 3 → ℝ) →L[ℝ] ℝ).contDiff.contDiffAt).pow 2
  have h2 : ContDiffAt ℝ ∞ (fun z : Fin 3 → ℝ => Real.sqrt (∑ j, z j ^ 2)) y := h1.sqrt hy
  have h3 : Real.sqrt (∑ j, y j ^ 2) ≠ 0 := by
    rw [Real.sqrt_ne_zero']
    exact lt_of_le_of_ne (Finset.sum_nonneg fun j _ => sq_nonneg _) (Ne.symm hy)
  exact (h2.inv h3).smul contDiffAt_id

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- **The direction of a smooth vector field without zeros is smooth**, as a map to the space
of triples of real numbers. -/
theorem contMDiff_direction (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x)
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u) := by
  intro x
  have hS : ∑ j, he.coeff j x (u x) ^ 2 ≠ 0 := by
    intro h0
    apply hu0 x
    have hc : ∀ j, he.coeff j x (u x) = 0 := by
      intro j
      have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (he.coeff j x (u x))).1 h0 j
        (Finset.mem_univ j)
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    rw [he.coeff_sum_eq u (mem_univ x)]
    simp [hc]
  exact (contDiffAt_inv_sqrt_smul (y := fun j => he.coeff j x (u x)) hS).comp_contMDiffAt
    (Manifold.contMDiff_frame_coeff he hu x)

end SeibergWitten
