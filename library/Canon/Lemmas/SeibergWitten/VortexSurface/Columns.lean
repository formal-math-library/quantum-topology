/-
Columns for the formal adjoint of the linearised Seiberg-Witten equations.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.TestSpace

/-!
# Columns

The formal adjoint of the linearised Seiberg-Witten equations along a path of pairs may be bounded
below together with finitely many test fields, which we call columns. Then no combination of the
columns is orthogonal to the kernel of the linearised equations. So the dimension of the kernel is
at least the number of the columns.

## Main definition

* `SeibergWitten.VortexSurface.HasColumns`: there are `m` columns.

## Main result

* `SeibergWitten.VortexSurface.HasColumns.exists_forall_near`: this holds for nearby paths, too.
-/

open Manifold MeasureTheory FurtherProofs.MonopoleKnot Set
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The formal adjoint of the equations linearised at the pair `(A, φ)` is bounded below together
with `m` columns. -/
def HasColumns (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (m : ℕ) (A φ : ℝ → Y → ℍ[ℝ]) : Prop :=
  ∃ (G : Fin m → ℝ → Y → SpinorPair) (K : ℝ), (∀ i, IsTestField univ (G i)) ∧
    ∀ U, IsTestField univ U → ∀ c : Fin m → ℝ, pathMean e U + ‖c‖ ≤
      K * pathMean e fun t y => pathHessian he u (-1) A φ U t y + ∑ i, c i • G i t y

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {m : ℕ} {A φ : ℝ → Y → ℍ[ℝ]}

omit [MeasurableSpace Y] [BorelSpace Y] in
/-- The linearised equations at nearby pairs. -/
theorem norm_pathHessian_sub_le (hu0 : ∀ y, u y ≠ 0) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (A' φ' : ℝ → Y → ℍ[ℝ]) (V : ℝ → Y → SpinorPair) (t : ℝ) (y : Y) :
    ‖pathHessian he u s A φ V t y - pathHessian he u s A' φ' V t y‖ ≤
      (‖φ t y - φ' t y‖ + ‖A t y - A' t y‖) * ‖V t y‖ := by
  rw [pathHessian_eq_add A' φ', add_sub_cancel_left]
  exact norm_fieldTerm_le hs (dotProduct_direction_self he u (hu0 y)) _ _ _

/-- **Nearby pairs** have as many columns. -/
theorem HasColumns.exists_forall_near [CompactSpace Y] (h : HasColumns he u m A φ)
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ y, u y ≠ 0) :
    ∃ δ > 0, ∀ A' φ' : ℝ → Y → ℍ[ℝ],
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A' p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ' p.1 p.2) →
      (∀ t y, ‖φ t y - φ' t y‖ + ‖A t y - A' t y‖ ≤ δ) → HasColumns he u m A' φ' := by
  obtain ⟨G, K, hG, h⟩ := h
  refine ⟨1 / (2 * (|K| + 1)), by positivity, fun A' φ' hA' hφ' hd =>
    ⟨G, 2 * |K|, hG, fun U hU c => ?_⟩⟩
  have h1 : IsTestField univ fun t y =>
      pathHessian he u (-1) A' φ' U t y + ∑ i, c i • G i t y := by
    convert isTestField_coe ((⟨_, hU.pathHessian (he := he) hu hu0 hA' hφ' (-1)⟩ : testFields Y) +
      ∑ i, c i • (⟨G i, hG i⟩ : testFields Y)) using 3
    simp
  have h2 := h1.pathMean_le_add he hU (F := fun t y =>
    pathHessian he u (-1) A φ U t y + ∑ i, c i • G i t y) zero_le_one
      (c := 1 / (2 * (|K| + 1))) (by positivity) fun t y => by
    rw [one_mul, ← sub_le_iff_le_add']
    refine (norm_sub_norm_le _ _).trans ?_
    rw [add_sub_add_right_eq_sub]
    exact (norm_pathHessian_sub_le hu0 (.inr rfl) A' φ' U t y).trans
      (mul_le_mul_of_nonneg_right (hd t y) (norm_nonneg _))
  have h3 := h U hU c
  have h4 := mul_le_mul_of_nonneg_right (le_abs_self K) (pathMean_nonneg (e := e)
    fun t y => pathHessian he u (-1) A φ U t y + ∑ i, c i • G i t y)
  have h5 := mul_le_mul_of_nonneg_left h2 (abs_nonneg K)
  have h6 : |K| * (1 / (2 * (|K| + 1)) * pathMean e U) ≤ 1 / 2 * pathMean e U := by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (pathMean_nonneg _)
    rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos]
    linarith [abs_nonneg K]
  linarith [norm_nonneg c]

end SeibergWitten.VortexSurface
