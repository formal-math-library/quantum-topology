/-
The Laplacians of the lengths of the two parts of the spinor, for a field that changes in time.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.PartLaplacian

/-!
# The lengths of the parts of the spinor

Let `(a, φ)` be a solution with the perturbation `r l v`, where the unit field `v` and the length
`l` change in time. The Laplacians of `|α|²` and `|β|²` are `2 |∇ α|² - r (l - |φ|²) |α|²` and
`2 |∇ β|² + r (l + |φ|²) |β|²`, up to terms of lower order.

## Main results

* `SeibergWitten.MovingPath.exists_abs_pathLaplacian_parts_le`: the two Laplacians.
-/

open Manifold Quaternion FurtherProofs.MonopoleKnot Set SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix RealInnerProductSpace

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)

include hdir hn in
/-- The square of the length of a spinor whose Laplacian is nearly a multiple of it. -/
theorem abs_pathLaplacian_norm_sq_sub_le {a : ℝ → Y → Fin 3 → ℝ} {f : ℝ → Y → ℍ[ℝ]}
    (ha : IsSmoothFunctionFamily a) (hf : IsSmoothFunctionFamily f) {t : ℝ} {y : Y} {c N : ℝ}
    (h : ‖covariantLaplacian he u a f t y - (c / 2) • f t y‖ ≤ N) :
    |pathLaplacian e (fun t y => ‖f t y‖ ^ 2) t y -
      (2 * gradientNorm he u a f t y ^ 2 + c * ‖f t y‖ ^ 2)| ≤ 2 * N * ‖f t y‖ := by
  rw [pathLaplacian_norm_sq (a := a) hdir hn ha hf, gradientNorm_sq]
  have h1 := (abs_real_inner_le_norm (f t y) _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, abs_le] at h1
  rw [abs_le]
  constructor <;> linarith

include hdir hn in
/-- **The Laplacians of the squares of the lengths of the parts.** -/
theorem exists_abs_pathLaplacian_parts_le [CompactSpace Y] (D : ℝ) : ∃ K, 0 ≤ K ∧ ∀ l v r z t y,
    IsFieldAt e D l v t y → IsPathAt he u l v r z t y →
      |pathLaplacian e (fun t y => ‖alphaField he u v z t y‖ ^ 2) t y -
        (2 * gradientNorm he u (fun t => (z t).1) (alphaField he u v z) t y ^ 2 +
          r * (‖(z t).2 y‖ ^ 2 - l t y) * ‖alphaField he u v z t y‖ ^ 2)| ≤
        K * ‖alphaField he u v z t y‖ * (‖(z t).2 y‖ +
          gradientNorm he u (fun t => (z t).1) (alphaField he u v z) t y +
          gradientNorm he u (fun t => (z t).1) (betaField he u v z) t y) ∧
      |pathLaplacian e (fun t y => ‖betaField he u v z t y‖ ^ 2) t y -
        (2 * gradientNorm he u (fun t => (z t).1) (betaField he u v z) t y ^ 2 +
          r * (‖(z t).2 y‖ ^ 2 + l t y) * ‖betaField he u v z t y‖ ^ 2)| ≤
        K * ‖betaField he u v z t y‖ * (‖(z t).2 y‖ +
          gradientNorm he u (fun t => (z t).1) (alphaField he u v z) t y +
          gradientNorm he u (fun t => (z t).1) (betaField he u v z) t y) := by
  obtain ⟨K, hK, h1⟩ := exists_covariantLaplacian_betaField (he := he) hdir hn D
  obtain ⟨R, hR, h2⟩ := exists_norm_laplacianRemainder_le he u
  refine ⟨2 * (K + R), by positivity, fun l v r z t y hl hz => ?_⟩
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hz.smooth.1
  have hφ : IsSmoothFunctionFamily fun t => (z t).2 := hz.smooth.2
  have hv1 := hl.eventually_dotProduct_self.self_of_nhds
  have hα := isSmoothFunctionFamily_alphaField (he := he) (u := u) hdir hl.smooth_direction
    hz.smooth
  have hβ := isSmoothFunctionFamily_betaField (he := he) (u := u) hdir hl.smooth_direction hz.smooth
  have hφ' (t : ℝ) (y : Y) := alphaField_add_betaField (he := he) (u := u) (v := v) (z := z) t y
  have h3 := h1 l v r z t y hl hz
  have h4 := h2 (fun t => (z t).1) (fun t => (z t).2) t y
  have h5 : gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y ≤
      gradientNorm he u (fun t => (z t).1) (alphaField he u v z) t y +
        gradientNorm he u (fun t => (z t).1) (betaField he u v z) t y := by
    simpa only [hφ'] using gradientNorm_add_le (he := he) (u := u) (a := fun t => (z t).1) hα hβ t y
  have h6 : (fun t y => (1 : ℝ) • (z t).2 y + (-1 : ℝ) • betaField he u v z t y) =
      alphaField he u v z := by
    funext t y
    rw [← hφ']
    module
  have h7 : imQ (v t y) * (z t).2 y * imQ (direction he u y) =
      betaField he u v z t y - alphaField he u v z t y := by
    rw [← hφ', mul_add, alphaField, betaField, imQ_mul_alphaPart hv1 (hn y),
      imQ_mul_betaPart hv1 (hn y), add_mul, mul_assoc, neg_mul, mul_assoc,
      imQ_mul_self_of_dotProduct_self (hn y)]
    simp [sub_eq_neg_add]
  have h8 := covariantLaplacian_smul_add_smul (u := u) hdir ha hφ hβ 1 (-1) t y
  rw [h6, covariantLaplacian_eq hdir hn hz, h7] at h8
  set A := gradientNorm he u (fun t => (z t).1) (alphaField he u v z) t y
  set B := gradientNorm he u (fun t => (z t).1) (betaField he u v z) t y
  have h9 : K * (‖(z t).2 y‖ + gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y) ≤
      K * (‖(z t).2 y‖ + A + B) := mul_le_mul_of_nonneg_left (by linarith) hK
  have h10 : R * (‖(z t).2 y‖ + gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y) ≤
      R * (‖(z t).2 y‖ + A + B) := mul_le_mul_of_nonneg_left (by linarith) hR
  have h11 : ‖covariantLaplacian he u (fun t => (z t).1) (alphaField he u v z) t y -
      (r * (‖(z t).2 y‖ ^ 2 - l t y) / 2) • alphaField he u v z t y‖ ≤
        (K + R) * (‖(z t).2 y‖ + A + B) := by
    have h : covariantLaplacian he u (fun t => (z t).1) (alphaField he u v z) t y -
        (r * (‖(z t).2 y‖ ^ 2 - l t y) / 2) • alphaField he u v z t y =
          laplacianRemainder he u 0 (fun t => (z t).1) (fun t => (z t).2) t y -
            (covariantLaplacian he u (fun t => (z t).1) (betaField he u v z) t y -
              (r / 2 * (‖(z t).2 y‖ ^ 2 + l t y)) • betaField he u v z t y) := by
      rw [h8]
      linear_combination (norm := module) (-(r / 2 * ‖(z t).2 y‖ ^ 2)) • hφ' t y
    rw [h]
    linarith [norm_sub_le (laplacianRemainder he u 0 (fun t => (z t).1) (fun t => (z t).2) t y)
      (covariantLaplacian he u (fun t => (z t).1) (betaField he u v z) t y -
        (r / 2 * (‖(z t).2 y‖ ^ 2 + l t y)) • betaField he u v z t y)]
  have h12 : ‖covariantLaplacian he u (fun t => (z t).1) (betaField he u v z) t y -
      (r * (‖(z t).2 y‖ ^ 2 + l t y) / 2) • betaField he u v z t y‖ ≤
        (K + R) * (‖(z t).2 y‖ + A + B) := by
    rw [mul_div_right_comm]
    linarith [(norm_nonneg _).trans h4]
  exact ⟨(abs_pathLaplacian_norm_sq_sub_le hdir hn ha hα h11).trans_eq (by ring),
    (abs_pathLaplacian_norm_sq_sub_le hdir hn ha hβ h12).trans_eq (by ring)⟩

end SeibergWitten.MovingPath
