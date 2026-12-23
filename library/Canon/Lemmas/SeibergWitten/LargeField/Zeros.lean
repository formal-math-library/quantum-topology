/-
The spinor of a solution near the zeros of the field of the perturbation.
-/
import Canon.Lemmas.SeibergWitten.LargeField.Parts
import Canon.Lemmas.SeibergWitten.LargeField.SmoothNorm

/-!
# The spinor near the zeros of the field

Let `φ` be the spinor of a solution with the perturbation `r v - b` for large `r`, where the field
`v` may have zeros.  The maximum principle shows that `|φ|² ≤ |v| + κ r ^ (-1/3)`.  For a smooth
family of structures the constants are the same for all parameters in a compact set.

## Main results

* `SeibergWitten.LargeField.exists_norm_sq_spinor_le_sqrt`,
  `SeibergWitten.LargeField.exists_norm_sq_spinor_le_sqrt_family`: the bound of the spinor.
-/

open scoped ContDiff Manifold RealInnerProductSpace
open FurtherProofs.MonopoleKnot Set

noncomputable section

namespace SeibergWitten.LargeField

/-- The length of an imaginary quaternion. -/
theorem norm_imQ_eq (w : Fin 3 → ℝ) : ‖imQ w‖ = √(w ⬝ᵥ w) := by
  rw [← norm_imQ_sq, Real.sqrt_sq (norm_nonneg _)]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y]

section Family

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {Ω : Set Λ}
  {e : Λ → Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : ∀ p, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (e p) univ}
  {u : Λ → (x : Y) → TangentSpace (𝓡 3) x} {v b : Λ → Y → Fin 3 → ℝ} (hE : IsFrameFamily e)
  (hdir : ∀ p, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction (he p) (u p)))
  (hn : ∀ p y, direction (he p) (u p) y ⬝ᵥ direction (he p) (u p) y = 1) (hΩ : IsCompact Ω)
  (hv : IsSmoothFunctionFamily v) (hb : IsSmoothFunctionFamily b)

include hE hdir hn hΩ hb in
/-- The Laplacian of the square of the length of the spinor of a solution, from below, with the
derivatives of the spinor. -/
theorem exists_gradientNorm_sq_add_le : ∃ K, 0 ≤ K ∧ ∀ p ∈ Ω, ∀ r z, 0 ≤ r →
    IsPath (he p) (u p) (v p) (b p) r z → ∀ t y,
      gradientNorm (he p) (u p) (fun t => (z t).1) (fun t => (z t).2) t y ^ 2 +
          (r * (‖(z t).2 y‖ ^ 2 - √(v p y ⬝ᵥ v p y)) - K) * ‖(z t).2 y‖ ^ 2 ≤
        pathLaplacian (e p) (fun t y => ‖(z t).2 y‖ ^ 2) t y := by
  obtain ⟨K, hK, hR⟩ := (isLowerOrderOn_laplacianRemainder hE hdir hn hΩ hb).bound 0
  refine ⟨2 * K + 16 * K ^ 2, by positivity, fun p hp r z hr hz t y => ?_⟩
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hz.smooth.1
  have hφ : IsSmoothFunctionFamily fun t => (z t).2 := hz.smooth.2
  have h1 := (hR p hp _ _ ha hφ t y).trans (mul_le_mul_of_nonneg_left (jetSize_one_le t y) hK)
  rw [pathLaplacian_norm_sq (a := fun t => (z t).1) (hdir p) (hn p) ha hφ, 
    covariantLaplacian_eq (hdir p) (hn p) (hz.isPathAt t y),
    ← gradientNorm_sq, inner_add_right, real_inner_smul_right, inner_add_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq]
  set A := gradientNorm (he p) (u p) (fun t => (z t).1) (fun t => (z t).2) t y
  set N := ‖(z t).2 y‖
  have hN : 0 ≤ N := norm_nonneg _
  have h2 : -(√(v p y ⬝ᵥ v p y) * N ^ 2) ≤
      ⟪(z t).2 y, imQ (v p y) * (z t).2 y * imQ (direction (he p) (u p) y)⟫ := by
    refine (neg_le_of_abs_le ((abs_real_inner_le_norm _ _).trans_eq ?_))
    rw [norm_mul, norm_mul, norm_imQ_eq, norm_imQ (hn p y)]
    ring
  have h3 : -(N * (K * (N + 4 * A))) ≤ ⟪(z t).2 y,
      laplacianRemainder (he p) (u p) (b p) (fun t => (z t).1) (fun t => (z t).2) t y⟫ :=
    neg_le_of_abs_le ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h1 hN))
  have h4 := mul_le_mul_of_nonneg_left h2 hr
  nlinarith [sq_nonneg (A - 4 * K * N)]

include hE hdir hn hΩ hb in
/-- The Laplacian of the square of the length of the spinor of a solution, from below. -/
theorem exists_le_pathLaplacian_norm_sq : ∃ K, 0 ≤ K ∧ ∀ p ∈ Ω, ∀ r z, 0 ≤ r →
    IsPath (he p) (u p) (v p) (b p) r z → ∀ t y,
      (r * (‖(z t).2 y‖ ^ 2 - √(v p y ⬝ᵥ v p y)) - K) * ‖(z t).2 y‖ ^ 2 ≤
        pathLaplacian (e p) (fun t y => ‖(z t).2 y‖ ^ 2) t y := by
  obtain ⟨K, hK, h⟩ := exists_gradientNorm_sq_add_le (v := v) hE hdir hn hΩ hb
  exact ⟨K, hK, fun p hp r z hr hz t y =>
    (le_add_of_nonneg_left (sq_nonneg _)).trans (h p hp r z hr hz t y)⟩

include hE hdir hn hΩ hv hb in
/-- **The spinor is small near the zeros of the field**, with one constant for a smooth family. -/
theorem exists_norm_sq_spinor_le_sqrt_family : ∃ κ, 0 < κ ∧ ∀ p ∈ Ω, ∀ r, 1 ≤ r → ∀ z B,
    IsPath (he p) (u p) (v p) (b p) r z → (∀ t y, ‖(z t).2 y‖ ≤ B) → ∀ t y,
      ‖(z t).2 y‖ ^ 2 ≤ √(v p y ⬝ᵥ v p y) + κ * r ^ (-(1 / 3) : ℝ) := by
  obtain ⟨K, hK, h⟩ := exists_le_pathLaplacian_norm_sq (v := v) hE hdir hn hΩ hb
  obtain ⟨C, hC, hW⟩ := exists_pathLaplacian_sqrt_le hE hΩ hv he
  refine ⟨K + C + 3, by positivity, fun p hp r hr z B hz hB t y => ?_⟩
  have hr0 : 0 < r := by linarith
  set s := r ^ (-(1 / 3) : ℝ)
  have hs : 0 < s := Real.rpow_pos_of_pos hr0 _
  have hrs : r * s ^ 3 = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
    norm_num
    rw [Real.rpow_neg_one]
    exact mul_inv_cancel₀ hr0.ne'
  have hs1 : s ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr (by norm_num)
  have hW1 := contMDiff_sqrt (hv.contMDiff p) hs
  have hvv (y : Y) : 0 ≤ v p y ⬝ᵥ v p y := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hW2 (t : ℝ) (y : Y) :
      pathLaplacian (e p) (fun _ y => √(v p y ⬝ᵥ v p y + s ^ 2)) t y ≤ C / s := by
    have h1 : s ≤ √(v p y ⬝ᵥ v p y + s ^ 2) := Real.le_sqrt_of_sq_le (by linarith [hvv y])
    rw [le_div_iff₀ hs]
    exact (mul_le_mul (le_abs_self _) h1 hs.le (abs_nonneg _)).trans (hW p hp s hs _ rfl t y).2.1
  set k := K + C + 2
  have hφ : IsSmoothFunctionFamily fun t => (z t).2 := hz.smooth.2
  have hN := isSmoothFunctionFamily_norm_sq hφ
  have hW3 : IsSmoothFunctionFamily fun (_ : ℝ) y => √(v p y ⬝ᵥ v p y + s ^ 2) + k * s :=
    (hW1.add contMDiff_const).comp contMDiff_snd
  have key : ‖(z t).2 y‖ ^ 2 - (√(v p y ⬝ᵥ v p y + s ^ 2) + k * s) ≤ 0 := by
    refine nonpos_of_le_pathLaplacian (he p) (hN.sub hW3) (B := B ^ 2) (fun t y => ?_) one_pos
      (fun t y h0 => ?_) t y
    · have h1 := pow_le_pow_left₀ (norm_nonneg _) (hB t y) 2
      have h2 : 0 ≤ √(v p y ⬝ᵥ v p y + s ^ 2) + k * s := by positivity
      linarith
    · have h1 := h p hp r z hr0.le hz t y
      have h2 := hW2 t y
      have h3 : √(v p y ⬝ᵥ v p y) ≤ √(v p y ⬝ᵥ v p y + s ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      have h4 : pathLaplacian (e p) (fun (_ : ℝ) y => √(v p y ⬝ᵥ v p y + s ^ 2) + k * s) t y =
          pathLaplacian (e p) (fun (_ : ℝ) y => √(v p y ⬝ᵥ v p y + s ^ 2)) t y := by
        rw [pathLaplacian_add (he p) (isSmoothFunctionFamily_const hW1) (show IsSmoothFunctionFamily
          fun _ _ => k * s from contMDiff_const), pathLaplacian_time fun _ => k * s, deriv_const',
            deriv_const, add_zero]
      have h5 : r * s ^ 2 = 1 / s := by
        rw [eq_div_iff hs.ne']
        linarith
      have h6 : 1 ≤ 1 / s := (one_le_div hs).2 hs1
      have h7 : 1 ≤ r * s := by nlinarith
      have h8 : (C + 2) * (r * s) ≤ r * (‖(z t).2 y‖ ^ 2 - √(v p y ⬝ᵥ v p y)) - K := by
        have : r * (k * s) ≤ r * (‖(z t).2 y‖ ^ 2 - √(v p y ⬝ᵥ v p y)) := by gcongr; linarith
        nlinarith
      have h9 : (C + 2) * (r * s) * (2 * s) ≤
          (r * (‖(z t).2 y‖ ^ 2 - √(v p y ⬝ᵥ v p y)) - K) * ‖(z t).2 y‖ ^ 2 := by
        refine mul_le_mul h8 ?_ (by positivity) (le_trans (by positivity) h8)
        have : 2 * s ≤ k * s := by gcongr; linarith
        linarith [Real.sqrt_nonneg (v p y ⬝ᵥ v p y + s ^ 2)]
      rw [pathLaplacian_sub (he p) hN hW3, h4]
      have h10 : (C + 2) * (r * s) * (2 * s) = 2 * (C + 2) * (1 / s) := by
        rw [← h5]
        ring
      have h11 : C / s = C * (1 / s) := by ring
      rw [h11] at h2
      nlinarith
  have h1 : √(v p y ⬝ᵥ v p y + s ^ 2) ≤ √(v p y ⬝ᵥ v p y) + s := by
    refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (by positivity))
    nlinarith [Real.sq_sqrt (hvv y), Real.sqrt_nonneg (v p y ⬝ᵥ v p y)]
  linarith

end Family

variable {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ}

/-- **The spinor is small near the zeros of the field.** -/
theorem exists_norm_sq_spinor_le_sqrt (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) :
    ∃ κ, 0 < κ ∧ ∀ r, 1 ≤ r → ∀ z B, IsPath he u v b r z → (∀ t y, ‖(z t).2 y‖ ≤ B) → ∀ t y,
      ‖(z t).2 y‖ ^ 2 ≤ √(v y ⬝ᵥ v y) + κ * r ^ (-(1 / 3) : ℝ) := by
  obtain ⟨κ, hκ, h⟩ := exists_norm_sq_spinor_le_sqrt_family (Λ := ℝ) (he := fun _ => he)
    (u := fun _ => u) (isFrameFamily_const he) (fun _ => hdir) (fun _ => hn) isCompact_singleton
    (isSmoothFunctionFamily_const hv) (isSmoothFunctionFamily_const hb)
  exact ⟨κ, hκ, h 0 rfl⟩

end SeibergWitten.LargeField
