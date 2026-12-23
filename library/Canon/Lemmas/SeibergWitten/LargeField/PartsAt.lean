/-
The Laplacians of the two parts of the spinor of a solution at a single point.
-/
import Canon.Lemmas.SeibergWitten.LargeField.Parts

/-!
# The two parts of the spinor at a point

Let `φ` be the spinor of a solution with the perturbation `r v - b`, and let `V` be a field that has
length one at a point, where `v = w V`.  The Laplacians of `|α|²` and `|β|²` at this point, for the
parts `α` and `β` of `φ` with respect to `V`, are `2 |∇ α|² + r (|φ|² - w) |α|²` and
`2 |∇ β|² + r (|φ|² + w) |β|²` up to terms that depend on the derivatives of `V` there only.

## Main results

* `SeibergWitten.LargeField.exists_abs_pathLaplacian_sub_le_at`: the two Laplacians.
-/

open scoped Manifold ContDiff RealInnerProductSpace Matrix
open Set Quaternion Manifold FurtherProofs.MonopoleKnot

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

section Point

variable {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)

include hdir hn in
/-- The Laplacians of the squares of the lengths of the parts, at a point where the remainder is
bounded. -/
theorem abs_pathLaplacian_sub_le_at {r K : ℝ} {z : ℝ → MonopoleFloer.Field Y} {t : ℝ} {y : Y}
    (hz : IsPathAt he u v b r z t y) (hK : 0 ≤ K)
    (hR : ‖laplacianRemainder he u b (fun t => (z t).1) (fun t => (z t).2) t y‖ ≤
      K * jetSize he u (fun t => (z t).1) 1 (fun t => (z t).2) t y) {V : Y → Fin 3 → ℝ}
    (hV : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ V) {w ρ : ℝ} (hV1 : V y ⬝ᵥ V y = 1)
    (hvw : v y = w • V y) (hρ : 1 ≤ ρ) (hd1 : ∀ i, ‖unitDeriv he i (fun y => imQ (V y)) y‖ ≤ ρ)
    (hd2 : ∀ i, ‖unitDeriv he i (unitDeriv he i fun y => imQ (V y)) y‖ ≤ ρ ^ 2) :
    |pathLaplacian e (fun t y => ‖alphaPath he u V z t y‖ ^ 2) t y -
      (2 * gradientNorm he u (fun t => (z t).1) (alphaPath he u V z) t y ^ 2 +
        r * (‖(z t).2 y‖ ^ 2 - w) * ‖alphaPath he u V z t y‖ ^ 2)| ≤
      (8 * K + 8) * ‖alphaPath he u V z t y‖ * (ρ ^ 2 * ‖(z t).2 y‖ +
        ρ * (gradientNorm he u (fun t => (z t).1) (alphaPath he u V z) t y +
        gradientNorm he u (fun t => (z t).1) (betaPath he u V z) t y)) ∧
    |pathLaplacian e (fun t y => ‖betaPath he u V z t y‖ ^ 2) t y -
      (2 * gradientNorm he u (fun t => (z t).1) (betaPath he u V z) t y ^ 2 +
        r * (‖(z t).2 y‖ ^ 2 + w) * ‖betaPath he u V z t y‖ ^ 2)| ≤
      (8 * K + 8) * ‖betaPath he u V z t y‖ * (ρ ^ 2 * ‖(z t).2 y‖ +
        ρ * (gradientNorm he u (fun t => (z t).1) (alphaPath he u V z) t y +
        gradientNorm he u (fun t => (z t).1) (betaPath he u V z) t y)) := by
  have key {s : ℝ} (hs : s ^ 2 = 1) {p : ℝ → Y → ℍ[ℝ]} (hp : p = fun t y =>
        (1 / 2 : ℝ) • (z t).2 y + (s / 2) • (imQ (V y) * (z t).2 y * imQ (direction he u y)))
      (hps : IsSmoothFunctionFamily p) :
      |pathLaplacian e (fun t y => ‖p t y‖ ^ 2) t y -
        (2 * gradientNorm he u (fun t => (z t).1) p t y ^ 2 +
          r * (‖(z t).2 y‖ ^ 2 + s * w) * ‖p t y‖ ^ 2)| ≤
        (8 * K + 8) * ‖p t y‖ * (ρ ^ 2 * ‖(z t).2 y‖ +
          ρ * (gradientNorm he u (fun t => (z t).1) (alphaPath he u V z) t y +
          gradientNorm he u (fun t => (z t).1) (betaPath he u V z) t y)) := by
    have ha : IsSmoothFunctionFamily fun t => (z t).1 := hz.smooth.1
    have hφ : IsSmoothFunctionFamily fun t => (z t).2 := hz.smooth.2
    set R := laplacianRemainder he u b (fun t => (z t).1) (fun t => (z t).2) t y with hRdef
    set D := ∑ i, (unitDeriv he i (unitDeriv he i fun y => imQ (V y)) y * (z t).2 y +
      (2 : ℝ) • (unitDeriv he i (fun y => imQ (V y)) y *
        covariantPath he u (fun t => (z t).1) i (fun t => (z t).2) t y)) *
          imQ (direction he u y) with hD
    have h1 : covariantLaplacian he u (fun t => (z t).1) p t y =
        (r / 2 * (‖(z t).2 y‖ ^ 2 + s * w)) • p t y +
          ((1 / 2 : ℝ) • R + (s / 2) • (imQ (V y) * R * imQ (direction he u y) + D)) := by
      have h2 := imQ_mul_self_of_dotProduct_self hV1
      have h3 := imQ_mul_self_of_dotProduct_self (hn y)
      have h4 : imQ (V y) * (imQ (V y) * (z t).2 y * imQ (direction he u y)) *
          imQ (direction he u y) = (z t).2 y := by
        calc _ = imQ (V y) * imQ (V y) * (z t).2 y * (imQ (direction he u y) *
              imQ (direction he u y)) := by noncomm_ring
          _ = _ := by
            rw [h2, h3]
            simp
      have h5 : IsSmoothFunctionFamily
          fun t y => imQ (V y) * (z t).2 y * imQ (direction he u y) :=
        isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
          (isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
            (isSmoothFunctionFamily_const (imQCLM.contMDiff.comp hV)) hφ)
          (isSmoothFunctionFamily_const (imQCLM.contMDiff.comp hdir))
      have h6 : imQ (v y) = w • imQ (V y) := by
        rw [hvw]
        exact map_smul imQCLM w (V y)
      rw [hp, covariantLaplacian_smul_add_smul hdir ha hφ h5,
        covariantLaplacian_mul_mul hdir hn hV ha hφ, covariantLaplacian_eq hdir hn hz, ← hRdef, h6,
        ← hD]
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, h4]
      rcases mul_self_eq_one_iff.1 ((sq s).symm.trans hs) with rfl | rfl <;> module
    set A := gradientNorm he u (fun t => (z t).1) (alphaPath he u V z) t y
    set B := gradientNorm he u (fun t => (z t).1) (betaPath he u V z) t y
    set N := ‖(z t).2 y‖
    have hN : 0 ≤ N := norm_nonneg _
    have hAB : 0 ≤ A + B := add_nonneg (gradientNorm_nonneg _ _) (gradientNorm_nonneg _ _)
    have hg (i : Option (Fin 3)) :
        ‖covariantPath he u (fun t => (z t).1) i (fun t => (z t).2) t y‖ ≤ A + B := by
      have h := gradientNorm_add_le (he := he) (u := u) (a := fun t => (z t).1)
        (isSmoothFunctionFamily_alphaPath hdir hV hz.smooth)
        (isSmoothFunctionFamily_betaPath hdir hV hz.smooth) t y
      simp only [alphaPath_add_betaPath] at h
      exact (norm_covariantPath_le i t y).trans h
    have hR1 : ‖R‖ ≤ K * (4 * (N + A + B)) := hR.trans
      (mul_le_mul_of_nonneg_left (jetSize_one_spinor_le hdir hV hz.smooth t y) hK)
    have hD1 : ‖D‖ ≤ 4 * (ρ ^ 2 * N + 2 * (ρ * (A + B))) := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _
        (ρ ^ 2 * N + 2 * (ρ * (A + B))) fun i _ => ?_).trans_eq (nsmul_eq_mul _ _))
      rw [norm_mul, norm_imQ (hn y), mul_one]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hd2 i) hN
      · rw [norm_smul, norm_mul, Real.norm_two]
        gcongr
        exacts [hd1 i, hg i]
    have hs1 : |s| = 1 := by
      rcases mul_self_eq_one_iff.1 ((sq s).symm.trans hs) with rfl | rfl <;> simp
    have hT : ‖(1 / 2 : ℝ) • R + (s / 2) • (imQ (V y) * R * imQ (direction he u y) + D)‖ ≤
        (4 * K + 4) * (ρ ^ 2 * N + ρ * (A + B)) := by
      have h2 := norm_add_le ((1 / 2 : ℝ) • R)
        ((s / 2) • (imQ (V y) * R * imQ (direction he u y) + D))
      have h3 := norm_add_le (imQ (V y) * R * imQ (direction he u y)) D
      have hs2 : ‖s / 2‖ = 1 / 2 := by rw [Real.norm_eq_abs, abs_div, hs1, abs_two]
      have hs3 : ‖(1 / 2 : ℝ)‖ = 1 / 2 := by norm_num
      rw [norm_smul, norm_smul, hs2, hs3] at h2
      rw [norm_mul, norm_mul, norm_imQ hV1, norm_imQ (hn y), one_mul, mul_one] at h3
      have h4 : N ≤ ρ ^ 2 * N := le_mul_of_one_le_left hN (one_le_pow₀ hρ)
      have h5 : A + B ≤ ρ * (A + B) := le_mul_of_one_le_left hAB hρ
      have h6 : K * (N + (A + B)) ≤ K * (ρ ^ 2 * N + ρ * (A + B)) := by gcongr
      have h7 : 0 ≤ ρ ^ 2 * N := by positivity
      linarith
    rw [pathLaplacian_norm_sq (a := fun t => (z t).1) hdir hn ha hps, h1, gradientNorm_sq,
      inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    set T := (1 / 2 : ℝ) • R + (s / 2) • (imQ (V y) * R * imQ (direction he u y) + D)
    calc _ = 2 * |⟪p t y, T⟫| := by
          rw [← abs_two (α := ℝ), ← abs_mul, abs_two]
          congr 1
          ring
      _ ≤ 2 * (‖p t y‖ * ((4 * K + 4) * (ρ ^ 2 * N + ρ * (A + B)))) := by
          gcongr
          exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hT (norm_nonneg _))
      _ = _ := by ring
  constructor
  · have h := key (s := -1) (by norm_num) (p := alphaPath he u V z) ?_
      (isSmoothFunctionFamily_alphaPath hdir hV hz.smooth)
    · rwa [neg_one_mul, ← sub_eq_add_neg] at h
    · funext t y
      rw [alphaPath, alphaPart]
      module
  · have h := key (s := 1) (by norm_num) (p := betaPath he u V z) ?_
      (isSmoothFunctionFamily_betaPath hdir hV hz.smooth)
    · rwa [one_mul] at h
    · funext t y
      rw [betaPath, betaPart]
      module

include hdir hn in
/-- **The Laplacians of the squares of the lengths of the parts, at a point.** -/
theorem exists_abs_pathLaplacian_sub_le_at [CompactSpace Y]
    (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) : ∃ K, 0 ≤ K ∧ ∀ r z t y,
    IsPathAt he u v b r z t y →
    ∀ V, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ V → ∀ w ρ, V y ⬝ᵥ V y = 1 → v y = w • V y → 1 ≤ ρ →
    (∀ i, ‖unitDeriv he i (fun y => imQ (V y)) y‖ ≤ ρ) →
    (∀ i, ‖unitDeriv he i (unitDeriv he i fun y => imQ (V y)) y‖ ≤ ρ ^ 2) →
      |pathLaplacian e (fun t y => ‖alphaPath he u V z t y‖ ^ 2) t y -
        (2 * gradientNorm he u (fun t => (z t).1) (alphaPath he u V z) t y ^ 2 +
          r * (‖(z t).2 y‖ ^ 2 - w) * ‖alphaPath he u V z t y‖ ^ 2)| ≤
        K * ‖alphaPath he u V z t y‖ * (ρ ^ 2 * ‖(z t).2 y‖ +
          ρ * (gradientNorm he u (fun t => (z t).1) (alphaPath he u V z) t y +
          gradientNorm he u (fun t => (z t).1) (betaPath he u V z) t y)) ∧
      |pathLaplacian e (fun t y => ‖betaPath he u V z t y‖ ^ 2) t y -
        (2 * gradientNorm he u (fun t => (z t).1) (betaPath he u V z) t y ^ 2 +
          r * (‖(z t).2 y‖ ^ 2 + w) * ‖betaPath he u V z t y‖ ^ 2)| ≤
        K * ‖betaPath he u V z t y‖ * (ρ ^ 2 * ‖(z t).2 y‖ +
          ρ * (gradientNorm he u (fun t => (z t).1) (alphaPath he u V z) t y +
          gradientNorm he u (fun t => (z t).1) (betaPath he u V z) t y)) := by
  obtain ⟨K, hK, hR⟩ := (isLowerOrder_laplacianRemainder hdir hn hb).bound 0
  exact ⟨8 * K + 8, by positivity, fun r z t y hz V hV w ρ hV1 hvw hρ hd1 hd2 =>
    abs_pathLaplacian_sub_le_at hdir hn hz hK (hR (fun t => (z t).1) (fun t => (z t).2) hz.smooth.1
      hz.smooth.2 t y) hV hV1 hvw hρ hd1 hd2⟩

end Point

end SeibergWitten.LargeField
