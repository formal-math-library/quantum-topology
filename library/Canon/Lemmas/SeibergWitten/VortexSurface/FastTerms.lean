/-
The first derivatives of slowly changing fields on fast parts of variations.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.FastPart
import Canon.Lemmas.SeibergWitten.VortexSurface.PathDerivs
import Canon.Lemmas.SeibergWitten.VortexSurface.PathTrace

/-!
# Slowly changing fields on fast parts

For a connection and a spinor that change slowly along planes, the terms with their first
derivatives in the square of the linearised Seiberg-Witten equations are small on fast parts.

## Main results

* `SeibergWitten.VortexSurface.IsSlowAlong.exists_le_sum_symbolProduct`: the curvature.
* `SeibergWitten.VortexSurface.IsSlowAlong.exists_abs_sum_inner_massTerm_le`: the derivatives of the
  spinor.
-/

open Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- The covariant derivative is linear in the tangent vector. -/
theorem isLinearMap_spinorDeriv (A φ : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y) :
    IsLinearMap ℝ (spinorDeriv he u A φ t y) where
  map_add h h' := by
    rw [spinorDeriv, spinorDeriv, spinorDeriv, (isLinearMap_pathDeriv φ t y).map_add,
      inner_add_right]
    module
  map_smul c h := by
    rw [spinorDeriv, spinorDeriv, (isLinearMap_pathDeriv φ t y).map_smul, inner_smul_right]
    module

variable [CompactSpace Y] (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)

include hn hn1

/-- **The term with the curvature** is bounded below on fast parts. -/
theorem IsSlowAlong.exists_le_sum_symbolProduct : ∃ C, 0 ≤ C ∧ ∀ (K ρ s : ℝ) (Ω : Set (ℝ × Y))
    (v m : ℝ → Y → Fin 3 → ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y) (V : SpinorPair),
      1 ≤ K → 1 ≤ ρ → s = 1 ∨ s = -1 → v t y ⬝ᵥ v t y = 1 →
      MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => A p.1 p.2) (t, y) →
      IsSlowAlong he u v m Ω K ρ A φ → (t, y) ∈ Ω →
      slowHalf s (v t y) (m t y) (direction he u y) V = 0 →
        -(C * (K * ρ) * ‖V‖ ^ 2) ≤ ∑ i, ∑ j, ⟪pathDeriv e A t y (unit i), unit j⟫ *
          symbolProduct s i j V (spinorRight (imQ (direction he u y)) V) := by
  obtain ⟨C, hC, h1⟩ := exists_abs_inner_pathCurvature_sub_le (he := he) hn
  refine ⟨9 * (4 + 2 * C), by positivity, fun K ρ s Ω v m A φ t y V hK hρ hs hv hA h hp hV => ?_⟩
  obtain ⟨x, k, hf⟩ := exists_isPlaneFrame hv (h.dotProduct_plane t y hp)
  have hr : 1 ≤ K * ρ := one_le_mul_of_one_le_of_one_le hK hρ
  have hb : K * ρ ≤ (4 + 2 * C) * (K * ρ) := by nlinarith [mul_nonneg hC (by linarith : 0 ≤ K * ρ)]
  have hb' : 4 * (K * ρ) ≤ (4 + 2 * C) * (K * ρ) := by
    nlinarith [mul_nonneg hC (by linarith : 0 ≤ K * ρ)]
  have hk : imQ (v t y) * (imQ (v t y) * k) = -(imQ (v t y) * k * imQ (m t y)) := by
    rw [hf.mul_along, mul_neg, ← mul_assoc, hf.mul_along]
  have hk1 : ‖imQ (v t y) * k‖ = 1 := by rw [hf.norm_imQ_mul, hf.norm_along]
  have h2 {x : ℍ[ℝ]} (hx : ‖x‖ = 1) (hx' : imQ (v t y) * x = -(x * imQ (m t y))) (w : ℍ[ℝ]) :
      |⟪pathDeriv e A t y w, x⟫| ≤ (4 + 2 * C) * (K * ρ) * ‖w‖ := by
    obtain ⟨-, -, -, h3⟩ := h.along_le t y x hp hx'
    rw [pathDeriv_eq_sum, sum_inner]
    have h4 (i : Fin 4) : |⟪⟪unit i, w⟫ • pathDeriv e A t y (unit i), x⟫| ≤ ‖w‖ * (K * ρ) := by
      have h5 := h3 i
      have h6 := abs_real_inner_le_norm (unit i) w
      rw [norm_unit, one_mul] at h6
      rw [hx, mul_one] at h5
      rw [real_inner_smul_left, abs_mul]
      exact mul_le_mul h6 h5 (abs_nonneg _) (norm_nonneg _)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => h4 i).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hb' (norm_nonneg w)]
  have h3 := hf.le_sum_symbolProduct hs hV (hn1 y) (D := (isLinearMap_pathDeriv A t y).mk')
    (b := (4 + 2 * C) * (K * ρ)) ?_ ?_ (h2 hf.norm_along hf.mul_along) (h2 hk1 hk) ?_
  · exact (neg_le_neg_iff.2 (le_of_eq (by ring))).trans h3
  · have h4 := (h.along_le t y k hp hf.mul_along).2.1
    rw [hf.norm_along, mul_one] at h4
    exact h4.trans hb
  · have h4 := (h.along_le t y _ hp hk).2.1
    rw [hk1, mul_one] at h4
    exact h4.trans hb
  · obtain ⟨q, hq, h4⟩ := h.exists_pathCurvature_le t y hp
    have h5 := (abs_le.1 (h1 A t y (v t y) hA hv)).1
    have h6 := abs_real_inner_le_norm (pathCurvature he u A t y + q • imQ (v t y)) (imQ (v t y))
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_imQ hv, one_pow,
      mul_one, mul_one] at h6
    have h7 := mul_le_mul_of_nonneg_left (h.norm_le t y hp).1 hC
    have h8 := mul_le_mul_of_nonneg_left hr hC
    change ∑ i, ⟪pathDeriv e A t y (unit i), imQ (v t y) * unit i⟫ ≤ _
    linarith [le_abs_self (⟪pathCurvature he u A t y, imQ (v t y)⟫ + q)]

/-- **The term with the derivatives of the spinor** is small on fast parts. -/
theorem IsSlowAlong.exists_abs_sum_inner_massTerm_le : ∃ C, 0 ≤ C ∧ ∀ (K ρ s : ℝ)
    (Ω : Set (ℝ × Y)) (v m : ℝ → Y → Fin 3 → ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y)
    (V : SpinorPair), 1 ≤ K → 1 ≤ ρ → s = 1 ∨ s = -1 → v t y ⬝ᵥ v t y = 1 →
      IsSlowAlong he u v m Ω K ρ A φ → (t, y) ∈ Ω →
      slowHalf s (v t y) (m t y) (direction he u y) V = 0 →
        |∑ i, ⟪pathSymbol s (unit i) V, massTerm (spinorDeriv he u A φ t y (unit i) *
          imQ (direction he u y)) V⟫| ≤ C * (K ^ 2 * ρ) * ‖V‖ ^ 2 := by
  obtain ⟨C, hC, h1⟩ := exists_norm_pathDirac_sub_le (he := he) hn
  refine ⟨8 * (2 + C), by positivity, fun K ρ s Ω v m A φ t y V hK hρ hs hv h hp hV => ?_⟩
  obtain ⟨x, k, hf⟩ := exists_isPlaneFrame hv (h.dotProduct_plane t y hp)
  have h0 : K * ρ ≤ K ^ 2 * ρ := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ K) (by linarith : 0 ≤ ρ)]
  have hφ := (h.norm_le t y hp).2
  have h2 {x : ℍ[ℝ]} (hx : ‖x‖ = 1) (hx' : imQ (v t y) * x = -(x * imQ (m t y))) :
      ‖spinorDeriv he u A φ t y x‖ ≤ (2 + C) * (K ^ 2 * ρ) := by
    obtain ⟨h3, -, h4, -⟩ := h.along_le t y x hp hx'
    rw [hx, mul_one] at h3 h4
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_mul, norm_mul, norm_imQ (hn1 y), mul_one, Real.norm_eq_abs,
      Real.norm_eq_abs]
    have h5 := mul_le_mul h3 hφ (norm_nonneg _) (by linarith)
    have h6 : 0 ≤ K ^ 2 * ρ := by positivity
    have h7 := mul_nonneg hC h6
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith
  have h3 := hf.abs_sum_inner_massTerm_le hs hV (hn1 y)
    (D := (isLinearMap_spinorDeriv A φ t y).mk') (h2 hf.norm_along hf.mul_along)
    (h2 (by rw [hf.norm_imQ_mul, hf.norm_along]) (by
      rw [hf.mul_along, mul_neg, ← mul_assoc, hf.mul_along]))
    (b := (2 + C) * (K ^ 2 * ρ)) (by
      have h4 := norm_sub_le (pathDirac he u A φ t y) (pathDirac he u A φ t y -
        ∑ k, star (unit k) * spinorDeriv he u A φ t y (unit k))
      rw [sub_sub_cancel] at h4
      refine h4.trans ?_
      have h5 := (h1 A φ t y).trans (mul_le_mul_of_nonneg_left (hφ.trans h0) hC)
      have h6 : 0 ≤ K ^ 2 * ρ := by positivity
      linarith [h.norm_pathDirac_le t y hp])
  exact h3.trans_eq (by ring)

end SeibergWitten.VortexSurface
