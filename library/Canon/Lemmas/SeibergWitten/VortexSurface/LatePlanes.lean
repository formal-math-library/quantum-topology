/-
The planes along a holomorphic curve with ends at late times.
-/
import Canon.Lemmas.Analysis.DecayInequality
import Canon.Lemmas.SeibergWitten.LargeField.ConnectionDeriv
import Canon.Lemmas.SeibergWitten.VortexSurface.LateField
import Canon.Lemmas.SeibergWitten.VortexSurface.Plane
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.SeibergWitten.DirectionHomotopy

/-!
# The planes along a curve at late times

If a normal section of a holomorphic curve converges exponentially at an end of the line, then its
derivatives change little there, and so do the planes along the curve.

## Main results

* `SeibergWitten.VortexSurface.HasEnd.exists_norm_sub_le`: the derivatives.
* `SeibergWitten.VortexSurface.IsNormalSection.exists_norm_plane_sub_le`: the planes.
-/

open Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField Set
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {σ : ℝ → Y → ℍ[ℝ]} {x : Y → ℍ[ℝ]} {ς : ℝ}

/-- The derivatives of a section with an end change little at late times. -/
theorem HasEnd.exists_norm_sub_le (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hσ : IsSmoothFunctionFamily σ) (hς : ς = 1 ∨ ς = -1) (hx : HasEnd e x fun s => σ (ς * s)) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ s t y, 0 ≤ s → s ≤ t →
      ‖σ (ς * t) y - σ (ς * s) y‖ ≤ C * Real.exp (-(δ * s)) ∧ ∀ k,
        ‖pathDeriv e σ (ς * t) y (unit k) - pathDeriv e σ (ς * s) y (unit k)‖ ≤
          C * Real.exp (-(δ * s)) := by
  have hf : IsSmoothFunctionFamily fun s => σ (ς * s) :=
    hσ.comp ((contMDiff_const.mul contMDiff_fst).prodMk contMDiff_snd)
  obtain ⟨C, δ, hδ, h⟩ := hx.exists_norm_deriv_le
  have h1 (F F' : ℝ → ℍ[ℝ]) (hF : ∀ t, HasDerivAt F (F' t) t)
      (hb : ∀ t, 0 ≤ t → ‖F' t‖ ≤ C * Real.exp (-(δ * t))) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
      ‖F t - F s‖ ≤ 2 * (C / δ) * Real.exp (-(δ * s)) := by
    have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hb 0 le_rfl)
    obtain ⟨L, -, hL⟩ := DecayInequality.exists_limit_of_deriv_exp_bound (c := F) (c' := F')
      (T := 0) hδ (fun t _ => (hF t).hasDerivWithinAt)
      (fun t _ => (hF t).continuousAt.continuousWithinAt) fun t ht => by simpa using hb t ht
    simp only [neg_mul] at hL
    have h2 : C / δ * Real.exp (-(δ * t)) ≤ C / δ * Real.exp (-(δ * s)) := by gcongr
    rw [← sub_sub_sub_cancel_right _ _ L]
    linarith [norm_sub_le (F t - L) (F s - L), hL t (hs.trans hst), hL s hs]
  refine ⟨2 * (C / δ), δ, hδ, fun s t y hs hst => ⟨h1 (fun s => σ (ς * s) y) _
    (fun t => (hf.differentiableAt y t).hasDerivAt) (fun t ht => (h t ht y).1) s t hs hst,
      fun k => ?_⟩⟩
  have h2 := h1 (fun s => pathDeriv e (fun s => σ (ς * s)) s y (unit k)) _
    (hasDerivAt_pathDeriv he hf (unit k) · y) (fun t ht => (h t ht y).2 k) s t hs hst
  cases k using Fin.cases with
  | zero =>
    have h3 (t : ℝ) := deriv_comp_mul_left ς (fun t => σ t y) t
    simp only [pathDeriv_unit_zero, h3, ← smul_sub, norm_smul] at h2 ⊢
    rcases hς with rfl | rfl <;> simpa using h2
  | succ k => simpa only [pathDeriv_unit_succ] using h2

variable {u : (y : Y) → TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {P B : ℝ → Y → ℍ[ℝ]} {m : ℝ → Y → Fin 3 → ℝ} {d : ℝ}

/-- **The planes along a curve** change little at late times, near the curve. -/
theorem IsNormalSection.exists_norm_plane_sub_le (hu0 : ∀ x, u x ≠ 0)
    (hσ : IsNormalSection he u (fun _ => v) Ω σ P B) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
    (hm1 : ∀ t y, m t y ⬝ᵥ m t y ≤ 1) (hd : 0 < d)
    (hm2 : ∃ C, ∀ t y, (t, y) ∈ Ω → ‖σ t y‖ < d → ∀ w : ℍ[ℝ],
      imQ (v y) * w = w * imQ (direction he u y) →
        ‖normalVector e σ t y w * imQ (m t y) - imQ (v y) * normalVector e σ t y w‖ ≤
          C * ‖σ t y‖ * ‖w‖)
    (hς : ς = 1 ∨ ς = -1) (hx : HasEnd e x fun s => σ (ς * s)) : ∃ C δ : ℝ, 0 < δ ∧ ∀ s t y, 0 ≤ s →
      s ≤ t → (ς * s, y) ∈ Ω → (ς * t, y) ∈ Ω →
        ‖m (ς * t) y - m (ς * s) y‖ ≤ C * (‖σ (ς * t) y‖ + Real.exp (-(δ * s))) := by
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  obtain ⟨C₁, δ, hδ, h1⟩ := hx.exists_norm_sub_le he hσ.contMDiff hς
  obtain ⟨C₂, h2⟩ := hm2
  obtain ⟨C₃, h3⟩ := hσ.exists_normalVector_le
  obtain ⟨c, hc, hcd, hc1⟩ : ∃ c > 0, c ≤ d ∧ |C₃| * c ^ 2 ≤ 3 / 4 := by
    refine ⟨min d (1 / (2 * (1 + |C₃|))), by positivity, min_le_left _ _, ?_⟩
    have h4 := min_le_right d (1 / (2 * (1 + |C₃|)))
    have h5 : 0 < min d (1 / (2 * (1 + |C₃|))) := by positivity
    rw [le_div_iff₀ (by positivity)] at h4
    nlinarith [abs_nonneg C₃, mul_nonneg (abs_nonneg C₃) h5.le]
  refine ⟨2 / c * (1 + |C₁|) + 4 * |C₂| * (1 + |C₁|) + 16 * |C₁|, δ, hδ,
    fun s t y hs hst hsΩ htΩ => ?_⟩
  obtain ⟨h4, h5⟩ := h1 s t y hs hst
  set E := Real.exp (-(δ * s))
  have hE : 0 < E := Real.exp_pos _
  set S := ‖σ (ς * t) y‖ + E
  have hS0 := norm_nonneg (σ (ς * t) y)
  have hS : 0 < S := by positivity
  have hCE : C₁ * E ≤ |C₁| * E := by
    gcongr
    exact le_abs_self C₁
  have hCE' : |C₁| * E ≤ |C₁| * S := by
    gcongr
    exact le_add_of_nonneg_left hS0
  have hM (t) : ‖imQ (m t y)‖ ≤ 1 :=
    (sq_le_one_iff₀ (norm_nonneg _)).1 (by
      rw [← real_inner_self_eq_norm_sq, inner_imQ]
      exact hm1 t y)
  have h6 : ‖m (ς * t) y - m (ς * s) y‖ ≤ ‖imQ (m (ς * t) y) - imQ (m (ς * s) y)‖ := by
    rw [← imQCLM_apply, ← imQCLM_apply, ← map_sub]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => abs_apply_le_norm_imQ _ k
  refine h6.trans ?_
  have h7 : ‖σ (ς * s) y‖ ≤ (1 + |C₁|) * S := by
    have h8 := norm_sub_norm_le (σ (ς * s) y) (σ (ς * t) y)
    rw [norm_sub_rev] at h8
    linarith
  by_cases h8 : (1 + |C₁|) * S < c
  · -- a unit spinor in the line bundle
    obtain ⟨q, hq⟩ := exists_alphaPart_ne_zero (v y) (direction he u y)
    set w := ‖alphaPart (v y) (direction he u y) q‖⁻¹ • alphaPart (v y) (direction he u y) q
    have hw : imQ (v y) * w = w * imQ (direction he u y) := by
      rw [mul_smul_comm, imQ_mul_alphaPart (hv1 y) (hn1 y), smul_mul_assoc]
    have hw1 : ‖w‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hq)]
    set a := normalVector e σ (ς * t) y w
    set b := normalVector e σ (ς * s) y w
    have ht : ‖σ (ς * t) y‖ ≤ (1 + |C₁|) * S := by
      linarith [mul_nonneg (abs_nonneg C₁) hS.le]
    have ha : 1 / 2 ≤ ‖a‖ := by
      have h9 := (abs_le.1 (h3 _ y htΩ w hw)).1
      rw [hw1] at h9
      have h10 : C₃ * ‖σ (ς * t) y‖ ^ 2 ≤ |C₃| * c ^ 2 := by
        gcongr
        · exact le_abs_self _
        · exact ht.trans h8.le
      nlinarith [norm_nonneg a]
    have hab : ‖a - b‖ ≤ 4 * (|C₁| * S) := by
      have h9 : a - b = ∑ k, ⟪pathDeriv e σ (ς * t) y (unit k) -
          pathDeriv e σ (ς * s) y (unit k), w⟫ • unit k := by
        simp only [a, b, normalVector, inner_sub_left, sub_smul, Finset.sum_sub_distrib]
      rw [h9]
      refine (norm_sum_le_of_le _ (n := fun _ => |C₁| * S) fun k _ => ?_).trans_eq (by simp)
      rw [norm_smul, norm_unit, mul_one]
      refine (norm_inner_le_norm _ _).trans ?_
      rw [hw1, mul_one]
      exact (h5 k).trans (hCE.trans hCE')
    have h9 := h2 _ y htΩ ((ht.trans_lt h8).trans_le hcd) w hw
    have h10 := h2 _ y hsΩ ((h7.trans_lt h8).trans_le hcd) w hw
    rw [hw1, mul_one] at h9 h10
    have e1 : a * (imQ (m (ς * t) y) - imQ (m (ς * s) y)) = a * imQ (m (ς * t) y) - imQ (v y) * a -
        (b * imQ (m (ς * s) y) - imQ (v y) * b) + (imQ (v y) * (a - b) -
          (a - b) * imQ (m (ς * s) y)) := by
      noncomm_ring
    have h11 : ‖a * (imQ (m (ς * t) y) - imQ (m (ς * s) y))‖ ≤
        2 * |C₂| * (1 + |C₁|) * S + 8 * |C₁| * S := by
      have h12 {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ (1 + |C₁|) * S) :
          C₂ * r ≤ |C₂| * ((1 + |C₁|) * S) := by
        gcongr
        exact le_abs_self C₂
      have h13 := norm_sub_le (imQ (v y) * (a - b)) ((a - b) * imQ (m (ς * s) y))
      rw [norm_mul, norm_mul, norm_imQ (hv1 y), one_mul] at h13
      rw [e1]
      refine (norm_add_le _ _).trans ?_
      linarith [norm_sub_le (a * imQ (m (ς * t) y) - imQ (v y) * a)
        (b * imQ (m (ς * s) y) - imQ (v y) * b), h12 hS0 ht, h12 (norm_nonneg _) h7,
        mul_le_of_le_one_right (norm_nonneg (a - b)) (hM (ς * s))]
    rw [norm_mul] at h11
    have h12 : 0 ≤ 2 / c * (1 + |C₁|) * S := by positivity
    nlinarith [norm_nonneg (imQ (m (ς * t) y) - imQ (m (ς * s) y))]
  · have h9 : 2 ≤ 2 / c * (1 + |C₁|) * S := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hc]
      linarith
    have h10 : 0 ≤ (4 * |C₂| * (1 + |C₁|) + 16 * |C₁|) * S := by positivity
    linarith [norm_sub_le (imQ (m (ς * t) y)) (imQ (m (ς * s) y)), hM (ς * t), hM (ς * s)]

end SeibergWitten.VortexSurface
