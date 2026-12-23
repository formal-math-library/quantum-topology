/-
Small changes of the solutions along a line of zeros.
-/
import Canon.Lemmas.SeibergWitten.ZeroLine.BetaBounds
import Canon.Lemmas.SeibergWitten.ZeroLine.Region

/-!
# Small changes near a line of zeros

Near a line of zeros of a large perturbation the part `β` of the solutions is not small. So fields
near these solutions may be changed a little.

## Main results

* `SeibergWitten.ZeroLine.IsNearSlices.of_norm_sub_le`: small changes.
* `SeibergWitten.ZeroLine.exists_le_norm_betaSection`: the part `β` is not small.
-/

open Complex FurtherProofs.MonopoleKnot
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.ZeroLine

/-- **Small changes** of fields near the solutions on the planes across a line. -/
theorem IsNearSlices.of_norm_sub_le {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} {v m n : Fin 3 → ℝ} {w : ℍ[ℝ]} {D : Set (ℝ × ℂ)}
    {f : ℝ × ℂ → Y} {κ ε ε' : ℝ} {μ : ℂ} {c : ℝ → ℝ} {g : ℝ → ℂ → ℝ} {A φ A' φ' : ℝ → Y → ℍ[ℝ]}
    (h : IsNearSlices he u v m n w D f κ ε μ c g A φ) (hε : ε ≤ ε')
    (hA : ∀ t, ∀ p ∈ D, ‖A' t (f p) - A t (f p)‖ + ‖φ' t (f p) - φ t (f p)‖ ≤
      (ε' - ε) * ‖betaSection μ (g p.1) p.2‖) :
    IsNearSlices he u v m n w D f κ ε' μ c g A' φ' where
  isFlatRegion := h.isFlatRegion
  injOn := h.injOn
  isFlatFrame := h.isFlatFrame
  direction_eq := h.direction_eq
  rate_ne_zero := h.rate_ne_zero
  contDiff := h.contDiff
  abs_deriv_le t := (h.abs_deriv_le t).trans (mul_le_mul_of_nonneg_right hε (norm_nonneg μ))
  isPotential := h.isPotential
  exists_pair t p hp := by
    obtain ⟨x, y, h1, h2, h3⟩ := h.exists_pair t p hp
    let I := h.isFlatFrame.pairIsometry
    let U := I.symm (WithLp.toLp 2 (-(1 / 2 : ℝ) • star (A' t (f p)), φ' t (f p)))
    have h4 : ‖U - WithLp.toLp 2 (x, y)‖ ≤ (ε' - ε) * ‖betaSection μ (g p.1) p.2‖ := by
      have h5 : WithLp.toLp 2 (x, y) =
          I.symm (WithLp.toLp 2 (-(1 / 2 : ℝ) • star (A t (f p)), φ t (f p))) := by
        rw [h1]
        exact (I.symm_apply_apply (WithLp.toLp 2 (x, y))).symm
      rw [h5, ← map_sub, I.symm.norm_map]
      have h6 : ‖-(1 / 2 : ℝ) • star (A' t (f p)) - -(1 / 2 : ℝ) • star (A t (f p))‖ ≤
          ‖A' t (f p) - A t (f p)‖ := by
        rw [← smul_sub, ← star_sub, norm_smul, Quaternion.norm_star]
        exact mul_le_of_le_one_left (norm_nonneg _) (by norm_num)
      have h7 := norm_add_le (WithLp.toLp 2 (-(1 / 2 : ℝ) • star (A' t (f p)) -
        -(1 / 2 : ℝ) • star (A t (f p)), 0) : SpinorPair)
          (WithLp.toLp 2 (0, φ' t (f p) - φ t (f p)))
      rw [WithLp.norm_toLp_fst, WithLp.norm_toLp_snd, ← WithLp.toLp_add, Prod.mk_add_mk, add_zero,
        zero_add] at h7
      exact (h7.trans (add_le_add_left h6 _)).trans (hA t p hp)
    refine ⟨U.fst, U.snd, (I.apply_symm_apply _).symm, ?_, ?_⟩
    · have h5 := (WithLp.norm_fst_le _ (U - WithLp.toLp 2 (x, y))).trans h4
      have h6 := norm_add_le_of_le h5 h2
      refine (le_of_eq (congrArg _ ?_)).trans (h6.trans_eq (by ring))
      exact (sub_add_sub_cancel _ _ _).symm
    · have h5 := (WithLp.norm_snd_le _ (U - WithLp.toLp 2 (x, y))).trans h4
      have h6 := norm_add_le_of_le h5 h3
      refine (le_of_eq (congrArg _ ?_)).trans (h6.trans_eq (by ring))
      exact (sub_add_sub_cancel _ _ _).symm

/-- **The part `β` is not small** on a compact region, if the perturbation is large. -/
theorem exists_le_norm_betaSection {κ : ℝ} (hκ : 0 < κ) {μ : ℂ} (hμ : μ ≠ 0) {c : ℝ → ℝ}
    (hc : Continuous c) {K : Set (ℝ × ℂ)} (hK : IsCompact K) :
    ∃ δ > 0, ∀ ρ : ℝ, 1 ≤ ρ → ∀ g : ℝ → ℂ → ℝ,
      (∀ t, IsPotential κ (ρ ^ 2 * c t) (ρ ^ 2 * μ) (g t)) → ∀ p ∈ K,
        δ ≤ ‖betaSection (ρ ^ 2 * μ) (g p.1) p.2‖ := by
  obtain ⟨C, hC, h⟩ := exists_norm_betaSection_bounds hκ
  obtain ⟨L, hL⟩ := hK.exists_bound_of_continuousOn (f := fun p => (|c p.1| + ‖μ‖ * ‖p.2‖ : ℝ))
    (by fun_prop)
  have hμ0 := norm_pos_iff.2 hμ
  have hM : 0 < ‖μ‖ ^ (2 / 3 : ℝ) := by positivity
  have hL0 : 0 < max L 0 + ‖μ‖ ^ (2 / 3 : ℝ) := by positivity
  refine ⟨min (√(‖μ‖ ^ (2 / 3 : ℝ)) / C) (‖μ‖ / (C * (max L 0 + ‖μ‖ ^ (2 / 3 : ℝ)))),
    by positivity, fun ρ hρ g hg p hp => ?_⟩
  have hρ0 : 0 < ρ := by linarith
  have hρ2 : 1 ≤ ρ ^ 2 := one_le_pow₀ hρ
  have hm : (ρ ^ 2 * μ : ℂ) ≠ 0 := mul_ne_zero (pow_ne_zero 2 (ofReal_ne_zero.2 hρ0.ne')) hμ
  have hm1 : ‖(ρ ^ 2 * μ : ℂ)‖ = ρ ^ 2 * ‖μ‖ := by
    rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hρ0.le]
  obtain ⟨h1, h2⟩ := h hm (hg p.1) p.2
  obtain ⟨S, hS⟩ : ∃ S, S = fieldSize (ρ ^ 2 * c p.1) (ρ ^ 2 * μ) p.2 := ⟨_, rfl⟩
  rw [← hS] at h1 h2
  have h3 : ‖μ‖ ^ (2 / 3 : ℝ) ≤ S := by
    rw [hS, fieldSize, hm1]
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    gcongr
    exact le_mul_of_one_le_left hμ0.le hρ2
  have h4 : S ≤ ρ ^ 2 * (max L 0 + ‖μ‖ ^ (2 / 3 : ℝ)) := by
    have h5 : (ρ ^ 2) ^ (2 / 3 : ℝ) ≤ ρ ^ 2 := Real.rpow_le_self_of_one_le hρ2 (by norm_num)
    have h6 := (le_abs_self _).trans ((hL p hp).trans (le_max_left L 0))
    rw [hS, fieldSize, hm1, Real.mul_rpow (by positivity) hμ0.le, abs_mul, abs_of_nonneg
      (by positivity : 0 ≤ ρ ^ 2), mul_add, mul_assoc, ← mul_add]
    gcongr
  have hS0 : 0 < S := hM.trans_le h3
  rcases le_total (c p.1) 0 with h5 | h5
  · refine (min_le_left _ _).trans ((div_le_iff₀' hC).2 ((Real.sqrt_le_sqrt h3).trans (h1 ?_)))
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h5
  · have h6 := (h2 (mul_nonneg (by positivity) h5)).1
    rw [hm1] at h6
    have h7 : ρ ^ 2 * ‖μ‖ * (√S)⁻¹ ≤ C * (‖betaSection (ρ ^ 2 * μ) (g p.1) p.2‖ * √S) :=
      le_trans (by gcongr; exact le_add_of_nonneg_left (norm_nonneg _)) h6
    rw [← div_eq_mul_inv, div_le_iff₀ (Real.sqrt_pos.2 hS0), mul_assoc C, mul_assoc _ (√S),
      Real.mul_self_sqrt hS0.le] at h7
    refine (min_le_right _ _).trans ((div_le_iff₀' (by positivity)).2
      (le_of_mul_le_mul_left (h7.trans ?_) (by positivity : 0 < ρ ^ 2)))
    calc C * (‖betaSection (ρ ^ 2 * μ) (g p.1) p.2‖ * S) ≤
          C * (‖betaSection (ρ ^ 2 * μ) (g p.1) p.2‖ *
            (ρ ^ 2 * (max L 0 + ‖μ‖ ^ (2 / 3 : ℝ)))) := by gcongr
      _ = _ := by ring

end SeibergWitten.ZeroLine
