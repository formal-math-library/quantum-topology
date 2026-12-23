/-
Feet and velocities moved by multiples of the width in an ambient space and projected back.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.DiagonalMovedFeet.Basic
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.DiagonalTame
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Moved feet at the diagonal

Two feet are embedded by a map, moved by the width times a vector and projected back by a left
inverse.  The difference of the moved feet is that of the feet up to the width; a velocity which
scales feet and width up to the scale moves to one which scales the moved feet up to that scale,
since both maps differ from their differentials to second order.

## Main definitions

* `QuantisationTheory.BVBFV.SeamRegularisation.movedFeet`,
  `QuantisationTheory.BVBFV.SeamRegularisation.movedVelocity`: feet and velocities moved.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.exists_movedFeet_bounds`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Metric
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The feet moved by the width times a vector. -/
def movedFeet (g : F → E) (κ : E → F) (v : E × E) (w : ℝ) (ξ : F × F) : E × E :=
  (g (κ v.1 + w • ξ.1), g (κ v.2 + w • ξ.2))

/-- The velocity of the moved feet. -/
def movedVelocity (g : F → E) (κ : E → F) (v : E × E) (w : ℝ) (ξ : F × F) (u : E × E) (b : ℝ) :
    E × E :=
  (fderiv ℝ g (κ v.1 + w • ξ.1) (fderiv ℝ κ v.1 u.1 + b • ξ.1),
    fderiv ℝ g (κ v.2 + w • ξ.2) (fderiv ℝ κ v.2 u.2 + b • ξ.2))

/-- The velocity of moved feet scales them up to the scale, the differentials being Lipschitz and
the maps equal to them up to second order. -/
theorem norm_movedVelocity_sub_le {M w S b lam : ℝ} (hM : 1 ≤ M) {P₁ P₂ : F →L[ℝ] E}
    {Q₁ Q₂ : E →L[ℝ] F}
    (hn : ‖P₁‖ ≤ M ∧ ‖P₂‖ ≤ M ∧ ‖Q₁‖ ≤ M ∧ ‖Q₂‖ ≤ M) {ξ₁ ξ₂ k₁ k₂ : F}
    {g₁ g₂ v₁ v₂ : E} (hξ₁ : ‖ξ₁‖ ≤ 1) (hξ₂ : ‖ξ₂‖ ≤ 1) (hw : 0 ≤ w) (hwS : w ≤ S)
    (hP : ‖P₁ - P₂‖ ≤ M * ((M + 2) * S)) (hQ : ‖Q₁ - Q₂‖ ≤ M * S)
    (hR₁ : ‖g₁ - g₂ - P₁ (k₁ + w • ξ₁ - (k₂ + w • ξ₂))‖ ≤ M * ((M + 2) * S) ^ 2)
    (hR₂ : ‖k₁ - k₂ - Q₁ (v₁ - v₂)‖ ≤ M * S ^ 2) {u : E × E} :
    ‖P₁ (Q₁ u.1 + b • ξ₁) - P₂ (Q₂ u.2 + b • ξ₂) - lam • (g₁ - g₂)‖ ≤
      8 * (M + 2) ^ 3 *
        (S * ‖u‖ + ‖u.1 - u.2 - lam • (v₁ - v₂)‖ + |b - lam * w| + |lam| * S ^ 2) := by
  obtain ⟨bP₁, bP₂, bQ₁, bQ₂⟩ := hn
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hS : 0 ≤ S := hw.trans hwS
  set R₁ := g₁ - g₂ - P₁ (k₁ + w • ξ₁ - (k₂ + w • ξ₂)) with hR₁d
  set R₂ := k₁ - k₂ - Q₁ (v₁ - v₂) with hR₂d
  set ρ := u.1 - u.2 - lam • (v₁ - v₂) with hρ
  have hid : P₁ (Q₁ u.1 + b • ξ₁) - P₂ (Q₂ u.2 + b • ξ₂) - lam • (g₁ - g₂) =
      P₁ (Q₁ ρ) + (b - lam * w) • (P₁ ξ₁ - P₂ ξ₂) + (lam * w) • ((P₁ - P₂) ξ₂) +
        ((P₁ - P₂) (Q₁ u.2) + P₂ ((Q₁ - Q₂) u.2)) - lam • R₁ - lam • P₁ R₂ := by
    simp only [hR₁d, hR₂d, hρ, map_sub, map_add, map_smul, sub_apply]
    module
  have hap : ∀ {x : F}, ‖x‖ ≤ 1 → ‖P₁ x‖ ≤ M ∧ ‖P₂ x‖ ≤ M := fun hx =>
    ⟨(P₁.le_of_opNorm_le bP₁ _).trans (mul_le_of_le_one_right hM0 hx),
      (P₂.le_of_opNorm_le bP₂ _).trans (mul_le_of_le_one_right hM0 hx)⟩
  have e1 : ‖P₁ (Q₁ ρ)‖ ≤ M * (M * ‖ρ‖) :=
    (P₁.le_of_opNorm_le bP₁ _).trans (mul_le_mul_of_nonneg_left (Q₁.le_of_opNorm_le bQ₁ _) hM0)
  have e2 : ‖(b - lam * w) • (P₁ ξ₁ - P₂ ξ₂)‖ ≤ |b - lam * w| * (2 * M) := by
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (abs_nonneg _)
    linarith [(hap hξ₁).1, (hap hξ₂).2]
  have e3 : ‖(lam * w) • ((P₁ - P₂) ξ₂)‖ ≤ |lam| * S * (M * ((M + 2) * S)) := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hw]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hwS (abs_nonneg _))
      (((P₁ - P₂).le_of_opNorm_le hP _).trans (mul_le_of_le_one_right (by positivity) hξ₂))
      (norm_nonneg _) (by positivity)
  have e4 : ‖(P₁ - P₂) (Q₁ u.2) + P₂ ((Q₁ - Q₂) u.2)‖ ≤
      M * ((M + 2) * S) * (M * ‖u‖) + M * (M * S * ‖u‖) :=
    norm_add_le_of_le (((P₁ - P₂).le_of_opNorm_le hP _).trans (mul_le_mul_of_nonneg_left
        ((Q₁.le_of_opNorm_le bQ₁ _).trans (mul_le_mul_of_nonneg_left (norm_snd_le u) hM0))
        (by positivity)))
      ((P₂.le_of_opNorm_le bP₂ _).trans (mul_le_mul_of_nonneg_left
        (((Q₁ - Q₂).le_of_opNorm_le hQ _).trans (mul_le_mul_of_nonneg_left (norm_snd_le u)
          (by positivity))) hM0))
  have e5 : ‖lam • R₁‖ ≤ |lam| * (M * ((M + 2) * S) ^ 2) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hR₁ (abs_nonneg _)
  have e6 : ‖lam • P₁ R₂‖ ≤ |lam| * (M * (M * S ^ 2)) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((P₁.le_of_opNorm_le bP₁ _).trans
      (mul_le_mul_of_nonneg_left hR₂ hM0)) (abs_nonneg _)
  rw [hid]
  refine (norm_sub_le_of_le (norm_sub_le_of_le (norm_add_le_of_le (norm_add_le_of_le
    (norm_add_le_of_le e1 e2) e3) e4) e5) e6).trans ?_
  have h1 : 0 ≤ S * ‖u‖ := by positivity
  have h2 : 0 ≤ |lam| * S ^ 2 := by positivity
  have f1 : M * M ≤ 8 * (M + 2) ^ 3 := by nlinarith
  have f2 : 2 * M ≤ 8 * (M + 2) ^ 3 := by nlinarith
  have f3 : M * (M + 2) * M + M * M ≤ 8 * (M + 2) ^ 3 := by nlinarith
  have f4 : M * (M + 2) + M * (M + 2) ^ 2 + M * M ≤ 8 * (M + 2) ^ 3 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right f3 h1, mul_le_mul_of_nonneg_right f1 (norm_nonneg ρ),
    mul_le_mul_of_nonneg_right f2 (abs_nonneg (b - lam * w)), mul_le_mul_of_nonneg_right f4 h2]

/-- **The moved feet and velocities** near a point of the diagonal. -/
theorem exists_movedFeet_bounds {g : F → E} {κ : E → F} {x₀ : E} (hκ : ContDiffAt ℝ 2 κ x₀)
    (hg : ContDiffAt ℝ 2 g (κ x₀)) (hgκ : ∀ᶠ x in 𝓝 x₀, g (κ x) = x) {V : Set F}
    (hV : V ∈ 𝓝 (κ x₀)) {O : Set (E × E)} (hO : O ∈ 𝓝 (x₀, x₀)) :
    ∃ O' ∈ 𝓝 (x₀, x₀), ∃ ρ > (0 : ℝ), ∃ L ≥ (1 : ℝ), ∀ v ∈ O', ∀ w ∈ Icc 0 ρ, ∀ ξ : F × F,
      ‖ξ‖ ≤ 1 → (κ v.1 + w • ξ.1 ∈ V ∧ κ v.2 + w • ξ.2 ∈ V ∧ movedFeet g κ v w ξ ∈ O) ∧
      ‖(movedFeet g κ v w ξ).1 - (movedFeet g κ v w ξ).2 - (v.1 - v.2)‖ ≤ L * w ∧
      ∀ (u : E × E) (b lam : ℝ), ‖movedVelocity g κ v w ξ u b‖ ≤ L * (‖u‖ + |b|) ∧
        ‖(movedVelocity g κ v w ξ u b).1 - (movedVelocity g κ v w ξ u b).2 -
            lam • ((movedFeet g κ v w ξ).1 - (movedFeet g κ v w ξ).2)‖ ≤
          L * (windowScale v w * ‖u‖ + ‖u.1 - u.2 - lam • (v.1 - v.2)‖ + |b - lam * w| +
            |lam| * windowScale v w ^ 2) := by
  obtain ⟨ρg, hρg, Mg, hMg, hTg⟩ := exists_taylor_bound hg
  obtain ⟨ρκ, hρκ, Mκ, hMκ, hTκ⟩ := exists_taylor_bound hκ
  obtain ⟨ρV, hρV, hρV'⟩ := Metric.mem_nhds_iff.1 hV
  have hgc : ContinuousAt g (κ x₀) := hg.continuousAt
  have hx₀ : g (κ x₀) = x₀ := hgκ.self_of_nhds
  have hpre : Prod.map g g ⁻¹' O ∈ 𝓝 (κ x₀, κ x₀) :=
    (hgc.prodMap hgc).preimage_mem_nhds (by rwa [Prod.map, hx₀])
  obtain ⟨ρO, hρO, hρO'⟩ := Metric.mem_nhds_iff.1 hpre
  set ρ := min ρg (min ρV ρO)
  have hρ : 0 < ρ := lt_min hρg (lt_min hρV hρO)
  have hev : ∀ᶠ x in 𝓝 x₀, x ∈ ball x₀ ρκ ∧ g (κ x) = x ∧ κ x ∈ ball (κ x₀) (ρ / 2) :=
    (eventually_mem_set.2 (ball_mem_nhds x₀ hρκ)).and (hgκ.and
      (hκ.continuousAt.eventually_mem (ball_mem_nhds _ (half_pos hρ))))
  obtain ⟨N₀, hN₀, hN⟩ := eventually_iff_exists_mem.1 hev
  set M := max Mg Mκ
  have hM : 1 ≤ M := hMg.trans (le_max_left _ _)
  refine ⟨N₀ ×ˢ N₀, prod_mem_nhds hN₀ hN₀, ρ / 4, by positivity, 8 * (M + 2) ^ 3,
    by nlinarith [sq_nonneg (M + 2)], fun v hv w hw ξ hξ => ?_⟩
  obtain ⟨hv₁, hgv₁, hκv₁⟩ := hN v.1 hv.1
  obtain ⟨hv₂, hgv₂, hκv₂⟩ := hN v.2 hv.2
  have hξ₁ : ‖ξ.1‖ ≤ 1 := (norm_fst_le ξ).trans hξ
  have hξ₂ : ‖ξ.2‖ ≤ 1 := (norm_snd_le ξ).trans hξ
  have hw0 : 0 ≤ w := hw.1
  have hmove : ∀ {x : F}, x ∈ ball (κ x₀) (ρ / 2) → ∀ {η : F}, ‖η‖ ≤ 1 →
      x + w • η ∈ ball (κ x₀) ρ := fun {x} hx {η} hη => by
    rw [mem_ball_iff_norm] at hx ⊢
    have h1 : ‖w • η‖ ≤ w := by
      rw [norm_smul, Real.norm_of_nonneg hw0]
      exact mul_le_of_le_one_right hw0 hη
    rw [add_sub_right_comm]
    linarith [norm_add_le (x - κ x₀) (w • η), hw.2]
  have hy₁ := hmove hκv₁ hξ₁
  have hy₂ := hmove hκv₂ hξ₂
  have hxg : ∀ {y : F}, y ∈ ball (κ x₀) ρ → y ∈ ball (κ x₀) ρg := fun hy =>
    ball_subset_ball (min_le_left _ _) hy
  have hxκ : ∀ {x : F}, x ∈ ball (κ x₀) (ρ / 2) → x ∈ ball (κ x₀) ρg := fun hx =>
    hxg (ball_subset_ball (half_le_self hρ.le) hx)
  refine ⟨⟨hρV' (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hy₁),
    hρV' (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hy₂), ?_⟩, ?_, ?_⟩
  · refine hρO' (show (κ v.1 + w • ξ.1, κ v.2 + w • ξ.2) ∈ ball (κ x₀, κ x₀) ρO from ?_)
    rw [← ball_prod_same]
    exact ⟨ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hy₁,
      ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hy₂⟩
  · have h₁ := ((hTg _ (hxg hy₁)).2 _ (hxκ hκv₁)).1
    have h₂ := ((hTg _ (hxg hy₂)).2 _ (hxκ hκv₂)).1
    simp only [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hw0, hgv₁] at h₁
    simp only [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hw0, hgv₂] at h₂
    simp only [movedFeet]
    rw [sub_sub_sub_comm]
    refine (norm_sub_le _ _).trans ?_
    have h₃ : Mg * (w * ‖ξ.1‖) ≤ M * w :=
      mul_le_mul (le_max_left _ _) (mul_le_of_le_one_right hw0 hξ₁) (by positivity) (by linarith)
    have h₄ : Mg * (w * ‖ξ.2‖) ≤ M * w :=
      mul_le_mul (le_max_left _ _) (mul_le_of_le_one_right hw0 hξ₂) (by positivity) (by linarith)
    calc _ ≤ M * w + M * w := add_le_add (h₁.trans h₃) (h₂.trans h₄)
      _ ≤ _ := by nlinarith [mul_nonneg hw0 (sq_nonneg (M + 2))]
  intro u b lam
  set y₁ := κ v.1 + w • ξ.1 with hy₁d
  set y₂ := κ v.2 + w • ξ.2 with hy₂d
  set P₁ := fderiv ℝ g y₁
  set P₂ := fderiv ℝ g y₂
  set Q₁ := fderiv ℝ κ v.1
  set Q₂ := fderiv ℝ κ v.2
  have bP₁ : ‖P₁‖ ≤ M := (hTg _ (hxg hy₁)).1.trans (le_max_left _ _)
  have bP₂ : ‖P₂‖ ≤ M := (hTg _ (hxg hy₂)).1.trans (le_max_left _ _)
  have bQ₁ : ‖Q₁‖ ≤ M := (hTκ _ hv₁).1.trans (le_max_right _ _)
  have bQ₂ : ‖Q₂‖ ≤ M := (hTκ _ hv₂).1.trans (le_max_right _ _)
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hL : M * (M + 1) ≤ 8 * (M + 2) ^ 3 := by nlinarith [sq_nonneg (M + 2)]
  refine ⟨?_, ?_⟩
  · refine norm_prod_le_iff.2 ⟨?_, ?_⟩
    · refine (P₁.le_opNorm _).trans ((mul_le_mul bP₁ ((norm_add_le _ _).trans (add_le_add
        ((Q₁.le_opNorm _).trans (mul_le_mul bQ₁ (norm_fst_le u) (norm_nonneg _) hM0))
        ((norm_smul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hξ₁))))
        (norm_nonneg _) hM0).trans ?_)
      rw [Real.norm_eq_abs]
      nlinarith [mul_le_mul_of_nonneg_right hL (add_nonneg (norm_nonneg u) (abs_nonneg b)),
        norm_nonneg u, abs_nonneg b, mul_nonneg hM0 (norm_nonneg u),
        mul_nonneg (mul_nonneg hM0 hM0) (abs_nonneg b)]
    · refine (P₂.le_opNorm _).trans ((mul_le_mul bP₂ ((norm_add_le _ _).trans (add_le_add
        ((Q₂.le_opNorm _).trans (mul_le_mul bQ₂ (norm_snd_le u) (norm_nonneg _) hM0))
        ((norm_smul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hξ₂))))
        (norm_nonneg _) hM0).trans ?_)
      rw [Real.norm_eq_abs]
      nlinarith [mul_le_mul_of_nonneg_right hL (add_nonneg (norm_nonneg u) (abs_nonneg b)),
        norm_nonneg u, abs_nonneg b, mul_nonneg hM0 (norm_nonneg u),
        mul_nonneg (mul_nonneg hM0 hM0) (abs_nonneg b)]
  set S := windowScale v w
  have hS0 : 0 ≤ S := add_nonneg (norm_nonneg _) hw0
  have hdS : ‖v.1 - v.2‖ ≤ S := le_add_of_nonneg_right hw0
  have hwS : w ≤ S := le_add_of_nonneg_left (norm_nonneg _)
  have hΔκ : ‖κ v.1 - κ v.2‖ ≤ M * S :=
    ((hTκ _ hv₁).2 _ hv₂).1.trans (mul_le_mul (le_max_right _ _) hdS (norm_nonneg _) hM0)
  have hΔ : ‖y₁ - y₂‖ ≤ (M + 2) * S := by
    rw [hy₁d, hy₂d, add_sub_add_comm, ← smul_sub]
    have h' : ‖w • (ξ.1 - ξ.2)‖ ≤ S * 2 := by
      rw [norm_smul, Real.norm_of_nonneg hw0]
      exact mul_le_mul hwS ((norm_sub_le _ _).trans (by linarith)) (norm_nonneg _) hS0
    linarith [norm_add_le (κ v.1 - κ v.2) (w • (ξ.1 - ξ.2))]
  obtain ⟨-, hPl, hR₁⟩ := (hTg _ (hxg hy₁)).2 _ (hxg hy₂)
  obtain ⟨-, hQl, hR₂⟩ := (hTκ _ hv₁).2 _ hv₂
  have hS2 : ‖v.1 - v.2‖ ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdS 2
  exact norm_movedVelocity_sub_le hM ⟨bP₁, bP₂, bQ₁, bQ₂⟩ hξ₁ hξ₂ hw0 hwS
    (hPl.trans (mul_le_mul (le_max_left _ _) hΔ (norm_nonneg _) hM0))
    (hQl.trans (mul_le_mul (le_max_right _ _) hdS (norm_nonneg _) hM0))
    (hR₁.trans (mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ (norm_nonneg _) hΔ 2)
      (sq_nonneg _) hM0))
    (hR₂.trans (mul_le_mul (le_max_right _ _) hS2 (sq_nonneg _) hM0))

end QuantisationTheory.BVBFV.SeamRegularisation

end
