/-
Levels of complexes along a half-line stay bounded.
-/
import Canon.Lemmas.MonopoleFloer.Levels.Path
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Growth of levels

Let complexes with levels be given at each time `t` after `r₀`, and let those at near times be close
with a small error.  Let the levels up to `c` have slopes of at most `B * (c + 1) / t ^ p` with
`1 < p`.  If `r₀` is large, then the complexes at the time `r₀` are close to the later ones, with an
error that does not depend on the later time.

## Main results

* `MonopoleFloer.LevelComplex.exists_forall_isClose_of_slope`: levels stay bounded.
-/

open Set

namespace MonopoleFloer.LevelComplex

variable {N : ℕ} {R : Type*} [CommRing R] {S : Set ℤ}

/-- The integral of the slopes. -/
private theorem integral_div_rpow_le {a b c p : ℝ} (ha : 0 < a) (hab : a ≤ b) (hp : 1 < p)
    (hc : 0 ≤ c) : ∫ t in a..b, c / t ^ p ≤ c * a ^ (1 - p) / (p - 1) := by
  have h1 : ∫ t in a..b, c / t ^ p = c * ∫ t in a..b, t ^ (-p) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hab] at ht
    rw [Real.rpow_neg (ha.le.trans ht.1), div_eq_mul_inv]
  have h2 : (0 : ℝ) ∉ uIcc a b := by
    rw [uIcc_of_le hab]
    exact fun h => ha.not_ge h.1
  rw [h1, integral_rpow (.inr ⟨by linarith, h2⟩), mul_div_assoc, neg_add_eq_sub]
  refine mul_le_mul_of_nonneg_left ?_ hc
  rw [← neg_div_neg_eq, neg_sub, neg_sub]
  refine div_le_div_of_nonneg_right ?_ (by linarith)
  linarith [Real.rpow_nonneg (ha.le.trans hab) (1 - p)]

/-- Closeness of the complexes at the first time and at the later times, with an error that does
not depend on the later time. -/
private theorem exists_isClose_of_slope_le {B p r₀ : ℝ} (hB : 0 ≤ B) (hp : 1 < p) (hr₀ : 0 < r₀)
    (hBp : 8 * B * r₀ ^ (1 - p) ≤ p - 1) {D : ℝ → ℝ → Set (LevelComplex N R)}
    (hD : ∀ t ≥ r₀, ∀ δ > 0, (D t δ).Nonempty) (hmono : ∀ t ≥ r₀, Monotone (D t))
    (hclose : ∀ t ≥ r₀, ∀ c : ℝ, ∀ η > 0, ∃ ρ > 0, ∀ s ≥ r₀, |s - t| < ρ →
      ∀ K ∈ D s ρ, ∀ K' ∈ D t ρ, IsClose S c η K K')
    (hvalues : ∀ c ≥ 0, ∀ t ≥ r₀, ∃ V : Set ℝ, V.Finite ∧
      ∀ ε > 0, ∃ ρ > 0, ∀ s ≥ r₀, |s - t| < ρ → ∀ η > 0, ∃ δ > 0, ∀ K ∈ D s δ,
        ∀ k ∈ S, ∀ x, K.degree x = k → K.level x k ≤ c →
          ∃ v ∈ V, |K.level x k - v| ≤ (B * (c + 1) / t ^ p + ε) * |s - t| + η) {V : ℝ}
    (hV : 0 ≤ V) {t : ℝ} (ht : r₀ ≤ t) :
    ∃ δ > 0, ∀ K ∈ D r₀ δ, ∀ K' ∈ D t δ, IsClose S (V + 2 * (V + 1)) (V + 1) K K' := by
  have h0 {s : ℝ} (hs : s ∈ Icc r₀ t) : 0 < s := hr₀.trans_le hs.1
  obtain ⟨δ, hδ, h⟩ := exists_isClose_of_slope (S := S) (c := V + 2 * (V + 1))
    (M := fun s => B * (V + 2 * (V + 1) + 1 + 1) / s ^ p) ht
    (continuousOn_const.div (continuousOn_id.rpow_const fun s hs => .inl (h0 hs).ne')
      fun s hs => (Real.rpow_pos_of_pos (h0 hs) _).ne')
    (fun s hs => div_nonneg (mul_nonneg hB (by linarith)) (Real.rpow_nonneg (h0 hs).le _))
    (fun s hs => hD s hs.1) (fun s hs => hmono s hs.1)
    (fun t ht η hη => by
      obtain ⟨r, hr, h⟩ := hclose t ht.1 (V + 2 * (V + 1) + 1) η hη
      exact ⟨r, hr, fun s hs => h s hs.1⟩)
    (fun t ht => by
      obtain ⟨V', hV', h⟩ := hvalues (V + 2 * (V + 1) + 1) (by linarith) t ht.1
      refine ⟨V', hV', fun ε hε => ?_⟩
      obtain ⟨r, hr, h⟩ := h ε hε
      exact ⟨r, hr, fun s hs => h s hs.1⟩) (η := 1 / 4) (by norm_num)
  refine ⟨δ, hδ, fun K hK K' hK' => (h K hK K' hK').mono subset_rfl le_rfl ?_⟩
  have h1 := integral_div_rpow_le hr₀ ht hp
    (mul_nonneg hB (by linarith : 0 ≤ V + 2 * (V + 1) + 1 + 1))
  have h2 : B * (V + 2 * (V + 1) + 1 + 1) * r₀ ^ (1 - p) / (p - 1) ≤
      (V + 2 * (V + 1) + 1 + 1) / 8 := by
    rw [div_le_iff₀ (by linarith)]
    linarith [mul_le_mul_of_nonneg_left hBp (by linarith : 0 ≤ V + 2 * (V + 1) + 1 + 1)]
  linarith

/-- **Levels stay bounded.**  The set `D t δ` consists of complexes at the time `t`, fewer for
smaller `δ`. -/
theorem exists_forall_isClose_of_slope {B p r₀ : ℝ} (hB : 0 ≤ B) (hp : 1 < p) (hr₀ : 0 < r₀)
    (hBp : 8 * B * r₀ ^ (1 - p) ≤ p - 1) {D : ℝ → ℝ → Set (LevelComplex N R)}
    (hD : ∀ t ≥ r₀, ∀ δ > 0, (D t δ).Nonempty) (hmono : ∀ t ≥ r₀, Monotone (D t))
    (hbdd : ∃ V, ∃ δ > 0, ∀ K ∈ D r₀ δ, ∀ k ∈ S, ∀ x, K.degree x = k → K.level x k ≤ V)
    (hclose : ∀ t ≥ r₀, ∀ c : ℝ, ∀ η > 0, ∃ ρ > 0, ∀ s ≥ r₀, |s - t| < ρ →
      ∀ K ∈ D s ρ, ∀ K' ∈ D t ρ, IsClose S c η K K')
    (hvalues : ∀ c ≥ 0, ∀ t ≥ r₀, ∃ V : Set ℝ, V.Finite ∧
      ∀ ε > 0, ∃ ρ > 0, ∀ s ≥ r₀, |s - t| < ρ → ∀ η > 0, ∃ δ > 0, ∀ K ∈ D s δ,
        ∀ k ∈ S, ∀ x, K.degree x = k → K.level x k ≤ c →
          ∃ v ∈ V, |K.level x k - v| ≤ (B * (c + 1) / t ^ p + ε) * |s - t| + η) :
    ∃ δ₀ > 0, ∀ K ∈ D r₀ δ₀, ∀ V : ℝ, ∃ η ≥ 0, ∀ t ≥ r₀, ∃ δ > 0, ∀ K' ∈ D t δ,
      IsClose S (V + 2 * η) η K K' := by
  obtain ⟨V₀, δ₁, hδ₁, hV₀⟩ := hbdd
  obtain ⟨δ₂, hδ₂, h⟩ := hclose r₀ le_rfl (V₀ + 2 * 1) 1 one_pos
  replace h := h r₀ le_rfl (by simpa using hδ₂)
  have hr := hmono r₀ le_rfl
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun K hK V => ?_⟩
  set W := max V 0 + 2
  have hW : 0 ≤ W := by positivity
  have hVW : V + 2 ≤ W := add_le_add_left (le_max_left _ _) _
  refine ⟨1 + (W + 1), by positivity, fun t ht => ?_⟩
  obtain ⟨δ, hδ, h'⟩ := exists_isClose_of_slope_le hB hp hr₀ hBp hD hmono hclose hvalues hW ht
  obtain ⟨K'', hK''⟩ := hD r₀ le_rfl (min δ (min δ₁ δ₂)) (by positivity)
  have h1 := hr (min_le_right _ _) hK''
  refine ⟨δ, hδ, fun K' hK' => ?_⟩
  have h2 := (h K (hr (min_le_right _ _) hK) K'' (hr (min_le_right _ _) h1)).of_level_le zero_le_one
    (hV₀ K (hr (min_le_left _ _) hK)) (hV₀ K'' (hr (min_le_left _ _) h1)) (W + 2 * (W + 1))
  exact (h2.trans zero_le_one (by linarith) (h' K'' (hr (min_le_left _ _) hK'') K' hK')).mono
    subset_rfl (by linarith) le_rfl

end MonopoleFloer.LevelComplex
