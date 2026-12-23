/-
No long tubes in surfaces with positive asymptotic area ratio.
-/
import Canon.Lemmas.Riemannian.Surgery.NonnegCurved.BallGrowth

/-!
# Segments to infinity cannot all pass narrow places far away

Let the areas of the balls of a non-negatively curved space lie between `θ r²` and `a r²`.  If
from a point `z` a segment to every far point comes within `δ` of one of `N` given points, then
`z` is within `(9 a N / θ + 2) δ` of one of these points
(`LocalModels.IsNonnegCurved.exists_dist_le_of_segments_meet`): contraction along the segments
maps a far band about `z`, whose area is at least a definite share of the square of the radius,
into `N` balls of radius comparable to `δ`.
-/

open Metric Set MeasureTheory
open scoped ENNReal

namespace LocalModels

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The points of the band `(1 - 1/k) S < d(z, ·) ≤ S` to which a segment from `z` comes within
`δ` of a point `w`, with `k δ ≤ d(z, w) ≤ S`, have area at most `9 a S² / k²`. -/
theorem IsNonnegCurved.hausdorffMeasure_band_le (hX : IsNonnegCurved X) {a δ k S : ℝ} {z w : X}
    (hup : ∀ (x : X) (r : ℝ), 0 < r → μH[(2 : ℝ)] (closedBall x r) ≤ ENNReal.ofReal (a * r ^ 2))
    (ha : 0 ≤ a) (hδ : 0 < δ) (hk : 1 ≤ k) (hw : k * δ ≤ dist z w) (hS : dist z w ≤ S) :
    μH[(2 : ℝ)] {y | (1 - 1 / k) * S < dist z y ∧ dist z y ≤ S ∧
        ∃ γ, IsSeg γ z y ∧ ∃ t ∈ Icc (0 : ℝ) 1, dist (γ t) w ≤ δ} ≤
      ENNReal.ofReal (9 * a / k ^ 2 * S ^ 2) := by
  set L := dist z w
  have hk0 : 0 < k := one_pos.trans_le hk
  have hL : 0 < L := (mul_pos hk0 hδ).trans_le hw
  have hS0 : 0 < S := hL.trans_le hS
  set A := {y | (1 - 1 / k) * S < dist z y ∧ dist z y ≤ S ∧
    ∃ γ, IsSeg γ z y ∧ ∃ t ∈ Icc (0 : ℝ) 1, dist (γ t) w ≤ δ}
  have hsel : ∀ y, ∃ γ, y ∈ A → IsSeg γ z y ∧ ∃ t ∈ Icc (0 : ℝ) 1, dist (γ t) w ≤ δ := fun y => by
    by_cases hy : y ∈ A
    · obtain ⟨-, -, γ, h⟩ := hy
      exact ⟨γ, fun _ => h⟩
    · exact ⟨fun _ => z, fun h => absurd h hy⟩
  choose γ hγ using hsel
  set t₀ := L / S with ht₀
  have ht0 : 0 < t₀ := div_pos hL hS0
  have ht1 : t₀ ≤ 1 := (div_le_one hS0).2 hS
  have hsub : (fun y => γ y t₀) '' A ⊆ closedBall w (2 * δ + L / k) := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨hseg, t, ht, htw⟩ := hγ y hy
    have h1 : dist (γ y t₀) (γ y t) = |t₀ - t| * dist z y :=
      hseg.2.2 t₀ ⟨ht0.le, ht1⟩ t ht
    have h2 : |t * dist z y - L| ≤ δ := by
      rw [← hseg.dist_left ht, dist_comm z (γ y t), show L = dist w z from dist_comm z w]
      exact (abs_dist_sub_le (γ y t) w z).trans htw
    have h3 : t₀ * dist z y ≤ L := by
      rw [ht₀, div_mul_eq_mul_div, div_le_iff₀ hS0]
      exact mul_le_mul_of_nonneg_left hy.2.1 hL.le
    have h4 : L - L / k ≤ t₀ * dist z y := by
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hy.1.le ht0.le)
      rw [ht₀]
      field_simp
    have h5 : dist (γ y t₀) (γ y t) ≤ δ + L / k := by
      rw [h1, show |t₀ - t| * dist z y = |t₀ * dist z y - t * dist z y| by
        rw [← sub_mul, abs_mul, abs_of_nonneg (dist_nonneg (x := z) (y := y))]]
      rw [abs_le] at h2 ⊢
      have : 0 ≤ L / k := by positivity
      constructor <;> linarith
    rw [mem_closedBall]
    linarith [dist_triangle (γ y t₀) (γ y t) w]
  have hr : 0 < 2 * δ + L / k := by positivity
  have hmain := (hX.hausdorffMeasure_mul_le_image z two_pos.le ht0 ht1
    fun y hy => (hγ y hy).1).trans ((measure_mono hsub).trans (hup w _ hr))
  rw [ENNReal.ofReal_rpow_of_pos ht0, Real.rpow_two, mul_comm,
    ← ENNReal.le_div_iff_mul_le (Or.inl (by simp [ht0.ne'])) (Or.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_div_of_pos (pow_pos ht0 2)] at hmain
  refine hmain.trans (ENNReal.ofReal_le_ofReal ?_)
  have h6 : 2 * δ + L / k ≤ 3 * L / k := by
    have : δ ≤ L / k := (le_div_iff₀ hk0).2 (by linarith)
    rw [mul_div_assoc]
    linarith
  rw [ht₀, div_le_iff₀ (by positivity)]
  calc a * (2 * δ + L / k) ^ 2 ≤ a * (3 * L / k) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le h6 2) ha
    _ = 9 * a / k ^ 2 * S ^ 2 * (L / S) ^ 2 := by field_simp; ring

/-- **No long tubes.** If from `z` a segment to every far point comes within `δ` of one of `N`
points, then `z` is within `(9 a N / θ + 2) δ` of one of them, `θ r²` and `a r²` being bounds
for the areas of balls. -/
theorem IsNonnegCurved.exists_dist_le_of_segments_meet (hX : IsNonnegCurved X) {θ a δ ρ : ℝ}
    (hup : ∀ (x : X) (r : ℝ), 0 < r → μH[(2 : ℝ)] (closedBall x r) ≤ ENNReal.ofReal (a * r ^ 2))
    (hlow : ∀ (x : X) (r : ℝ), 0 < r → ENNReal.ofReal (θ * r ^ 2) ≤ μH[(2 : ℝ)] (closedBall x r))
    (hθ : 0 < θ) (ha : 0 ≤ a) (hδ : 0 < δ) {ι : Type*} [Fintype ι] (w : ι → X) {z : X}
    (h : ∀ y, ρ < dist z y →
      ∃ γ, IsSeg γ z y ∧ ∃ t ∈ Icc (0 : ℝ) 1, ∃ i, dist (γ t) (w i) ≤ δ) :
    ∃ i, dist z (w i) ≤ (9 * a * Fintype.card ι / θ + 2) * δ := by
  by_contra hne
  push Not at hne
  set k := 9 * a * Fintype.card ι / θ + 2 with hk'
  have hk2 : 2 ≤ k := le_add_of_nonneg_left (by positivity)
  have hk : 1 ≤ k := one_le_two.trans hk2
  have hk0 : 0 < k := one_pos.trans_le hk
  set F : ℝ → ℝ := fun r => (μH[(2 : ℝ)] (closedBall z r)).toReal
  have hfin : ∀ r, 0 < r → μH[(2 : ℝ)] (closedBall z r) ≠ ⊤ := fun r hr =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hup z r hr)
  have hF0 : ∀ r, 0 < r → θ ≤ F r / r ^ 2 := fun r hr => by
    rw [le_div_iff₀ (by positivity)]
    exact (ENNReal.ofReal_le_iff_le_toReal (hfin r hr)).1 (hlow z r hr)
  have hanti : ∀ r r', 0 < r → r ≤ r' → F r' / r' ^ 2 ≤ F r / r ^ 2 := fun r r' hr hrr' => by
    have hr' := hr.trans_le hrr'
    have := ENNReal.toReal_mono (hfin r hr)
      (le_trans (hX.hausdorffMeasure_closedBall_mul_le z two_pos.le (div_pos hr hr')
        ((div_le_one hr').2 hrr') r') (le_of_eq (by rw [div_mul_cancel₀ _ hr'.ne'])))
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (by positivity),
      Real.rpow_two, div_pow] at this
    rw [le_div_iff₀ (by positivity)]
    calc F r' / r' ^ 2 * r ^ 2 = r ^ 2 / r' ^ 2 * F r' := by ring
      _ ≤ F r := this
  -- the limit of the ratio
  set ℓ := sInf ((fun r => F r / r ^ 2) '' Ioi 0)
  have hne' : ((fun r => F r / r ^ 2) '' Ioi (0 : ℝ)).Nonempty := ⟨_, 1, mem_Ioi.2 one_pos, rfl⟩
  have hbdd : BddBelow ((fun r => F r / r ^ 2) '' Ioi (0 : ℝ)) :=
    ⟨θ, by rintro _ ⟨r, hr, rfl⟩; exact hF0 r hr⟩
  have hℓ : θ ≤ ℓ := le_csInf hne' (by rintro _ ⟨r, hr, rfl⟩; exact hF0 r hr)
  set ε := θ / (2 * k ^ 2) with hε'
  have hε : 0 < ε := by positivity
  obtain ⟨_, ⟨S₁, hS₁, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne'
    (lt_add_of_pos_right ℓ hε)
  set q := 1 - 1 / k with hq
  -- the far band
  have key : ∀ S, 0 < S → (∀ i, dist z (w i) ≤ S) → ρ < q * S →
      μH[(2 : ℝ)] (closedBall z S) ≤ μH[(2 : ℝ)] (closedBall z (q * S)) +
        ENNReal.ofReal (Fintype.card ι * (9 * a / k ^ 2 * S ^ 2)) := fun S hS hwS hρ => by
    refine le_trans (measure_mono (t := closedBall z (q * S) ∪ ⋃ i, {y | q * S < dist z y ∧
        dist z y ≤ S ∧ ∃ γ, IsSeg γ z y ∧ ∃ t ∈ Icc (0 : ℝ) 1, dist (γ t) (w i) ≤ δ})
      fun y hy => ?_) ((measure_union_le _ _).trans (add_le_add le_rfl ?_))
    · rw [mem_closedBall, dist_comm] at hy
      by_cases hyq : dist z y ≤ q * S
      · exact Or.inl (by rwa [mem_closedBall, dist_comm])
      · obtain ⟨γ, hγ, t, ht, i, hi⟩ := h y (hρ.trans (not_le.1 hyq))
        exact Or.inr (mem_iUnion.2 ⟨i, not_le.1 hyq, hy, γ, hγ, t, ht, hi⟩)
    · refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun i _ =>
        hX.hausdorffMeasure_band_le hup ha hδ hk (hne i).le (hwS i)).trans_eq ?_)
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
  have hq0 : 0 < q := by
    rw [hq, sub_pos, div_lt_one hk0]
    linarith
  have hq1 : q ≤ 1 := by
    rw [hq]
    exact sub_le_self _ (by positivity)
  obtain ⟨B, hB⟩ := (finite_range fun i => dist z (w i)).bddAbove
  set S := max (max B (S₁ / q)) ((max ρ 0 + 1) / q)
  have hS : 0 < S := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hρS : ρ < q * S := by
    have : (max ρ 0 + 1) / q ≤ S := le_max_right _ _
    rw [div_le_iff₀' hq0] at this
    linarith [le_max_left ρ 0]
  have hS₁S : S₁ ≤ q * S := by
    have : S₁ / q ≤ S := (le_max_right B _).trans (le_max_left _ _)
    rwa [div_le_iff₀' hq0] at this
  have hup' : F (q * S) ≤ (ℓ + ε) * (q * S) ^ 2 :=
    (div_le_iff₀ (by positivity)).1 ((hanti S₁ _ hS₁ hS₁S).trans hlt.le)
  have hlo' : ℓ * S ^ 2 ≤ F S :=
    (le_div_iff₀ (by positivity)).1 (csInf_le hbdd ⟨S, hS, rfl⟩)
  have hband := ENNReal.toReal_mono
    (ENNReal.add_ne_top.2 ⟨hfin _ (mul_pos hq0 hS), ENNReal.ofReal_ne_top⟩)
    (key S hS (fun i => (hB ⟨i, rfl⟩).trans ((le_max_left B _).trans (le_max_left _ _))) hρS)
  rw [ENNReal.toReal_add (hfin _ (mul_pos hq0 hS)) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity)] at hband
  -- the band has more area than it may have
  have h1 : ℓ ≤ (ℓ + ε) * q ^ 2 + Fintype.card ι * (9 * a / k ^ 2) := by
    refine le_of_mul_le_mul_right ?_ (pow_pos hS 2)
    calc ℓ * S ^ 2 ≤ F S := hlo'
      _ ≤ F (q * S) + Fintype.card ι * (9 * a / k ^ 2 * S ^ 2) := hband
      _ ≤ (ℓ + ε) * (q * S) ^ 2 + Fintype.card ι * (9 * a / k ^ 2 * S ^ 2) := by linarith
      _ = ((ℓ + ε) * q ^ 2 + Fintype.card ι * (9 * a / k ^ 2)) * S ^ 2 := by ring
  have h2 : ℓ * (2 * k - 1) ≤ ε * k ^ 2 + 9 * a * Fintype.card ι := by
    have h3 := mul_le_mul_of_nonneg_right h1 (sq_nonneg k)
    have hqk : q * k = k - 1 := by rw [hq]; field_simp
    have : ε * (q * k) ^ 2 ≤ ε * k ^ 2 := by
      gcongr
      exact mul_le_of_le_one_left hk0.le hq1
    have hc : (Fintype.card ι * (9 * a / k ^ 2)) * k ^ 2 = 9 * a * Fintype.card ι := by
      field_simp
    rw [add_mul, hc, mul_assoc, ← mul_pow, hqk] at h3
    rw [hqk] at this
    linarith only [h3, this]
  have h4 : ε * k ^ 2 = θ / 2 := by rw [hε']; field_simp
  have h5 : 9 * a * Fintype.card ι = θ * (k - 2) := by rw [hk']; field_simp; ring
  nlinarith [mul_le_mul_of_nonneg_right hℓ (by linarith : (0 : ℝ) ≤ 2 * k - 1)]

end LocalModels
