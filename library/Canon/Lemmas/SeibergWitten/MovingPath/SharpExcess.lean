/-
The sharp bound of the excess of the curvature, on the cylinder over a three-manifold.
-/
import Canon.Lemmas.SeibergWitten.LargeField.InteriorCurvature

/-!
# The sharp bound of the excess

The curvature of a solution for a large field of the strength `r` exceeds its expected value by at
most a multiple of `√r`.  This is a statement about functions on the cylinder over a closed
three-manifold: the excess is nearly subharmonic, and it is bounded by a multiple of the defect of
the spinor, which is small in mean.

## Main results

* `SeibergWitten.MovingPath.le_defect_of_le_metricLaplacian`: the bound by the defect.
* `SeibergWitten.MovingPath.exists_le_sqrt_of_le_metricLaplacian`: the sharp bound.
-/

open Manifold MeasureTheory FurtherProofs.MonopoleKnot SeibergWitten.LargeField Set
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

/-- The excess `E`, the defect `h` and the square `q` of the length of the spinor satisfy the
inequalities of a solution of the strength `r`, up to `D`. -/
structure IsExcessAt (D r : ℝ) (E h q : ℝ → Y → ℝ) (p : ℝ × Y) : Prop where
  nonneg : 0 ≤ q p.1 p.2
  le : q p.1 p.2 ≤ D
  one_le : 1 ≤ D * (q p.1 p.2 + h p.1 p.2)
  neg_le : -D ≤ r * h p.1 p.2
  excess_le : E p.1 p.2 ≤ D * r
  le_laplacian : r * q p.1 p.2 * E p.1 p.2 - D * r ≤ metricLaplacian he E p.1 p.2
  laplacian_le : metricLaplacian he h p.1 p.2 ≤ r * q p.1 p.2 * h p.1 p.2 + D

variable {he} {D r x N : ℝ} {E h q X : ℝ → Y → ℝ} {A V : Set (ℝ × Y)}

/-- **The excess is bounded by the defect**, up to a barrier `X`. -/
theorem le_defect_of_le_metricLaplacian (hD : 1 ≤ D) (hr : 0 < r) (hN : N = 9 * D ^ 2)
    (hE : IsSmoothFunctionFamily E) (hh : IsSmoothFunctionFamily h) (hX : IsSmoothFunctionFamily X)
    (hX0 : ∀ t y, 0 ≤ X t y) (hXΔ : ∀ t y, metricLaplacian he X t y ≤ r / (2 * D) * X t y)
    (hA : IsCompact A) (hV : IsOpen V) (hVA : V ⊆ A) (hx : 0 ≤ x) (H : ∀ p ∈ A,
      IsExcessAt he D r E h q p) (hE4 : ∀ p ∈ A, E p.1 p.2 ≤ 4 * x)
    (hb : ∀ p ∈ A, p ∉ V → E p.1 p.2 ≤ X p.1 p.2) {p : ℝ × Y} (hp : p ∈ A) :
    E p.1 p.2 ≤ N * x * (h p.1 p.2 + N / r) + N + X p.1 p.2 := by
  have hN1 : 8 * D ≤ N ∧ 2 * D ^ 2 ≤ N ∧ 0 < N := by
    rw [hN]
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith
  have hpos {p : ℝ × Y} (hp : p ∈ A) : 0 ≤ h p.1 p.2 + N / r := by
    have h1 := (H p hp).neg_le
    rw [← mul_nonneg_iff_of_pos_left hr, mul_add, mul_div_cancel₀ _ hr.ne']
    linarith
  have f1 : IsSmoothFunctionFamily fun t y => N * x * h t y := hh.const_smul (N * x)
  have f2 : IsSmoothFunctionFamily fun (_ : ℝ) (_ : Y) => N * x * (N / r) + N := contMDiff_const
  have key := nonpos_of_metricLaplacian_pos he (((hE.sub f1).sub f2).sub hX) hA hV hVA
    (fun p hp hpV => ?_) (fun p hp h0 => ?_) hp
  · linarith
  · have h1 := mul_nonneg (mul_nonneg hN1.2.2.le hx) (hpos hp)
    linarith [hb p hp hpV]
  · have hpA := hVA hp
    obtain ⟨hq, -, hm, -, -, hΔE, hΔh⟩ := H p hpA
    rw [metricLaplacian_sub he ((hE.sub f1).sub f2) hX, metricLaplacian_sub he (hE.sub f1) f2,
      metricLaplacian_sub he hE f1, metricLaplacian_const_mul he hh, metricLaplacian_const,
      sub_zero]
    have h1 : 1 ≤ 2 * D * q p.1 p.2 := by
      by_contra! h2
      have h3 := mul_nonneg (mul_nonneg hN1.2.2.le hx) (hpos hpA)
      have h4 : 4 * x < N * x * (h p.1 p.2 + N / r) + N := by
        have h5 : 1 / 2 ≤ D * h p.1 p.2 := by linarith
        have h6 := mul_le_mul_of_nonneg_left h5 hx
        have h7 : 0 ≤ h p.1 p.2 := by nlinarith
        have h8 := mul_le_mul_of_nonneg_right hN1.1 (mul_nonneg hx h7)
        have h9 := mul_nonneg (mul_nonneg hN1.2.2.le hx) (div_nonneg hN1.2.2.le hr.le)
        linarith
      linarith [hE4 p hpA, hX0 p.1 p.2]
    set a := E p.1 p.2 - N * x * h p.1 p.2 - (N * x * (N / r) + N) - X p.1 p.2 with ha
    have h2 : E p.1 p.2 = a + N * x * h p.1 p.2 + (N * x * (N / r) + N) + X p.1 p.2 := by
      rw [ha]
      ring
    rw [h2] at hΔE
    have h3 : 0 < r * q p.1 p.2 := by
      refine mul_pos hr (pos_of_mul_pos_right (zero_lt_one.trans_le h1) (by positivity))
    have h4 : r / (2 * D) ≤ r * q p.1 p.2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have h5 := mul_le_mul_of_nonneg_right h4 (hX0 p.1 p.2)
    have h6 := hXΔ p.1 p.2
    have h7 := mul_le_mul_of_nonneg_left hΔh (mul_nonneg hN1.2.2.le hx)
    have h8 : D ≤ q p.1 p.2 * N := by nlinarith
    have h9 : r * q p.1 p.2 * (N * x * (N / r)) = N * x * (q p.1 p.2 * N) := by field_simp
    have h10 := mul_le_mul_of_nonneg_left h8 (mul_nonneg hN1.2.2.le hx)
    have h11 := mul_le_mul_of_nonneg_left h8 hr.le
    have h12 := mul_pos h3 h0
    linarith

theorem IsExcessAt.mono {p : ℝ × Y} {D' : ℝ} (h0 : IsExcessAt he D r E h q p) (hD : D ≤ D')
    (hr : 0 ≤ r) : IsExcessAt he D' r E h q p := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h0
  have hD0 : 0 ≤ D := h1.trans h2
  have h8 : 0 ≤ q p.1 p.2 + h p.1 p.2 := by
    by_contra! h9
    linarith [mul_nonpos_of_nonneg_of_nonpos hD0 h9.le]
  have h9 := mul_le_mul_of_nonneg_right hD hr
  exact ⟨h1, h2.trans hD, h3.trans (mul_le_mul_of_nonneg_right hD h8), by linarith, by linarith,
    by linarith, by linarith⟩

/-- The Laplacian of the smooth positive part of the excess. -/
theorem le_metricLaplacian_smoothPositivePart {k s : ℝ} (hE : IsSmoothFunctionFamily E) (hr : 0 ≤ r)
    (hs : 1 ≤ s) (hk : 0 ≤ k) {p : ℝ × Y} (H : IsExcessAt he D r E h q p) : -(3 * D * r * s) ≤
      metricLaplacian he (fun t y => smoothPositivePart (s * (E t y - k))) p.1 p.2 := by
  obtain ⟨hq, hqD, -, -, -, hΔ, -⟩ := H
  have hD : 0 ≤ D := hq.trans hqD
  have hs0 : 0 < s := by linarith
  have f1 : IsSmoothFunctionFamily fun (_ : ℝ) (_ : Y) => k := contMDiff_const
  have f2 : IsSmoothFunctionFamily fun t y => s * (E t y - k) := (hE.sub f1).const_smul s
  have h1 := mul_metricLaplacian_le_smoothPositivePart he f2 p.1 p.2
  rw [metricLaplacian_const_mul he (hE.sub f1), metricLaplacian_sub he hE f1, metricLaplacian_const,
    sub_zero] at h1
  refine le_trans ?_ h1
  set g := s * (E p.1 p.2 - k) with hg
  have hS := abs_le.1 (abs_lt_sqrt_one_add_sq g).le
  have hS0 := sqrt_one_add_sq_pos g
  have hS2 : √(1 + g ^ 2) ^ 2 = 1 + g ^ 2 := Real.sq_sqrt (by positivity)
  set S := √(1 + g ^ 2)
  have h2 : 0 ≤ 1 + g / S ∧ 1 + g / S ≤ 2 := by
    constructor
    · rw [← neg_le_iff_add_nonneg', le_div_iff₀ hS0]
      linarith
    · have : g / S ≤ 1 := (div_le_one hS0).2 hS.2
      linarith
  have h3 : -1 ≤ (1 + g / S) * g := by
    have h4 : (1 + g / S) * g = (g * S + g ^ 2) / S := by field_simp
    rw [h4, le_div_iff₀ hS0]
    nlinarith [mul_nonneg hS0.le (by linarith : 0 ≤ g + S)]
  have h4 : s * E p.1 p.2 = g + s * k := by rw [hg]; ring
  have h5 := mul_le_mul_of_nonneg_left hΔ (mul_nonneg h2.1 hs0.le)
  have h6 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hr hq)
  have h7 := mul_le_mul_of_nonneg_right h2.2 (by positivity : 0 ≤ s * (D * r))
  have h8 : 0 ≤ (1 + g / S) * (r * q p.1 p.2 * (s * k)) :=
    mul_nonneg h2.1 (mul_nonneg (mul_nonneg hr hq) (by positivity))
  have h9 : (1 + g / S) * s * (r * q p.1 p.2 * E p.1 p.2 - D * r) =
      r * q p.1 p.2 * ((1 + g / S) * g) + (1 + g / S) * (r * q p.1 p.2 * (s * k)) -
        (1 + g / S) * (s * (D * r)) := by
    linear_combination (1 + g / S) * r * q p.1 p.2 * h4
  have h10 : r * q p.1 p.2 ≤ r * D * s := by
    calc r * q p.1 p.2 ≤ r * D := by gcongr
      _ ≤ r * D * s := le_mul_of_one_le_right (by positivity) hs
  rw [← mul_assoc]
  linarith

variable [CompactSpace Y]

variable (he) in
/-- The barrier at a level of a function with compact support, inside a higher level. -/
theorem exists_smoothPositivePart_le_of_level {f : ℝ → Y → ℝ} (hf : IsSmoothFunctionFamily f)
    (hfc : HasCompactSupport fun p : ℝ × Y => f p.1 p.2) {B : Set (ℝ × Y)}
    (hfB : (tsupport fun p : ℝ × Y => f p.1 p.2) ⊆ B) {D : ℝ} (hD : 1 ≤ D) :
    ∃ Λ, 0 ≤ Λ ∧ ∀ r s, D ≤ r → s * D = 2 * r → ∀ E h q : ℝ → Y → ℝ, IsSmoothFunctionFamily E →
      IsSmoothFunctionFamily h → (∀ p ∈ B, IsExcessAt he D r E h q p) → ∀ p : ℝ × Y,
      0 < f p.1 p.2 → Λ ≤ f p.1 p.2 ^ 4 * √s → 0 ≤ E p.1 p.2 →
      (∀ q : ℝ × Y, 3 / 4 * f p.1 p.2 ≤ f q.1 q.2 → E q.1 q.2 ≤ 4 * E p.1 p.2) →
      ∀ q : ℝ × Y, 7 / 8 * f p.1 p.2 ≤ f q.1 q.2 →
        smoothPositivePart (s * (E q.1 q.2 - (9 * D ^ 2 + 1))) ≤
          36 * D * E p.1 p.2 * (r * |h q.1 q.2|) + (324 * D ^ 3 * E p.1 p.2 + 1) := by
  have hD0 : 0 < D := by linarith
  obtain ⟨δ, hδ, hX⟩ := exists_levelBarrier (he := fun _ : ℝ => he) (isFrameFamily_const he)
    (isCompact_singleton (x := (0 : ℝ))) hf hfc
  refine ⟨96 * D ^ 2 * (8 / δ) ^ 4, by positivity,
    fun r s hr hsr E h q hE hh H p hd hΛ hx hxN y hy => ?_⟩
  have hr0 : 0 < r := by linarith
  have hs1 : 1 ≤ s := by
    refine le_of_mul_le_mul_right ?_ hD0
    linarith
  have hs0 : 0 < s := by linarith
  set x := E p.1 p.2
  set d := f p.1 p.2
  have hdB {q : ℝ × Y} (hq : 3 / 4 * d ≤ f q.1 q.2) : q ∈ tsupport fun p : ℝ × Y => f p.1 p.2 :=
    subset_tsupport _ (ne_of_gt (by linarith))
  have hy' : 3 / 4 * d ≤ f y.1 y.2 := by linarith
  obtain ⟨hXs, hXΔ⟩ := hX 0 rfl s hs1 (4 * x) (3 / 4 * d) (by positivity) _ rfl
  have h1 := le_defect_of_le_metricLaplacian hD hr0 rfl hE hh hXs (fun _ _ => by positivity)
    (fun t y => (hXΔ t y).trans_eq (by
      congr 1
      rw [div_eq_div_iff (by norm_num) (by positivity)]
      linear_combination 2 * hsr))
    (hfc.isCompact.of_isClosed_subset (isClosed_le continuous_const hf.continuous)
      fun q (hq : 3 / 4 * d ≤ f q.1 q.2) => hdB hq)
    (isOpen_lt continuous_const hf.continuous : IsOpen {q : ℝ × Y | 3 / 4 * d < f q.1 q.2})
    (fun q (hq : _ < f q.1 q.2) => hq.le) hx (fun q hq => H q (hfB (hdB hq))) hxN
    (fun q hq hq' => by
      have h2 : f q.1 q.2 - 3 / 4 * d = 0 := sub_eq_zero.2 (le_antisymm (not_lt.1 hq') hq)
      simpa [h2] using hxN q hq) hy'
  have h2 : 4 * x * Real.exp (-(δ * √s * (f y.1 y.2 - 3 / 4 * d))) ≤ 1 := by
    refine le_trans ?_ (four_mul_mul_exp_le_one hδ hd hs1 le_rfl hΛ)
    have h4 : x ≤ D ^ 2 * s := by
      have h5 := (H p (hfB (hdB (by linarith)))).excess_le
      nlinarith
    have h5 : d / 8 ≤ f y.1 y.2 - 3 / 4 * d := by linarith
    gcongr
  have h3 : s * (9 * D ^ 2 * x * (h y.1 y.2 + 9 * D ^ 2 / r)) =
      18 * D * x * (r * h y.1 y.2 + 9 * D ^ 2) := by
    field_simp
    linear_combination 9 * x * (r * h y.1 y.2 + 9 * D ^ 2) * hsr
  have h4 : s * (E y.1 y.2 - (9 * D ^ 2 + 1)) ≤ 18 * D * x * (r * h y.1 y.2 + 9 * D ^ 2) := by
    rw [← h3]
    exact mul_le_mul_of_nonneg_left (by linarith) hs0.le
  have h5 : 0 ≤ r * h y.1 y.2 + 9 * D ^ 2 := by
    have h6 := (H y (hfB (hdB hy'))).neg_le
    nlinarith
  refine (smoothPositivePart_le (by positivity) h4).trans ?_
  have h6 : r * h y.1 y.2 ≤ r * |h y.1 y.2| := mul_le_mul_of_nonneg_left (le_abs_self _) hr0.le
  have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ 36 * D * x)
  linarith

variable [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]

variable (he) in
/-- The sharp bound at a point of a level set which is not too small, where the excess is comparable
with its maximum over the points of similar height. -/
theorem exists_le_sqrt_of_level {f : ℝ → Y → ℝ} (hf : IsSmoothFunctionFamily f)
    (hf1 : ∀ t y, f t y ≤ 1) (hfc : HasCompactSupport fun p : ℝ × Y => f p.1 p.2)
    {B : Set (ℝ × Y)} (hB : IsCompact B) (hfB : (tsupport fun p : ℝ × Y => f p.1 p.2) ⊆ B) {D : ℝ}
    (hD : 1 ≤ D) : ∃ K Λ, 0 < K ∧ 0 ≤ Λ ∧ ∀ r, K ≤ r → ∀ E h q : ℝ → Y → ℝ,
      IsSmoothFunctionFamily E → IsSmoothFunctionFamily h → (∀ p ∈ B, IsExcessAt he D r E h q p) →
      ∫ p in B, r * |h p.1 p.2| ∂(volume.prod (frameVolume e)) ≤ D → ∀ p : ℝ × Y, 0 < f p.1 p.2 →
      Λ ≤ f p.1 p.2 ^ 4 * √r → 0 ≤ E p.1 p.2 →
      (∀ q : ℝ × Y, 3 / 4 * f p.1 p.2 ≤ f q.1 q.2 → E q.1 q.2 ≤ 4 * E p.1 p.2) →
      E p.1 p.2 ≤ K * √r := by
  have hD0 : 0 < D := by linarith
  obtain ⟨Λ₁, hΛ₁, hX⟩ := exists_smoothPositivePart_le_of_level he hf hfc hfB hD
  obtain ⟨C, ρ₀, hC, hρ₀, Hm⟩ := exists_le_integral_level (he := fun _ : ℝ => he)
    (isFrameFamily_const he) (isCompact_singleton (x := (0 : ℝ))) hf hf1 hfc
  have hμ := isLocallyFiniteMeasure_frameVolume he
  set V := (volume.prod (frameVolume e)).real B
  have hV : 0 ≤ V := measureReal_nonneg
  obtain ⟨k, hk⟩ : ∃ k, k = 9 * D ^ 2 + 1 := ⟨_, rfl⟩
  have hk0 : 0 ≤ k := by rw [hk]; positivity
  obtain ⟨E', hEV⟩ : ∃ E', E' = 3 / 2 * D ^ 2 * (1 + 9 * D * V) := ⟨_, rfl⟩
  have hE' : 0 ≤ E' := by rw [hEV]; positivity
  set l := 48 * C * E' + 1
  have hl : 1 ≤ l := le_add_of_nonneg_left (by positivity)
  set ε := min ρ₀ (1 / (32 * C))
  have hε : 0 < ε := by positivity
  set Q := k + C * (1 + 0 ^ 2) * V + C * l * |2 * D ^ 2|
  have hQ : 0 ≤ Q := by positivity
  refine ⟨6 * (1 + Q) + D, D * (l ^ 2 / ε ^ 4 + Λ₁), by positivity, by positivity,
    fun r hr E h q hE hh H hi p hd hΛ hx hxN => ?_⟩
  have hrD : D ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  obtain ⟨s, hsr⟩ : ∃ s, s * D = 2 * r := ⟨2 * r / D, by field_simp⟩
  have hs1 : 1 ≤ s := by
    refine le_of_mul_le_mul_right ?_ hD0
    linarith
  have hs0 : 0 < s := by linarith
  have hΛ' : l ^ 2 / ε ^ 4 + Λ₁ ≤ f p.1 p.2 ^ 4 * √s := by
    have h1 : √r ≤ D * √s := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt hs0.le]
      nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg hd.le 4)
    exact le_of_mul_le_mul_left (by linarith) hD0
  have hle := hX r s hrD hsr E h q hE hh H p hd
    ((le_add_of_nonneg_left (by positivity)).trans hΛ') hx hxN
  rw [← hk] at hle
  set x := E p.1 p.2
  set d := f p.1 p.2
  have hdB : {q : ℝ × Y | 7 / 8 * d ≤ f q.1 q.2} ⊆ tsupport fun p : ℝ × Y => f p.1 p.2 :=
    fun q (hq : 7 / 8 * d ≤ f q.1 q.2) => subset_tsupport _ (ne_of_gt (by linarith))
  have hT : IsCompact {q : ℝ × Y | 7 / 8 * d ≤ f q.1 q.2} :=
    hfc.isCompact.of_isClosed_subset (isClosed_le continuous_const hf.continuous) hdB
  have fk : IsSmoothFunctionFamily fun (_ : ℝ) (_ : Y) => k := contMDiff_const
  have hg : IsSmoothFunctionFamily fun t y => s * (E t y - k) := (hE.sub fk).const_smul s
  have hu : IsSmoothFunctionFamily fun t y => smoothPositivePart (s * (E t y - k)) :=
    (isSmoothFunctionFamily_sqrt_one_add_sq hg).add hg
  have hI : ∫ q in {q : ℝ × Y | 7 / 8 * d ≤ f q.1 q.2}, smoothPositivePart (s * (E q.1 q.2 - k))
      ∂(volume.prod (frameVolume e)) ≤ 6 * (4 * x) * E' + V := by
    have h1 : Continuous fun q : ℝ × Y => 36 * D * x * (r * |h q.1 q.2|) :=
      continuous_const.mul (continuous_const.mul hh.continuous.abs)
    have h2 : Continuous fun q : ℝ × Y => 36 * D * x * (r * |h q.1 q.2|) +
        (324 * D ^ 3 * x + 1) := h1.add continuous_const
    refine (setIntegral_mono_on (hu.continuous.continuousOn.integrableOn_compact hT)
      (h2.continuousOn.integrableOn_compact hT) hT.measurableSet hle).trans ?_
    refine (setIntegral_mono_set (h2.continuousOn.integrableOn_compact hB)
      (.of_forall fun q => by positivity) (hdB.trans hfB).eventuallyLE).trans ?_
    rw [integral_add (h1.continuousOn.integrableOn_compact hB)
      (integrableOn_const hB.measure_lt_top.ne), integral_const_mul, setIntegral_const, smul_eq_mul]
    have h4 := mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 36 * D * x)
    rw [hEV]
    linarith
  set ρ := √(l / √s) with hρ
  have hq0 : 0 < √s := Real.sqrt_pos.2 hs0
  have hρ0 : 0 < ρ := Real.sqrt_pos.2 (by positivity)
  have hρ2 : ρ ^ 2 * √s = l := by
    rw [hρ, Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hq0.ne']
  have hρε := le_mul_of_level hd hs1 hε hρ2 (le_add_of_nonneg_right hΛ₁) hΛ'
  have key := Hm 0 rfl _ hu (fun t y => (smoothPositivePart_pos _).le) p d (2 * D ^ 2 * s ^ 2) 0
    (2 * (s * (4 * x)) + 1) ρ rfl hd (by positivity) le_rfl (by positivity) hρ0
    (hρε.trans (by gcongr; exact min_le_left _ _)) fun q hq => ⟨?_, ?_⟩
  · have h1 : C * (ρ / d) ≤ 1 / 32 := by
      have h2 : ρ / d ≤ 1 / (32 * C) :=
        (div_le_iff₀ hd).2 (hρε.trans (by gcongr; exact min_le_right _ _))
      have h3 := mul_le_mul_of_nonneg_left h2 hC.le
      have h4 : C * (1 / (32 * C)) = 1 / 32 := by field_simp
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 2 * (s * (4 * x)) + 1)
    have h3 := mul_le_mul_of_nonneg_left hI (by positivity : 0 ≤ C * ((ρ ^ 4)⁻¹ + 0 ^ 2))
    have h4 := two_mul_le_smoothPositivePart (s * (x - k))
    have h5 := le_eighth_of_mean_value (C := C) (D := 0) (k := k) (E := E') (V := V)
      (M := 4 * x) (B := 2 * D ^ 2) (l := l) (ρ := ρ) (r := s) (w := x - x / 8 - 1)
      hC.le hk0 hE' hV (by positivity) hs1 rfl (by linarith) hρ2 (by linarith)
    have h6 : x ≤ 3 * (1 + Q) * √s := by
      have h7 : 1 ≤ √s := Real.one_le_sqrt.2 hs1
      simp only [Q]
      linarith
    have h7 : √s ≤ 2 * √r := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt hr0.le]
      nlinarith
    have h8 := mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ 3 * (1 + Q))
    have h9 : 0 ≤ D * √r := by positivity
    linarith
  · refine smoothPositivePart_le (by positivity) (mul_le_mul_of_nonneg_left ?_ hs0.le)
    have h1 : 3 / 4 * d ≤ f q.1 q.2 := le_trans (by linarith) hq
    linarith [hxN q h1]
  · have h1 := le_metricLaplacian_smoothPositivePart (k := k) hE hr0.le hs1 hk0 (H q (hfB (hdB hq)))
    have h2 : 3 * D * r * s = 3 / 2 * D ^ 2 * s ^ 2 := by linear_combination -3 / 2 * D * s * hsr
    have h3 : 0 ≤ D ^ 2 * s ^ 2 := by positivity
    linarith

variable (he) in
/-- **The sharp bound of the excess** inside a compact set. -/
theorem exists_le_sqrt_of_le_metricLaplacian {A B : Set (ℝ × Y)} (hB : IsCompact B)
    (hA : IsCompact A) (hAB : A ⊆ interior B) (D : ℝ) : ∃ K, 0 < K ∧ ∀ r, K ≤ r →
      ∀ E h q : ℝ → Y → ℝ, IsSmoothFunctionFamily E → IsSmoothFunctionFamily h →
      (∀ p ∈ B, IsExcessAt he D r E h q p) →
      ∫ p in B, r * |h p.1 p.2| ∂(volume.prod (frameVolume e)) ≤ D →
      ∀ p ∈ A, E p.1 p.2 ≤ K * √r := by
  obtain ⟨f, hf, hf01, hfA, L, hL, hLB, hfL⟩ := exists_cutoff isOpen_interior hA hAB
  have hfT : tsupport (fun p : ℝ × Y => f p.1 p.2) ⊆ L :=
    closure_minimal (fun p hp => by_contra fun h => hp (hfL p h)) hL.isClosed
  have hLB' := hLB.trans interior_subset
  obtain ⟨D₁, hDD, hD1⟩ : ∃ D₁, D ≤ D₁ ∧ 1 ≤ D₁ := ⟨max D 1, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨K, Λ, hK, hΛ, hlevel⟩ := exists_le_sqrt_of_level he hf (fun t y => (hf01 t y).2)
    (hL.of_isClosed_subset (isClosed_tsupport _) hfT) hB (hfT.trans hLB') hD1
  refine ⟨K + D₁ * Λ, by positivity, fun r hr E h q hE hh H hi p hp => ?_⟩
  have hDΛ : 0 ≤ D₁ * Λ := by positivity
  have hr0 : 0 < r := by linarith
  have H' (p : ℝ × Y) (hp : p ∈ B) := (H p hp).mono hDD hr0.le
  have hpL : p ∈ L := by_contra fun h => by simpa [hfA p hp] using hfL p h
  obtain ⟨p₀, hp₀, hm⟩ := hL.exists_isMaxOn ⟨p, hpL⟩
    ((hf.continuous.pow 4).mul hE.continuous).continuousOn
  have hm' (q : ℝ × Y) (hq : q ∈ L) :
      f q.1 q.2 ^ 4 * E q.1 q.2 ≤ f p₀.1 p₀.2 ^ 4 * E p₀.1 p₀.2 := hm hq
  have h1 := hm' p hpL
  rw [hfA p hp, one_pow, one_mul] at h1
  refine h1.trans ?_
  obtain ⟨hd0, hd1⟩ := hf01 p₀.1 p₀.2
  have hκr : 0 ≤ K * √r := by positivity
  have hDr : 0 ≤ D₁ * Λ * √r := by positivity
  rcases le_or_gt (E p₀.1 p₀.2) 0 with hx | hx
  · linarith [mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hd0 4) hx]
  rcases le_or_gt (f p₀.1 p₀.2 ^ 4 * √r) Λ with hd | hd
  · have h2 := mul_le_mul_of_nonneg_left (H' p₀ (hLB' hp₀)).excess_le (pow_nonneg hd0 4)
    have h3 := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ D₁ * √r)
    have h4 : D₁ * √r * (f p₀.1 p₀.2 ^ 4 * √r) = f p₀.1 p₀.2 ^ 4 * (D₁ * r) := by
      linear_combination D₁ * f p₀.1 p₀.2 ^ 4 * Real.sq_sqrt hr0.le
    linarith
  have hd' : 0 < f p₀.1 p₀.2 := hd0.lt_of_ne' fun h => by
    rw [h] at hd
    norm_num at hd
    linarith
  have key := hlevel r (by linarith) E h q hE hh H' (hi.trans hDD) p₀ hd' hd.le hx.le
    fun q hq => ?_
  · have h2 := mul_le_of_le_one_left hx.le (pow_le_one₀ hd0 hd1 : f p₀.1 p₀.2 ^ 4 ≤ 1)
    linarith
  · rcases le_total (E q.1 q.2) 0 with h2 | h2
    · linarith
    have hqL : q ∈ L := by_contra fun h => by
      rw [hfL q h] at hq
      linarith
    have h3 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hq 4) h2
    have h4 : f p₀.1 p₀.2 ^ 4 * (81 / 256 * E q.1 q.2) ≤ f p₀.1 p₀.2 ^ 4 * E p₀.1 p₀.2 := by
      linarith [h3.trans (hm' q hqL)]
    linarith [le_of_mul_le_mul_left h4 (by positivity)]

end SeibergWitten.MovingPath
