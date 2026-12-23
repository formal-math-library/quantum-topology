/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.HeightShear

/-!
# The profiles of the two shears of a height exchange

In a wall chart in which the shadows of two strands are the lines `x₁ = 1` and `x₁ = -1`, with
heights `ζ₁ (x₀)` and `ζ₂ (x₀)`, the exchange of the heights of the two strands is made by two
vertical shears `z ↦ z + aᵢ x`.  This file constructs the two profiles `a₁`, `a₂`
(`Skein.KRel.IsWallChart.exists_exchange_profiles`): smooth functions on the surface which vanish
on the boundary and off the chart, are bounded, and over the segments `|x₀| ≤ 4` of the two
lines move the strands to the standard strands of heights `hc ± 2 w` (`a₁`) and to the exchanged
strands of heights `hc ± 4 w (1 / 2 - smoothTransition (1 - x₀²))` (`a₂`); the two profiles
agree outside the part `|x₀| < 1`, `|x₁| ≤ 2` of the chart.

Both are functions `ρ (v₀) (β (v₁ - 1) F (v₀) + β (v₁ + 1) G (v₀))` of the plane of the chart
(`planeProfile`), for a cut-off `ρ` equal to `1` on `[-4, 4]` and to `0` outside
`[-5, 5]` and a cut-off `β` with `β 0 = 1` which vanishes outside `(-1/2, 1/2)`; they are carried
to the surface by `Skein.KRel.IsWallChart.contMDiff_extend`.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.KRel

/-! ### The two cut-offs -/

/-- A cut-off of the line: `1` on `[-4, 4]`, `0` outside `[-5, 5]`. -/
private def longCutoff (x : ℝ) : ℝ :=
  Real.smoothTransition (5 - x) * Real.smoothTransition (5 + x)

/-- A cut-off of the line: `1` at `0`, `0` outside `(-1/2, 1/2)`. -/
private def shortCutoff (t : ℝ) : ℝ :=
  Real.smoothTransition (1 - 4 * (t * t))

private theorem contDiff_longCutoff : ContDiff ℝ ∞ longCutoff :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.add contDiff_id))

private theorem contDiff_shortCutoff : ContDiff ℝ ∞ shortCutoff :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul (contDiff_id.mul contDiff_id)))

private theorem longCutoff_nonneg (x : ℝ) : 0 ≤ longCutoff x :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

private theorem longCutoff_le_one (x : ℝ) : longCutoff x ≤ 1 :=
  mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)

private theorem longCutoff_of_abs_le {x : ℝ} (hx : |x| ≤ 4) : longCutoff x = 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  rw [longCutoff, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), mul_one]

private theorem longCutoff_of_lt_abs {x : ℝ} (hx : 5 < |x|) : longCutoff x = 0 := by
  rcases lt_abs.1 hx with h | h
  · rw [longCutoff, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · rw [longCutoff, Real.smoothTransition.zero_of_nonpos (x := 5 + x) (by linarith), mul_zero]

private theorem shortCutoff_nonneg (t : ℝ) : 0 ≤ shortCutoff t :=
  Real.smoothTransition.nonneg _

private theorem shortCutoff_le_one (t : ℝ) : shortCutoff t ≤ 1 :=
  Real.smoothTransition.le_one _

@[simp]
private theorem shortCutoff_zero : shortCutoff 0 = 1 := by
  simp [shortCutoff, Real.smoothTransition.one]

private theorem shortCutoff_of_le_abs {t : ℝ} (ht : 1 / 2 ≤ |t|) : shortCutoff t = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have h : 1 / 2 * (1 / 2) ≤ |t| * |t| := mul_self_le_mul_self (by norm_num) ht
  rw [abs_mul_abs_self] at h
  linarith

/-! ### The profile in the plane -/

/-- The function of the plane which is `F (v₀)` on the segment `|v₀| ≤ 4` of the line `v₁ = 1`
and `G (v₀)` on the segment `|v₀| ≤ 4` of the line `v₁ = -1`, cut off outside the box
`|v₀| ≤ 5`, `|v₁| ≤ 3/2`. -/
private def planeProfile (F G : ℝ → ℝ) (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  longCutoff (v 0) * (shortCutoff (v 1 - 1) * F (v 0) + shortCutoff (v 1 + 1) * G (v 0))

private theorem contDiff_planeProfile {F G : ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (hG : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ (planeProfile F G) := by
  have h0 : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) => v 0 := contDiff_piLp_apply (p := 2)
  have h1 : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) => v 1 := contDiff_piLp_apply (p := 2)
  exact (contDiff_longCutoff.comp h0).mul
    (((contDiff_shortCutoff.comp (h1.sub contDiff_const)).mul (hF.comp h0)).add
      ((contDiff_shortCutoff.comp (h1.add contDiff_const)).mul (hG.comp h0)))

/-- The profile vanishes outside the box `|v₀| ≤ 5`, `|v₁| ≤ 2`. -/
private theorem planeProfile_of_notMem {F G : ℝ → ℝ} {v : EuclideanSpace ℝ (Fin 2)}
    (hv : ¬(|v 0| ≤ 5 ∧ |v 1| ≤ 2)) : planeProfile F G v = 0 := by
  by_cases h0 : |v 0| ≤ 5
  · have h1 : 2 < |v 1| := not_le.1 fun h => hv ⟨h0, h⟩
    have h2 : 1 / 2 ≤ |v 1 - 1| := by
      rcases lt_abs.1 h1 with h | h
      · exact le_trans (by linarith) (le_abs_self _)
      · exact le_trans (by linarith) (neg_le_abs _)
    have h3 : 1 / 2 ≤ |v 1 + 1| := by
      rcases lt_abs.1 h1 with h | h
      · exact le_trans (by linarith) (le_abs_self _)
      · exact le_trans (by linarith) (neg_le_abs _)
    rw [planeProfile, shortCutoff_of_le_abs h2, shortCutoff_of_le_abs h3]
    ring
  · rw [planeProfile, longCutoff_of_lt_abs (not_le.1 h0), zero_mul]

private theorem hasCompactSupport_planeProfile (F G : ℝ → ℝ) :
    HasCompactSupport (planeProfile F G) := by
  have hK : IsCompact {v : EuclideanSpace ℝ (Fin 2) | |v 0| ≤ 5 ∧ |v 1| ≤ 2} := by
    have h0 : Continuous fun v : EuclideanSpace ℝ (Fin 2) => v 0 :=
      (contDiff_piLp_apply (𝕜 := ℝ) (n := 0) (p := 2)).continuous
    have h1 : Continuous fun v : EuclideanSpace ℝ (Fin 2) => v 1 :=
      (contDiff_piLp_apply (𝕜 := ℝ) (n := 0) (p := 2)).continuous
    refine Metric.isCompact_of_isClosed_isBounded
      ((isClosed_le h0.abs continuous_const).inter (isClosed_le h1.abs continuous_const)) ?_
    refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 7)).subset ?_
    rintro v ⟨hv0, hv1⟩
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs,
      Real.norm_eq_abs]
    refine (Real.sqrt_le_sqrt (?_ : |v 0| ^ 2 + |v 1| ^ 2 ≤ 7 ^ 2)).trans
      (by rw [Real.sqrt_sq (by norm_num)])
    nlinarith [abs_nonneg (v 0), abs_nonneg (v 1)]
  exact HasCompactSupport.intro hK fun v hv => planeProfile_of_notMem hv

/-- The profile on the upper line. -/
private theorem planeProfile_of_eq_one (F G : ℝ → ℝ) {v : EuclideanSpace ℝ (Fin 2)}
    (h0 : |v 0| ≤ 4) (h1 : v 1 = 1) : planeProfile F G v = F (v 0) := by
  rw [planeProfile, longCutoff_of_abs_le h0, h1, sub_self, shortCutoff_zero,
    shortCutoff_of_le_abs (by norm_num)]
  ring

/-- The profile on the lower line. -/
private theorem planeProfile_of_eq_neg_one (F G : ℝ → ℝ) {v : EuclideanSpace ℝ (Fin 2)}
    (h0 : |v 0| ≤ 4) (h1 : v 1 = -1) : planeProfile F G v = G (v 0) := by
  rw [planeProfile, longCutoff_of_abs_le h0, h1, neg_add_cancel, shortCutoff_zero,
    shortCutoff_of_le_abs (by norm_num)]
  ring

/-- The profile is bounded by a common bound of the two functions on `[-5, 5]`. -/
private theorem abs_planeProfile_le {F G : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hF : ∀ x ∈ Icc (-5 : ℝ) 5, |F x| ≤ M) (hG : ∀ x ∈ Icc (-5 : ℝ) 5, |G x| ≤ M)
    (v : EuclideanSpace ℝ (Fin 2)) : |planeProfile F G v| ≤ M := by
  by_cases h0 : |v 0| ≤ 5
  · have hx : v 0 ∈ Icc (-5 : ℝ) 5 := abs_le.1 h0
    -- at most one of the two short cut-offs does not vanish
    have hβ : shortCutoff (v 1 - 1) * |F (v 0)| + shortCutoff (v 1 + 1) * |G (v 0)| ≤ M := by
      by_cases h1 : 0 ≤ v 1
      · rw [shortCutoff_of_le_abs (t := v 1 + 1) (le_trans (by linarith) (le_abs_self _)),
          zero_mul, add_zero]
        exact (mul_le_of_le_one_left (abs_nonneg _) (shortCutoff_le_one _)).trans (hF _ hx)
      · rw [shortCutoff_of_le_abs (t := v 1 - 1) (le_trans (by linarith) (neg_le_abs _)),
          zero_mul, zero_add]
        exact (mul_le_of_le_one_left (abs_nonneg _) (shortCutoff_le_one _)).trans (hG _ hx)
    rw [planeProfile, abs_mul, abs_of_nonneg (longCutoff_nonneg _)]
    refine (mul_le_of_le_one_left (abs_nonneg _) (longCutoff_le_one _)).trans
      ((abs_add_le _ _).trans ?_)
    rwa [abs_mul, abs_mul, abs_of_nonneg (shortCutoff_nonneg _),
      abs_of_nonneg (shortCutoff_nonneg _)]
  · rw [planeProfile_of_notMem fun h => h0 h.1, abs_zero]
    exact hM

/-- Two profiles whose functions agree outside `(-1, 1)` agree outside the box `|v₀| < 1`,
`|v₁| ≤ 2`. -/
private theorem planeProfile_congr {F G F' G' : ℝ → ℝ} (hF : ∀ x, 1 ≤ |x| → F x = F' x)
    (hG : ∀ x, 1 ≤ |x| → G x = G' x) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : planeProfile F G v ≠ planeProfile F' G' v) : |v 0| < 1 ∧ |v 1| ≤ 2 := by
  refine ⟨not_le.1 fun h => hv ?_, not_lt.1 fun h => hv ?_⟩
  · rw [planeProfile, planeProfile, hF _ h, hG _ h]
  · rw [planeProfile_of_notMem fun h' => not_le.2 h h'.2,
      planeProfile_of_notMem fun h' => not_le.2 h h'.2]

/-! ### The profiles on the surface -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- The profiles of the two shears in a wall chart: smooth functions `a₁`, `a₂` on
the surface, zero on the boundary and off the chart, bounded by `M`, which
over the segments `|x₀| ≤ 4` of the lines `x₁ = 1`, `x₁ = -1` are the differences between the
heights of the standard strands (`a₁`), of the exchanged strands (`a₂`), rescaled by
`ζ ↦ hc + 4 w ζ`, and the heights `ζ₁`, `ζ₂`; they differ only over `|x₀| < 1`. -/
theorem IsWallChart.exists_exchange_profiles [T2Space S] {o : Manifold.Orientation I S}
    {W : Set S} {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ} (hψ : IsWallChart o W e ψ)
    {ζ₁ ζ₂ : ℝ → ℝ} (hζ₁ : ContDiff ℝ ∞ ζ₁) (hζ₂ : ContDiff ℝ ∞ ζ₂) (hc : ℝ) {w M : ℝ}
    (hw : 0 ≤ w) (hM₁ : ∀ x ∈ Icc (-5 : ℝ) 5, |hc - ζ₁ x| + 2 * w ≤ M)
    (hM₂ : ∀ x ∈ Icc (-5 : ℝ) 5, |hc - ζ₂ x| + 2 * w ≤ M) :
    ∃ a₁ a₂ : S → ℝ, ContMDiff I 𝓘(ℝ) ∞ a₁ ∧ ContMDiff I 𝓘(ℝ) ∞ a₂ ∧
      (∀ x ∈ I.boundary S, a₁ x = 0) ∧ (∀ x ∈ I.boundary S, a₂ x = 0) ∧
      (∀ x, x ∉ e.source → a₁ x = 0 ∧ a₂ x = 0) ∧
      (∀ x, |a₁ x| ≤ M) ∧ (∀ x, |a₂ x| ≤ M) ∧
      (∀ x ∈ e.source, |e x 0| ≤ 4 → e x 1 = 1 → a₁ x = hc + 2 * w - ζ₁ (e x 0) ∧
        a₂ x = hc + 4 * w * (1 / 2 - Real.smoothTransition (1 - e x 0 * e x 0)) - ζ₁ (e x 0)) ∧
      (∀ x ∈ e.source, |e x 0| ≤ 4 → e x 1 = -1 → a₁ x = hc - 2 * w - ζ₂ (e x 0) ∧
        a₂ x = hc - 4 * w * (1 / 2 - Real.smoothTransition (1 - e x 0 * e x 0)) - ζ₂ (e x 0)) ∧
      ∀ x, a₁ x ≠ a₂ x → x ∈ e.source ∧ |e x 0| < 1 ∧ |e x 1| ≤ 2 := by
  -- the four functions of the first coordinate
  set F₁ : ℝ → ℝ := fun x => hc + 2 * w - ζ₁ x with hF₁
  set G₁ : ℝ → ℝ := fun x => hc - 2 * w - ζ₂ x with hG₁
  set F₂ : ℝ → ℝ := fun x => hc + 4 * w * (1 / 2 - Real.smoothTransition (1 - x * x)) - ζ₁ x
    with hF₂
  set G₂ : ℝ → ℝ := fun x => hc - 4 * w * (1 / 2 - Real.smoothTransition (1 - x * x)) - ζ₂ x
    with hG₂
  have hsT : ContDiff ℝ ∞ fun x : ℝ => Real.smoothTransition (1 - x * x) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.mul contDiff_id))
  have hcF₁ : ContDiff ℝ ∞ F₁ := contDiff_const.sub hζ₁
  have hcG₁ : ContDiff ℝ ∞ G₁ := contDiff_const.sub hζ₂
  have hcF₂ : ContDiff ℝ ∞ F₂ :=
    (contDiff_const.add (contDiff_const.mul (contDiff_const.sub hsT))).sub hζ₁
  have hcG₂ : ContDiff ℝ ∞ G₂ :=
    (contDiff_const.sub (contDiff_const.mul (contDiff_const.sub hsT))).sub hζ₂
  have hM : 0 ≤ M :=
    le_trans (add_nonneg (abs_nonneg _) (by linarith)) (hM₁ 0 ⟨by norm_num, by norm_num⟩)
  -- the bounds
  have hhalf : ∀ x : ℝ, |1 / 2 - Real.smoothTransition (1 - x * x)| ≤ 1 / 2 := fun x =>
    abs_le.2 ⟨by linarith [Real.smoothTransition.le_one (1 - x * x)],
      by linarith [Real.smoothTransition.nonneg (1 - x * x)]⟩
  have hbF₁ : ∀ x ∈ Icc (-5 : ℝ) 5, |F₁ x| ≤ M := fun x hx => by
    have h : F₁ x = (hc - ζ₁ x) + 2 * w := by rw [hF₁]; ring
    rw [h]
    exact (abs_add_le _ _).trans (by rw [abs_of_nonneg (by linarith : 0 ≤ 2 * w)]; exact hM₁ x hx)
  have hbG₁ : ∀ x ∈ Icc (-5 : ℝ) 5, |G₁ x| ≤ M := fun x hx => by
    have h : G₁ x = (hc - ζ₂ x) + -(2 * w) := by rw [hG₁]; ring
    rw [h]
    exact (abs_add_le _ _).trans
      (by rw [abs_neg, abs_of_nonneg (by linarith : 0 ≤ 2 * w)]; exact hM₂ x hx)
  have hbF₂ : ∀ x ∈ Icc (-5 : ℝ) 5, |F₂ x| ≤ M := fun x hx => by
    have h : F₂ x = (hc - ζ₁ x) + 4 * w * (1 / 2 - Real.smoothTransition (1 - x * x)) := by
      rw [hF₂]; ring
    rw [h]
    refine (abs_add_le _ _).trans (le_trans (add_le_add le_rfl ?_) (hM₁ x hx))
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 4 * w)]
    nlinarith [hhalf x, abs_nonneg (1 / 2 - Real.smoothTransition (1 - x * x))]
  have hbG₂ : ∀ x ∈ Icc (-5 : ℝ) 5, |G₂ x| ≤ M := fun x hx => by
    have h : G₂ x = (hc - ζ₂ x) + -(4 * w * (1 / 2 - Real.smoothTransition (1 - x * x))) := by
      rw [hG₂]; ring
    rw [h]
    refine (abs_add_le _ _).trans (le_trans (add_le_add le_rfl ?_) (hM₂ x hx))
    rw [abs_neg, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 4 * w)]
    nlinarith [hhalf x, abs_nonneg (1 / 2 - Real.smoothTransition (1 - x * x))]
  -- the two pairs of functions agree outside `(-1, 1)`
  have hzero : ∀ x : ℝ, 1 ≤ |x| → Real.smoothTransition (1 - x * x) = 0 := fun x hx => by
    refine Real.smoothTransition.zero_of_nonpos ?_
    have h : 1 * 1 ≤ |x| * |x| := mul_self_le_mul_self zero_le_one hx
    rw [abs_mul_abs_self] at h
    linarith
  have hFF : ∀ x, 1 ≤ |x| → F₁ x = F₂ x := fun x hx => by
    rw [hF₁, hF₂]
    simp only [hzero x hx]
    ring
  have hGG : ∀ x, 1 ≤ |x| → G₁ x = G₂ x := fun x hx => by
    rw [hG₁, hG₂]
    simp only [hzero x hx]
    ring
  obtain ⟨hs₁, hb₁⟩ := hψ.contMDiff_extend (contDiff_planeProfile hcF₁ hcG₁)
    (hasCompactSupport_planeProfile F₁ G₁)
  obtain ⟨hs₂, hb₂⟩ := hψ.contMDiff_extend (contDiff_planeProfile hcF₂ hcG₂)
    (hasCompactSupport_planeProfile F₂ G₂)
  refine ⟨(e.source).indicator fun y => planeProfile F₁ G₁ (e y),
    (e.source).indicator fun y => planeProfile F₂ G₂ (e y), hs₁, hs₂, hb₁, hb₂,
    fun x hx => ⟨indicator_of_notMem hx _, indicator_of_notMem hx _⟩,
    fun x => ?_, fun x => ?_, fun x hx h0 h1 => ?_, fun x hx h0 h1 => ?_, fun x hne => ?_⟩
  · by_cases hx : x ∈ e.source
    · rw [indicator_of_mem hx]
      exact abs_planeProfile_le hM hbF₁ hbG₁ _
    · rw [indicator_of_notMem hx, abs_zero]
      exact hM
  · by_cases hx : x ∈ e.source
    · rw [indicator_of_mem hx]
      exact abs_planeProfile_le hM hbF₂ hbG₂ _
    · rw [indicator_of_notMem hx, abs_zero]
      exact hM
  · rw [indicator_of_mem hx, indicator_of_mem hx, planeProfile_of_eq_one _ _ h0 h1,
      planeProfile_of_eq_one _ _ h0 h1]
    exact ⟨rfl, rfl⟩
  · rw [indicator_of_mem hx, indicator_of_mem hx, planeProfile_of_eq_neg_one _ _ h0 h1,
      planeProfile_of_eq_neg_one _ _ h0 h1]
    exact ⟨rfl, rfl⟩
  · have hx : x ∈ e.source := by
      by_contra hx
      exact hne (by rw [indicator_of_notMem hx, indicator_of_notMem hx])
    rw [indicator_of_mem hx, indicator_of_mem hx] at hne
    exact ⟨hx, planeProfile_congr hFF hGG hne⟩

end Skein.KRel
