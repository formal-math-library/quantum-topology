/-
Squeezing a cube onto a thin neighbourhood of the skeleton of a tube.
-/
import Canon.Lemmas.StandardForms.SkeinBaseChange.Proofs.Recolour.Profiles
import Canon.Lemmas.StandardForms.SkeinBaseChange.Proofs.Recolour.TubeCharts

/-!
# Squeezes

Space is carried into any open set around the skeleton of a tube by an injective map that keeps the
orientation, is a translation of the first and a profile of the second coordinate at the lowest
and highest heights of the collared cube, and shrinks the two towards the axis in between.

## Main definitions

* `StandardForms.SkeinBaseChange.IsSqueeze`: what such a map satisfies.

## Main results

* `StandardForms.SkeinBaseChange.exists_squeeze`: they exist.
-/

open Set Function Filter RibbonGraphB
open LatticeConjectures.Skein
open scoped ContDiff Topology

noncomputable section

namespace StandardForms.SkeinBaseChange

/-- The map `Q` carries space into `U`, and the collared cube over the middle heights into `V`,
with the profile `prof` across at the lowest and highest heights. -/
structure IsSqueeze (U V : Set (ℝ × ℝ × ℝ)) (prof : ℝ → ℝ)
    (Q : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ Q
  injective : Function.Injective Q
  mem : ∀ p, Q p ∈ U
  det_pos : ∀ {L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ}, 0 < det3 (L (1, 0, 0)) (L (0, 1, 0)) (L (0, 0, 1)) →
    ∀ p, 0 < det3 (L (fderiv ℝ Q p (1, 0, 0))) (L (fderiv ℝ Q p (0, 1, 0)))
      (L (fderiv ℝ Q p (0, 0, 1)))
  ends : ∀ p ∈ collaredCube (1 / 64), p.2.2 ≤ 17 / 64 ∨ 47 / 64 ≤ p.2.2 →
    Q p = (p.1 - 1 / 2, prof p.2.1 - 1 / 2, p.2.2)
  thick : ∀ p ∈ collaredCube (1 / 64), (Q p).1 ∈ Icc (-(1 / 2) : ℝ) (1 / 2) ∧
    (Q p).2.1 ∈ Icc (-(3 / 8) : ℝ) (3 / 8) ∧ (Q p).2.2 = p.2.2
  middle : ∀ p ∈ collaredCube (1 / 64), p.2.2 ∈ Icc (9 / 32 : ℝ) (23 / 32) → Q p ∈ V
  axis : ∀ z ∈ Icc (-(1 / 64) : ℝ) (65 / 64), Q (1 / 2, 1 / 2, z) = (0, 0, z) ∧
    fderiv ℝ Q (1 / 2, 1 / 2, z) (0, 0, 1) = (0, 0, 1) ∧
    ∃ l > (0 : ℝ), fderiv ℝ Q (1 / 2, 1 / 2, z) (1, 0, 0) = (l, 0, 0)

/-- A point of the line pulled to an interval is at most as far from it as the point sticks
out. -/
private theorem dist_projIcc_lt {x a b δ : ℝ} (hab : a ≤ b) (h : x ∈ Ioo (a - δ) (b + δ))
    (hδ : 0 < δ) : |x - max a (min b x)| < δ := by
  rw [abs_lt]
  rcases le_or_gt x a with h1 | h1
  · rw [min_eq_right (h1.trans hab), max_eq_left h1]
    constructor <;> linarith [h.1]
  · rcases le_or_gt x b with h2 | h2
    · rw [min_eq_right h2, max_eq_right h1.le]
      constructor <;> linarith
    · rw [min_eq_left h2.le, max_eq_right hab]
      constructor <;> linarith [h.2]

/-- **Squeezes exist.** -/
theorem exists_squeeze {U V : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U) (hV : IsOpen V)
    (hKU : tubeSkeleton ⊆ U)
    (hV₀ : (fun z => ((0 : ℝ), (0 : ℝ), z)) '' Icc (9 / 32) (23 / 32) ⊆ V) (hVU : V ⊆ U)
    {prof : ℝ → ℝ} (hprof : ContDiff ℝ ∞ prof) (hprof' : ∀ t, 0 < deriv prof t)
    (hprofI : ∀ t, prof t ∈ Ioo (1 / 8 : ℝ) (7 / 8)) (hhalf : prof (1 / 2) = 1 / 2) :
    ∃ Q, IsSqueeze U V prof Q := by
  obtain ⟨δ₀, hδ₀, hthickU⟩ := isCompact_tubeSkeleton.exists_thickening_subset_open hU hKU
  obtain ⟨δ₁, hδ₁, hthickV⟩ := (isCompact_Icc.image (by fun_prop :
    Continuous fun z : ℝ => ((0 : ℝ), (0 : ℝ), z))).exists_thickening_subset_open hV hV₀
  set δ := min (δ₀ / 2) (1 / 4) with hδdef
  have hδ : 0 < δ := lt_min (half_pos hδ₀) (by norm_num)
  have hδ0 : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀)
  have hδ4 : δ ≤ 1 / 4 := min_le_right _ _
  set ρ := min 1 (δ₁ / 2) with hρdef
  have hρ : 0 < ρ := lt_min one_pos (half_pos hδ₁)
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  have hρV : ρ < δ₁ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ₁)
  obtain ⟨f, hf, hf', hfe, hfr⟩ := exists_boundedProfile (m := (1 : ℝ)) (k := -(1 / 2)) (a := 0)
    (b := 1) one_pos zero_le_one hδ
  obtain ⟨W, hW, hW', hWe, hWr⟩ := exists_boundedProfile (m := (1 : ℝ)) (k := 0)
    (a := -(1 / 64) - δ / 2) (b := 65 / 64 + δ / 2) one_pos (by linarith) (half_pos hδ)
  set w : ℝ → ℝ := fun z => 1 - (1 - ρ) *
    (smoothStep (17 / 64) (18 / 64) z * (1 - smoothStep (46 / 64) (47 / 64) z)) with hw
  have hws : ContDiff ℝ ∞ w := contDiff_const.sub (contDiff_const.mul
    ((contDiff_smoothStep _ _).mul (contDiff_const.sub (contDiff_smoothStep _ _))))
  have hwI : ∀ z, w z ∈ Icc ρ 1 := fun z => by
    have h1 : 0 ≤ smoothStep (17 / 64) (18 / 64) z * (1 - smoothStep (46 / 64) (47 / 64) z) :=
      mul_nonneg (smoothStep_nonneg _ _ _) (sub_nonneg.2 (smoothStep_le_one _ _ _))
    have h2 : smoothStep (17 / 64) (18 / 64) z * (1 - smoothStep (46 / 64) (47 / 64) z) ≤ 1 :=
      mul_le_one₀ (smoothStep_le_one _ _ _) (sub_nonneg.2 (smoothStep_le_one _ _ _))
        (sub_le_self _ (smoothStep_nonneg _ _ _))
    constructor <;> simp only [hw] <;> nlinarith
  have hw1 : ∀ z, z ≤ 17 / 64 ∨ 47 / 64 ≤ z → w z = 1 := by
    rintro z (h | h)
    · simp [hw, smoothStep_of_le (show (17 / 64 : ℝ) < 18 / 64 by norm_num) h]
    · simp [hw, smoothStep_of_ge (show (46 / 64 : ℝ) < 47 / 64 by norm_num) h]
  have hwρ : ∀ z ∈ Icc (9 / 32 : ℝ) (23 / 32), w z = ρ := fun z hz => by
    simp only [hw, smoothStep_of_ge (show (17 / 64 : ℝ) < 18 / 64 by norm_num)
      (show 18 / 64 ≤ z by linarith [hz.1]),
      smoothStep_of_le (show (46 / 64 : ℝ) < 47 / 64 by norm_num)
        (show z ≤ 46 / 64 by linarith [hz.2])]
    ring
  set g : ℝ → ℝ := fun y => prof y - 1 / 2 with hg
  set Q : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p =>
    (w (W p.2.2) * f p.1, w (W p.2.2) * g p.2.1, W p.2.2) with hQ
  have hWid : ∀ z ∈ Icc (-(1 / 64) - δ / 2) (65 / 64 + δ / 2), W z = z := fun z hz => by
    rw [hWe z hz]; ring
  have hfid : ∀ x ∈ Icc (0 : ℝ) 1, f x = x - 1 / 2 := fun x hx => by
    rw [hfe x hx]; ring
  have hd : ∀ p : ℝ × ℝ × ℝ, ∃ l₁ l₂ : ℝ, (∀ a b c : ℝ, fderiv ℝ Q p (a, b, c) =
      (w (W p.2.2) * deriv f p.1 * a + l₁ * f p.1 * c,
        w (W p.2.2) * deriv prof p.2.1 * b + l₂ * g p.2.1 * c, deriv W p.2.2 * c)) := by
    intro p
    have hx : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.1) _ p := hasFDerivAt_fst (𝕜 := ℝ)
    have hy : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.1) _ p :=
      (hasFDerivAt_fst (𝕜 := ℝ)).comp p (hasFDerivAt_snd (𝕜 := ℝ))
    have hz : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.2) _ p :=
      (hasFDerivAt_snd (𝕜 := ℝ)).comp p (hasFDerivAt_snd (𝕜 := ℝ))
    have hWz := (hW.differentiable (by simp) p.2.2).hasDerivAt.comp_hasFDerivAt p hz
    have hwz := (hws.differentiable (by simp) (W p.2.2)).hasDerivAt.comp_hasFDerivAt p hWz
    have hfx := (hf.differentiable (by simp) p.1).hasDerivAt.comp_hasFDerivAt p hx
    have hgy := ((hprof.differentiable (by simp) p.2.1).hasDerivAt.sub_const
      (1 / 2)).comp_hasFDerivAt p hy
    have h : HasFDerivAt Q _ p := (hwz.mul hfx).prodMk ((hwz.mul hgy).prodMk hWz)
    refine ⟨deriv w (W p.2.2) * deriv W p.2.2, deriv w (W p.2.2) * deriv W p.2.2, fun a b c => ?_⟩
    rw [h.fderiv]
    simp [hg]
    constructor <;> ring
  refine ⟨Q, ?_, ?_, fun p => ?_, fun {L} hL p => ?_, fun p hp hz => ?_, fun p hp => ?_,
    fun p hp hz => ?_, fun z hz => ?_⟩
  · exact ((hws.comp (hW.comp (contDiff_snd.comp contDiff_snd))).mul (hf.comp contDiff_fst)).prodMk
      (((hws.comp (hW.comp (contDiff_snd.comp contDiff_snd))).mul
        ((hprof.comp (contDiff_fst.comp contDiff_snd)).sub contDiff_const)).prodMk
          (hW.comp (contDiff_snd.comp contDiff_snd)))
  · intro p p' h
    simp only [hQ, hg, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    rw [h3] at h1 h2
    have hw0 : w (W p'.2.2) ≠ 0 := (lt_of_lt_of_le hρ (hwI _).1).ne'
    exact Prod.ext ((strictMono_of_deriv_pos hf').injective (mul_left_cancel₀ hw0 h1))
      (Prod.ext ((strictMono_of_deriv_pos hprof').injective
        (sub_left_injective (mul_left_cancel₀ hw0 h2)))
        ((strictMono_of_deriv_pos hW').injective h3))
  · -- the image lies in `U`
    obtain ⟨hw0, hw1'⟩ := hwI (W p.2.2)
    have hwpos := lt_of_lt_of_le hρ hw0
    have h1 : w (W p.2.2) * f p.1 ∈ Ioo (-(1 / 2) - δ) (1 / 2 + δ) := by
      obtain ⟨hl, hr⟩ := hfr p.1
      constructor <;> nlinarith
    have h2 : w (W p.2.2) * g p.2.1 ∈ Icc (-(3 / 8) : ℝ) (3 / 8) := by
      obtain ⟨hl, hr⟩ := hprofI p.2.1
      constructor <;> simp only [hg] <;> nlinarith
    have h3 : W p.2.2 ∈ Ioo (-(1 / 64) - δ) (65 / 64 + δ) := by
      obtain ⟨hl, hr⟩ := hWr p.2.2
      constructor <;> linarith
    by_cases hm : W p.2.2 ∈ Icc (9 / 32 : ℝ) (23 / 32)
    · refine hVU (hthickV (Metric.mem_thickening_iff.2 ⟨(0, 0, W p.2.2), ⟨_, hm, rfl⟩, ?_⟩))
      obtain ⟨hl, hr⟩ := hfr p.1
      obtain ⟨hl', hr'⟩ := hprofI p.2.1
      simp only [hQ, hg, Prod.dist_eq, Real.dist_eq, sub_zero, sub_self, abs_zero, hwρ _ hm]
      refine max_lt (abs_lt.2 ⟨by nlinarith, by nlinarith⟩)
        (max_lt (abs_lt.2 ⟨by nlinarith, by nlinarith⟩) hδ₁)
    · rcases not_and_or.1 hm with hm | hm <;> rw [not_le] at hm
      · refine hthickU (Metric.mem_thickening_iff.2 ⟨(max (-(1 / 2)) (min (1 / 2)
          (w (W p.2.2) * f p.1)), w (W p.2.2) * g p.2.1, max (-(1 / 64)) (min (9 / 32) (W p.2.2))),
          .inl ⟨⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩, h2,
            .inl ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩, ?_⟩)
        simp only [hQ, Prod.dist_eq, Real.dist_eq, sub_self, abs_zero]
        exact max_lt ((dist_projIcc_lt (by norm_num) h1 hδ).trans hδ0)
          (max_lt hδ₀ ((dist_projIcc_lt (by norm_num) ⟨h3.1, by linarith⟩ hδ).trans hδ0))
      · refine hthickU (Metric.mem_thickening_iff.2 ⟨(max (-(1 / 2)) (min (1 / 2)
          (w (W p.2.2) * f p.1)), w (W p.2.2) * g p.2.1, max (23 / 32) (min (65 / 64) (W p.2.2))),
          .inl ⟨⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩, h2,
            .inr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩, ?_⟩)
        simp only [hQ, Prod.dist_eq, Real.dist_eq, sub_self, abs_zero]
        exact max_lt ((dist_projIcc_lt (by norm_num) h1 hδ).trans hδ0)
          (max_lt hδ₀ ((dist_projIcc_lt (by norm_num) ⟨by linarith, h3.2⟩ hδ).trans hδ0))
  · -- the orientation
    obtain ⟨l₁, l₂, hD⟩ := hd p
    have hsum : ∀ a b c : ℝ, L (a, b, c) = a • L (1, 0, 0) + b • L (0, 1, 0) + c • L (0, 0, 1) :=
      fun a b c => by rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]; simp
    rw [hD, hD, hD, hsum, hsum (_ + _), hsum _ _ (deriv W p.2.2 * (1 : ℝ))]
    have hp1 := mul_pos (mul_pos (lt_of_lt_of_le hρ (hwI (W p.2.2)).1) (hf' p.1))
      (mul_pos (mul_pos (lt_of_lt_of_le hρ (hwI (W p.2.2)).1) (hprof' p.2.1)) (hW' p.2.2))
    refine lt_of_lt_of_eq (mul_pos hp1 hL) ?_
    simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      mul_zero, add_zero, zero_add, mul_one]
    ring
  · obtain ⟨hx, -, h3⟩ := hp
    have hWz : W p.2.2 = p.2.2 := hWid _ ⟨by linarith [h3.1], by linarith [h3.2]⟩
    simp only [hQ, hg, hWz, hw1 _ hz, hfid _ hx, one_mul]
  · obtain ⟨hx, -, h3⟩ := hp
    obtain ⟨hl, hr⟩ := hprofI p.2.1
    obtain ⟨hw0, hw1'⟩ := hwI (W p.2.2)
    have hWz : W p.2.2 = p.2.2 := hWid _ ⟨by linarith [h3.1], by linarith [h3.2]⟩
    refine ⟨?_, ?_, hWz⟩
    · show w (W p.2.2) * f p.1 ∈ _
      rw [hfid _ hx]
      constructor <;> nlinarith [hx.1, hx.2]
    · show w (W p.2.2) * g p.2.1 ∈ _
      constructor <;> simp only [hg] <;> nlinarith
  · obtain ⟨hx, -, h3⟩ := hp
    obtain ⟨hl, hr⟩ := hprofI p.2.1
    have hWz : W p.2.2 = p.2.2 := hWid _ ⟨by linarith [h3.1], by linarith [h3.2]⟩
    refine hthickV (Metric.mem_thickening_iff.2 ⟨(0, 0, p.2.2), ⟨_, hz, rfl⟩, ?_⟩)
    simp only [hQ, hg, Prod.dist_eq, Real.dist_eq, sub_zero, hWz, sub_self, abs_zero, hwρ _ hz,
      hfid _ hx]
    exact max_lt (abs_lt.2 ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩)
      (max_lt (abs_lt.2 ⟨by nlinarith, by nlinarith⟩) hδ₁)
  · have hzI : z ∈ Ioo (-(1 / 64) - δ / 2) (65 / 64 + δ / 2) :=
      ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hWz : W z = z := hWid _ (Ioo_subset_Icc_self hzI)
    have hdW : deriv W z = 1 := by
      rw [(show W =ᶠ[𝓝 z] id by
        filter_upwards [Ioo_mem_nhds hzI.1 hzI.2] with u hu using
          hWid u (Ioo_subset_Icc_self hu)).deriv_eq]
      simp
    have hf0 : f (1 / 2) = 0 := by rw [hfid _ (by norm_num)]; norm_num
    have hg0 : g (1 / 2) = 0 := by simp [hg, hhalf, -one_div]
    obtain ⟨l₁, l₂, hD⟩ := hd (1 / 2, 1 / 2, z)
    refine ⟨?_, ?_, w (W z) * deriv f (1 / 2),
      mul_pos (lt_of_lt_of_le hρ (hwI _).1) (hf' _), ?_⟩
    · simp [hQ, hf0, hg0, hWz, -one_div]
    · rw [hD]; simp [hf0, hg0, hdW, -one_div]
    · rw [hD]; simp [-one_div]

end StandardForms.SkeinBaseChange

end
