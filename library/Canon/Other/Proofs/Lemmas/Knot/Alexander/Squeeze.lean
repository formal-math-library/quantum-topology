import Canon.Other.Proofs.Lemmas.Knot.Alexander.Roundable
import Canon.Other.Proofs.Lemmas.Analysis.FibreDiffeomorph
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Squeezing the lower hemisphere towards the upper one

A diffeomorphism of space supported near the closed ball pushes the lower hemisphere of the round
sphere up, inside the ball, into a given neighbourhood of the upper hemisphere, and fixes the points
of the upper half space off the open ball.

## Main results

* `Canon.Alexander.exists_squeeze`
-/

noncomputable section

open Set Filter Metric
open scoped Manifold ContDiff Topology

namespace Canon.Alexander

/-- A smooth positive function that is the identity above a positive bound. -/
lemma exists_pos_eq_id {a : ℝ} (ha : 0 < a) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ s, a / 2 ≤ f s) ∧ ∀ s, a ≤ s → f s = s := by
  refine ⟨fun s => a / 2 + Real.smoothTransition ((2 * s - a) / a) * (s - a / 2), ?_,
    fun s => ?_, fun s hs => ?_⟩
  · exact contDiff_const.add ((Real.smoothTransition.contDiff.comp
      (((contDiff_const.mul contDiff_id).sub contDiff_const).div_const _)).mul
      (contDiff_id.sub contDiff_const))
  · rcases le_total s (a / 2) with h | h
    · simp [Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith : 2 * s - a ≤ 0) ha.le)]
    · have := mul_nonneg (Real.smoothTransition.nonneg ((2 * s - a) / a)) (sub_nonneg.2 h)
      linarith
  · show a / 2 + Real.smoothTransition ((2 * s - a) / a) * (s - a / 2) = s
    rw [Real.smoothTransition.one_of_one_le ((one_le_div ha).2 (by linarith))]
    ring

/-- The push of a vertical line in coordinates affine on each fibre. -/
lemma exists_fibre_push {D B χ : ℂ → ℝ} (hD : ContDiff ℝ ∞ D) (hB : ContDiff ℝ ∞ B)
    (hχ : ContDiff ℝ ∞ χ) (hχ1 : ∀ x, χ x ∈ Icc (0 : ℝ) 1) (hBD : ∀ x, B x < D x) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ Φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), (∀ p, (Φ p).1 = p.1) ∧
      (∀ x, StrictMono fun z => (Φ (x, z)).2) ∧
      (∀ x, χ x = 1 → Φ (x, B x) = (x, D x)) ∧
      ∀ x z, χ x = 0 ∨ z ≤ B x - δ * (D x - B x) ∨ D x + δ * (D x - B x) ≤ z → Φ (x, z) = (x, z) := by
  obtain ⟨T, hT1, hT2, hT3, hT4⟩ := exists_diffeomorph_shift hχ (S := 1)
    (fun x => abs_le.2 ⟨by linarith [(hχ1 x).1], (hχ1 x).2⟩) (l := -δ) (a := 0) (b := 1)
    (u := 1 + δ) (neg_lt_zero.2 hδ) (by linarith)
  set W : ℂ → ℝ := fun x => D x - B x with hWdef
  have hW0 : ∀ x, 0 < W x := fun x => sub_pos.2 (hBD x)
  have hW : ContDiff ℝ ∞ W := hD.sub hB
  let Q : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) :=
    ⟨⟨fun p => (p.1, (p.2 - B p.1) / W p.1), fun p => (p.1, B p.1 + p.2 * W p.1),
      fun p => by simp [div_mul_cancel₀ _ (hW0 p.1).ne'],
      fun p => by simp [mul_div_cancel_right₀ _ (hW0 p.1).ne']⟩,
      (contDiff_fst.prodMk ((contDiff_snd.sub (hB.comp contDiff_fst)).div (hW.comp contDiff_fst)
        fun p => (hW0 _).ne')).contMDiff,
      (contDiff_fst.prodMk ((hB.comp contDiff_fst).add
        (contDiff_snd.mul (hW.comp contDiff_fst)))).contMDiff⟩
  have hval : ∀ x z, ((Q.trans T).trans Q.symm) (x, z) =
      (x, B x + (T (x, (z - B x) / W x)).2 * W x) := fun x z => by
    have e := hT1 (x, (z - B x) / W x)
    show ((T (x, (z - B x) / W x)).1,
      B (T (x, (z - B x) / W x)).1 + (T (x, (z - B x) / W x)).2 * W (T (x, (z - B x) / W x)).1) = _
    rw [e]
  refine ⟨(Q.trans T).trans Q.symm, fun p => by rw [← Prod.mk.eta (p := p), hval],
    fun x z z' hzz' => ?_, fun x hx => ?_, fun x z hz => ?_⟩
  · simp only [hval, add_lt_add_iff_left]
    exact mul_lt_mul_of_pos_right (hT2 x (div_lt_div_of_pos_right (by linarith) (hW0 x))) (hW0 x)
  · rw [hval, sub_self, zero_div, hT3 x 0 ⟨le_rfl, zero_le_one⟩ (by rw [hx]; simp), zero_add, hx]
    simp [hWdef]
  · have hfix : χ x = 0 ∨ (z - B x) / W x ∉ Ioo (-δ) (1 + δ) := by
      rcases hz with h | h | h
      · exact Or.inl h
      · refine Or.inr fun hm => ?_
        have := (lt_div_iff₀ (hW0 x)).1 hm.1
        simp only [hWdef] at this
        linarith
      · refine Or.inr fun hm => ?_
        have := (div_lt_iff₀ (hW0 x)).1 hm.2
        simp only [hWdef] at this
        linarith
    rw [hval, hT4 x _ hfix, div_mul_cancel₀ _ (hW0 x).ne', add_sub_cancel]

/-- The lower hemisphere can be pushed inside the ball into a neighbourhood of the upper one by a
diffeomorphism supported near the closed ball that fixes the upper half space off the open ball. -/
theorem exists_squeeze {N W : Set (ℂ × ℝ)} (hN : IsOpen N)
    (hAN : roundSphere ∩ {p | 0 ≤ p.2} ⊆ N) (hW : IsOpen W)
    (hBW : {p : ℂ × ℝ | sqNorm p ≤ 1} ⊆ W) :
    ∃ sq : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), (∀ p, (sq p).1 = p.1) ∧
      (∀ x, StrictMono fun z => (sq (x, z)).2) ∧ (∀ p ∉ W, sq p = p) ∧
      (∀ p, 0 ≤ p.2 → 1 ≤ sqNorm p → sq p = p) ∧ ∀ p ∈ roundSphere, p.2 < 0 → sq p ∈ N := by
  -- margins
  obtain ⟨c, hc, hcN⟩ :=
    (isCompact_roundSphere.inter_right (isClosed_le continuous_const continuous_snd)
      ).exists_thickening_subset_open hN hAN
  obtain ⟨e, he, heW⟩ : ∃ e > (0 : ℝ), {p : ℂ × ℝ | sqNorm p ≤ 1 + e} ⊆ W := by
    have hK : IsCompact ({p : ℂ × ℝ | sqNorm p ≤ 2} \ W) := by
      refine (isCompact_of_isClosed_isBounded
        (isClosed_le contDiff_sqNorm.continuous continuous_const)
        ((isBounded_closedBall (x := (0 : ℂ × ℝ)) (r := 2)).subset fun p hp => ?_)).diff hW
      have hp' : ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ 2 := hp
      rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs]
      exact ⟨by nlinarith [sq_nonneg p.2, norm_nonneg p.1],
        abs_le.2 ⟨by nlinarith [sq_nonneg ‖p.1‖], by nlinarith [sq_nonneg ‖p.1‖]⟩⟩
    rcases eq_empty_or_nonempty ({p : ℂ × ℝ | sqNorm p ≤ 2} \ W) with h | h
    · exact ⟨1, one_pos, fun p hp => by
        by_contra hpW
        have : p ∈ ({p : ℂ × ℝ | sqNorm p ≤ 2} \ W) :=
          ⟨show sqNorm p ≤ 2 by linarith [show sqNorm p ≤ 1 + 1 from hp], hpW⟩
        rwa [h] at this⟩
    · obtain ⟨p₀, hp₀, hmin⟩ := hK.exists_isMinOn h contDiff_sqNorm.continuous.continuousOn
      have h1 : 1 < sqNorm p₀ := not_le.1 fun h1 => hp₀.2 (hBW h1)
      refine ⟨(sqNorm p₀ - 1) / 2, by linarith, fun p hp => ?_⟩
      by_contra hpW
      have h2 : sqNorm p ≤ 1 + (sqNorm p₀ - 1) / 2 := hp
      have h3 : sqNorm p₀ ≤ 2 := hp₀.1
      have : sqNorm p₀ ≤ sqNorm p := hmin ⟨show sqNorm p ≤ 2 by linarith, hpW⟩
      linarith
  set η : ℝ := min (min (1 / 4) (c / 4)) (e / 32)
  have hη : 0 < η := lt_min (lt_min (by norm_num) (by linarith)) (by linarith)
  have hη4 : η ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hηc : η ≤ c / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hηe : η ≤ e / 32 := min_le_right _ _
  obtain ⟨ψ, hψ, hψ0, hψ1⟩ := exists_pos_eq_id (a := η ^ 2 / 2) (by positivity)
  -- the smoothed height of the upper hemisphere
  set S : ℂ → ℝ := fun x => √(ψ (η ^ 2 + 1 - ‖x‖ ^ 2)) with hSdef
  have hS : ContDiff ℝ ∞ S :=
    ((hψ.comp (contDiff_const.sub (contDiff_norm_sq ℝ))).sqrt fun x =>
      (lt_of_lt_of_le (show 0 < η ^ 2 / 2 / 2 by positivity) (hψ0 _)).ne')
  have hS0 : ∀ x, η / 2 ≤ S x := fun x =>
    Real.le_sqrt_of_sq_le (le_trans (by nlinarith) (hψ0 _))
  have hSeq : ∀ x : ℂ, ‖x‖ ^ 2 ≤ 1 + η ^ 2 / 2 → S x = √(η ^ 2 + 1 - ‖x‖ ^ 2) :=
    fun x hx => by simp only [hSdef]; rw [hψ1 _ (by linarith)]
  set D : ℂ → ℝ := fun x => S x - 5 / 4 * η
  set B : ℂ → ℝ := fun x => -S x - η
  set χ : ℂ → ℝ := fun x => Real.smoothTransition ((1 + η ^ 2 / 2 - ‖x‖ ^ 2) / (η ^ 2 / 2))
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _)
  obtain ⟨Φ, hΦ1, hΦm, hΦe, hΦf⟩ := exists_fibre_push (hS.sub contDiff_const) (hS.neg.sub
    contDiff_const) hχ (fun x => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩)
    (D := D) (B := B) (fun x => by simp only [D, B]; linarith [hS0 x]) (δ := η / 16) (by positivity)
  have hwidth : ∀ x, ‖x‖ ^ 2 ≤ 1 + η ^ 2 / 2 → S x ≤ 3 / 2 ∧
      D x + η / 16 * (D x - B x) ≤ S x - η := fun x hx => by
    have h1 : S x ≤ 3 / 2 := by
      rw [hSeq x hx]
      exact Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith [sq_nonneg ‖x‖]⟩
    refine ⟨h1, ?_⟩
    simp only [D, B]
    nlinarith [hS0 x]
  have hfix0 : ∀ p : ℂ × ℝ, 1 + η ^ 2 / 2 < ‖p.1‖ ^ 2 → Φ p = p := fun p hp =>
    hΦf _ _ (Or.inl (Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))))
  refine ⟨Φ, hΦ1, hΦm, fun p hp => ?_, fun p hp0 hp1 => ?_, fun p hp hp0 => hcN ?_⟩
  · rcases lt_or_ge (1 + η ^ 2 / 2) (‖p.1‖ ^ 2) with h | h
    · exact hfix0 p h
    · refine hΦf p.1 p.2 (Or.inr ?_)
      obtain ⟨h1, h2⟩ := hwidth p.1 h
      by_contra hcon
      rw [not_or, not_le, not_le] at hcon
      simp only [D, B] at hcon h2
      have habs : |p.2| ≤ S p.1 + 2 * η := by
        rw [abs_le]
        constructor <;> nlinarith [hS0 p.1]
      refine hp (heW ?_)
      show ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ 1 + e
      have hsq : S p.1 ^ 2 = η ^ 2 + 1 - ‖p.1‖ ^ 2 := by
        rw [hSeq _ h, Real.sq_sqrt (by nlinarith)]
      have := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [sq_abs] at this
      nlinarith [hS0 p.1]
  · rcases lt_or_ge (1 + η ^ 2 / 2) (‖p.1‖ ^ 2) with h | h
    · exact hfix0 p h
    · refine hΦf p.1 p.2 (Or.inr (Or.inr ((hwidth p.1 h).2.trans ?_)))
      rw [sub_le_iff_le_add, hSeq _ h, Real.sqrt_le_iff]
      have hp1' : 1 ≤ ‖p.1‖ ^ 2 + p.2 ^ 2 := hp1
      exact ⟨by linarith, by nlinarith [mul_nonneg hp0 hη.le]⟩
  · obtain ⟨x, z⟩ := p
    have hp' : ‖x‖ ^ 2 + z ^ 2 = 1 := hp
    simp only at hp0
    have hx : ‖x‖ ^ 2 ≤ 1 := by nlinarith
    have hx2 : ‖x‖ ^ 2 ≤ 1 + η ^ 2 / 2 := by nlinarith
    obtain ⟨-, h2⟩ := hwidth x hx2
    have hS1 : S x = √(η ^ 2 + z ^ 2) := by
      rw [hSeq x hx2]; congr 1; linarith
    have hlow : -z ≤ S x := by rw [hS1]; exact Real.le_sqrt_of_sq_le (by nlinarith)
    have hup : S x ≤ -z + η := by
      rw [hS1]; exact Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
    -- the image lies between the pushed bottom and the fixed top
    have hlo : D x ≤ (Φ (x, z)).2 := by
      have h1 := (hΦm x).monotone (show B x ≤ z by simp only [B]; linarith)
      simp only [hΦe x (Real.smoothTransition.one_of_one_le
        ((one_le_div (by positivity)).2 (by linarith)))] at h1
      exact h1
    have hhi : (Φ (x, z)).2 ≤ max z (D x + η / 16 * (D x - B x)) := by
      rcases le_total z (D x + η / 16 * (D x - B x)) with h | h
      · refine le_max_of_le_right ?_
        have h1 := (hΦm x).monotone h
        simp only [hΦf x _ (Or.inr (Or.inr le_rfl))] at h1
        exact h1
      · rw [hΦf x z (Or.inr (Or.inr h))]
        exact le_max_left _ _
    rw [mem_thickening_iff]
    refine ⟨(x, -z), ⟨show ‖x‖ ^ 2 + (-z) ^ 2 = 1 by rw [neg_sq]; exact hp',
      show 0 ≤ -z by linarith⟩, ?_⟩
    rw [Prod.dist_eq, hΦ1, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
    simp only [D, B] at hlo hhi h2
    rw [abs_lt]
    refine ⟨by linarith, ?_⟩
    rcases max_cases z (S x - 5 / 4 * η + η / 16 * (S x - 5 / 4 * η - (-S x - η))) with
      ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at hhi <;> linarith

end Canon.Alexander

end
