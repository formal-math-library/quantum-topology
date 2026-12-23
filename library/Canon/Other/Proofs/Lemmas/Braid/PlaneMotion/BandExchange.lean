import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.BandMotion

/-!
# A bundle and a point change the order in which they pass

In the configuration of `Canon.PlaneMotion.IsBandConfig`, passing with the point first and back
with the bundle first moves the point once round the bundle, between it and the points below it.

## Main definitions

* `Canon.PlaneMotion.bandExchange`, `Canon.PlaneMotion.exchangeLoop`

## Main results

* `Canon.PlaneMotion.IsBandConfig.homotopic_bandExchange`
-/

noncomputable section

open Set
open scoped ContDiff
open Real (smoothTransition)

namespace Canon.PlaneMotion

/-- The point first and back with the bundle first. -/
def bandExchange (L yp δ : ℝ) : PlaneMotion :=
  ((stemDrop yp).trans ((westLift (2 - L)).trans (rowShift δ))).trans (bandMotion L yp δ).symm

/-- How far up the bundle is in the exchange. -/
private def riseProfile (z : ℝ) : ℝ :=
  smoothTransition (8 * z - 2) * smoothTransition (4 - 4 * z)

/-- How far east the bundle is in the exchange. -/
private def shiftProfile (z : ℝ) : ℝ :=
  smoothTransition (8 * z - 3) * smoothTransition (6 - 8 * z)

/-- How far down the point is in the exchange. -/
private def dipProfile (z : ℝ) : ℝ := smoothTransition (4 * z) * smoothTransition (5 - 8 * z)

/-- The loop which the exchange leaves to the point: down, west below the bundle, up, and back
above it. -/
def exchangeLoop (L yp δ z : ℝ) : ℂ :=
  ⟨-2 * shiftProfile z, yp + (2 - δ / 2 - yp) * dipProfile z - (2 - L) * riseProfile z⟩

private lemma profiles_mem (z : ℝ) : riseProfile z ∈ Icc (0 : ℝ) 1 ∧
    shiftProfile z ∈ Icc (0 : ℝ) 1 ∧ dipProfile z ∈ Icc (0 : ℝ) 1 := by
  have H : ∀ a b : ℝ, smoothTransition a * smoothTransition b ∈ Icc (0 : ℝ) 1 := fun a b =>
    ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
      mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _)
        (smoothTransition.le_one _)⟩
  exact ⟨H _ _, H _ _, H _ _⟩

private lemma contDiff_profiles :
    ContDiff ℝ ∞ riseProfile ∧ ContDiff ℝ ∞ shiftProfile ∧ ContDiff ℝ ∞ dipProfile :=
  ⟨(smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
      (smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))),
    (smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
      (smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))),
    (smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)).mul
      (smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))⟩

private lemma profiles_ends {z : ℝ} (hz : z ∉ Ioo (0 : ℝ) 1) :
    riseProfile z = 0 ∧ shiftProfile z = 0 ∧ dipProfile z = 0 := by
  rcases not_and_or.1 hz with hz | hz <;> rw [not_lt] at hz
  · simp [riseProfile, shiftProfile, dipProfile,
      smoothTransition.zero_of_nonpos (show 8 * z - 2 ≤ 0 by linarith),
      smoothTransition.zero_of_nonpos (show 8 * z - 3 ≤ 0 by linarith),
      smoothTransition.zero_of_nonpos (show 4 * z ≤ 0 by linarith)]
  · simp [riseProfile, shiftProfile, dipProfile,
      smoothTransition.zero_of_nonpos (show 4 - 4 * z ≤ 0 by linarith),
      smoothTransition.zero_of_nonpos (show 6 - 8 * z ≤ 0 by linarith),
      smoothTransition.zero_of_nonpos (show 5 - 8 * z ≤ 0 by linarith)]

private lemma range_of_shift {z : ℝ} (h : shiftProfile z ≠ 0) : 3 / 8 < z ∧ z < 3 / 4 := by
  constructor <;> by_contra hc
  · exact h (by simp [shiftProfile, smoothTransition.zero_of_nonpos
      (show 8 * z - 3 ≤ 0 by linarith)])
  · exact h (by simp [shiftProfile, smoothTransition.zero_of_nonpos
      (show 6 - 8 * z ≤ 0 by linarith)])

private lemma rise_of_shift {z : ℝ} (h : shiftProfile z ≠ 0) : riseProfile z = 1 := by
  obtain ⟨a, b⟩ := range_of_shift h
  rw [riseProfile, smoothTransition.one_of_one_le (by linarith),
    smoothTransition.one_of_one_le (by linarith), one_mul]

/-- When the shift is under way the point is up or down. -/
private lemma dip_cases {z : ℝ} (h : shiftProfile z ∈ Ioo (0 : ℝ) 1) :
    (z < 1 / 2 ∧ dipProfile z = 1) ∨ dipProfile z = 0 := by
  obtain ⟨a, b⟩ := range_of_shift h.1.ne'
  rcases le_or_gt (5 / 8) z with c | c
  · exact .inr (by simp [dipProfile, smoothTransition.zero_of_nonpos
      (show 5 - 8 * z ≤ 0 by linarith)])
  · have : z < 1 / 2 := by
      by_contra hc
      simp [shiftProfile, smoothTransition.one_of_one_le (show 1 ≤ 8 * z - 3 by linarith),
        smoothTransition.one_of_one_le (show 1 ≤ 6 - 8 * z by linarith)] at h
    exact .inl ⟨this, by rw [dipProfile, smoothTransition.one_of_one_le (by linarith),
      smoothTransition.one_of_one_le (by linarith), one_mul]⟩

/-- The loop runs west between the bundle and the points below it in its first half, and back
above the bundle in its second. -/
theorem exchangeLoop_spec (L yp δ z : ℝ) :
    (exchangeLoop L yp δ (1 / 2)).re = -2 ∧ (exchangeLoop L yp δ z).re ∈ Icc (-2 : ℝ) 0 ∧
      (z ≤ 1 / 2 → (exchangeLoop L yp δ z).re = 0 ∨ (exchangeLoop L yp δ z).im = L - δ / 2) ∧
      (1 / 2 ≤ z → (exchangeLoop L yp δ z).re = 0 ∨ (exchangeLoop L yp δ z).re = -2 ∨
        (exchangeLoop L yp δ z).im = L + (yp - 2)) := by
  obtain ⟨-, hu, -⟩ := profiles_mem z
  refine ⟨?_, ?_, fun hz => ?_, fun hz => ?_⟩
  · norm_num [exchangeLoop, shiftProfile, smoothTransition.one_of_one_le]
  · simp only [exchangeLoop, mem_Icc]
    constructor <;> linarith [hu.1, hu.2]
  · by_cases h : shiftProfile z = 0
    · exact .inl (by simp [exchangeLoop, h])
    · obtain ⟨a, -⟩ := range_of_shift h
      refine .inr ?_
      have : dipProfile z = 1 := by
        rw [dipProfile, smoothTransition.one_of_one_le (by linarith),
          smoothTransition.one_of_one_le (by linarith), one_mul]
      simp only [exchangeLoop, rise_of_shift h, this]
      ring
  · by_cases h : shiftProfile z = 0
    · exact .inl (by simp [exchangeLoop, h])
    by_cases h' : shiftProfile z = 1
    · exact .inr (.inl (by simp [exchangeLoop, h']))
    refine .inr (.inr ?_)
    rcases dip_cases ⟨hu.1.lt_of_ne' h, hu.2.lt_of_ne h'⟩ with ⟨hc, -⟩ | hv
    · linarith
    · simp only [exchangeLoop, rise_of_shift h, hv]
      ring

variable {L yp δ : ℝ} {R Q S C : Set ℂ}

namespace IsBandConfig

variable (h : IsBandConfig L yp δ R Q S)

include h

/-- The shears of the exchange applied to a point of the configuration. -/
theorem bandExchange_toFun {q : ℂ} (hq : q ∈ bandPoints yp R Q S) (z : ℝ) :
    (bandExchange L yp δ).toFun z q = bandTracks L yp (fun z => yp * (1 - dipProfile z))
      (fun z => L + (2 - L) * riseProfile z) (fun z => (2 - L) * riseProfile z)
      (fun q z => q.re + 2 * shiftProfile z) q z := by
  have hd := h.delta_mem
  have hp := h.two_lt
  have hL := h.L_lt
  set F : PlaneMotion := (stemDrop yp).trans ((westLift (2 - L)).trans (rowShift δ))
  have key : ∀ z : ℝ, F.toFun (2 * z) q = bandTracks L yp
      (fun z => yp * (1 - smoothTransition (4 * z)))
      (fun z => L + (2 - L) * smoothTransition (8 * z - 2))
      (fun z => (2 - L) * smoothTransition (8 * z - 2))
      (fun q z => q.re + 2 * smoothTransition (8 * z - 3)) q z := fun z => by
    have hu : smoothTransition (8 * z - 3) ≠ 0 → 3 / 8 < z := fun hne => by
      by_contra hc
      exact hne (smoothTransition.zero_of_nonpos (by linarith))
    have key₀ : ∀ x y, F.toFun (2 * z) ⟨x, y⟩ =
        (let y' := y + smoothTransition (4 * z) * (-yp * stemBump x) +
          smoothTransition (8 * z - 2) * ((2 - L) * smoothTransition (-8 * x - 8))
        ⟨x + smoothTransition (8 * z - 3) * (2 * (smoothTransition ((y' - (2 - δ)) / δ) *
          smoothTransition ((2 + δ - y') / δ))), y'⟩) := fun x y => by
      simp only [F, westLift, rowShift, stemDrop, trans_toFun, shearIm_toFun_mk, shearRe_toFun_mk]
      rw [show 2 * (2 * z) = 4 * z by ring, show 2 * (4 * z - 1) = 8 * z - 2 by ring,
        show 8 * z - 2 - 1 = 8 * z - 3 by ring]
    rw [← Complex.eta q, key₀, Complex.eta]
    rcases h.cases hq with rfl | ⟨hR, -⟩ | ⟨hQ, -⟩ | ⟨hS', -⟩
    · rw [bandTracks_point]
      dsimp only
      simp only [mul_zero, zero_sub, zero_add,
        smoothTransition.zero_of_nonpos (show (-8 : ℝ) ≤ 0 by norm_num), add_zero,
        stemBump_of_abs_le (show |(0 : ℝ)| ≤ 1 / 8 by norm_num), mul_one]
      rw [show yp + smoothTransition (4 * z) * -yp = yp * (1 - smoothTransition (4 * z)) by ring]
      refine Complex.ext ?_ rfl
      by_cases hne : smoothTransition (8 * z - 3) = 0
      · simp [hne]
      · rw [smoothTransition.one_of_one_le (show 1 ≤ 4 * z by linarith [hu hne]), sub_self,
          mul_zero, h.band_eq_zero (.inl (by linarith [hd.2]))]
        simp
    · obtain ⟨⟨a₁, a₂⟩, b⟩ := h.bundle q hR
      rw [h.tracks_bundle hR]
      simp only [smoothTransition.one_of_one_le (show 1 ≤ -8 * q.re - 8 by linarith), mul_one, b,
        stemBump_of_le_abs (x := q.re) (le_abs.2 (.inr (by linarith))), mul_zero, add_zero]
      refine Complex.ext ?_ (by simp; ring)
      by_cases hne : smoothTransition (8 * z - 3) = 0
      · simp [hne]
      · rw [smoothTransition.one_of_one_le (show 1 ≤ 8 * z - 2 by linarith [hu hne]), one_mul,
          add_sub_cancel, h.band_at_two]
        simp
        ring
    · obtain ⟨⟨-, a₂⟩, b⟩ := h.below q hQ
      rw [h.tracks_below hQ]
      simp only [smoothTransition.one_of_one_le (show 1 ≤ -8 * q.re - 8 by linarith), mul_one,
        stemBump_of_le_abs (x := q.re) (le_abs.2 (.inr (by linarith))), mul_zero, add_zero]
      rw [h.band_eq_zero (.inl (by nlinarith [smoothTransition.le_one (8 * z - 2)])),
        mul_zero, mul_zero, add_zero, mul_comm (2 - L)]
    · obtain ⟨a₁, b⟩ := h.row q hS'
      rw [h.tracks_row hS']
      simp only [smoothTransition.zero_of_nonpos (show -8 * q.re - 8 ≤ 0 by linarith), mul_zero,
        stemBump_of_le_abs (x := q.re) (le_abs.2 (.inl (by linarith))), add_zero,
        h.band_eq_zero (.inl (by linarith [hd.2] : q.im ≤ 2 - δ))]
  have hone : F.toFun 1 q = (bandMotion L yp δ).toFun 1 q := by
    rw [h.bandMotion_toFun hq, show (1 : ℝ) = 2 * (1 / 2) by norm_num, key]
    rcases h.cases hq with rfl | ⟨hR, -⟩ | ⟨hQ, -⟩ | ⟨hS', -⟩ <;>
      simp only [bandTracks_point, h.tracks_bundle, h.tracks_below, h.tracks_row, *] <;>
      norm_num [smoothTransition.one_of_one_le]
  rcases le_total z (1 / 2) with hz | hz
  · rw [bandExchange, trans_toFun_of_le _ _ hz, key]
    have e₁ := smoothTransition.one_of_one_le (show 1 ≤ 4 - 4 * z by linarith)
    have e₂ := smoothTransition.one_of_one_le (show 1 ≤ 6 - 8 * z by linarith)
    have e₃ := smoothTransition.one_of_one_le (show 1 ≤ 5 - 8 * z by linarith)
    rcases h.cases hq with rfl | ⟨hR, -⟩ | ⟨hQ, -⟩ | ⟨hS', -⟩ <;>
      simp [bandTracks_point, h.tracks_bundle, h.tracks_below, h.tracks_row, riseProfile,
        shiftProfile, dipProfile, *]
  · rw [bandExchange, trans_toFun_of_ge _ _ hz, hone, symm_toFun, PlaneMotion.left_inv,
      h.bandMotion_toFun hq]
    have f₁ : 2 * (1 - (2 * z - 1)) = 4 - 4 * z := by ring
    have f₂ : 4 * (1 - (2 * z - 1)) - 2 = 6 - 8 * z := by ring
    have f₃ : 4 * (1 - (2 * z - 1)) - 3 = 5 - 8 * z := by ring
    have e₁ := smoothTransition.one_of_one_le (show 1 ≤ 8 * z - 2 by linarith)
    have e₂ := smoothTransition.one_of_one_le (show 1 ≤ 8 * z - 3 by linarith)
    have e₃ := smoothTransition.one_of_one_le (show 1 ≤ 4 * z by linarith)
    rcases h.cases hq with rfl | ⟨hR, -⟩ | ⟨hQ, -⟩ | ⟨hS', -⟩ <;>
      simp [bandTracks_point, h.tracks_bundle, h.tracks_below, h.tracks_row, riseProfile,
        shiftProfile, dipProfile, *]

/-- The exchange is homotopic to the point running once round the bundle, between it and the
points below. -/
theorem homotopic_bandExchange (hS : bandPoints yp R Q S ⊆ C)
    (hC : ∀ w : ℂ, w.re ∈ Icc (-4 : ℝ) 4 → w.im ∈ Icc (L - δ) yp → w ∈ C)
    (hQC : ∀ q ∈ Q, ∀ t ∈ Icc 0 (2 - L), (⟨q.re, q.im + t⟩ : ℂ) ∈ C) :
    Homotopic C (bandPoints yp R Q S) (bandExchange L yp δ).tracks
      (moveOne ⟨0, yp⟩ (exchangeLoop L yp δ)) := by
  have hd := h.delta_mem
  have hp := h.two_lt
  have hL := h.L_lt
  obtain ⟨hks, hus, hvs⟩ := contDiff_profiles
  have hC' : ∀ w : ℂ, w.re ∈ Icc (-4 : ℝ) 4 → w.im ∈ Icc L yp → w ∈ C := fun w h₁ h₂ =>
    hC w h₁ ⟨by linarith [h₂.1, hd.1], h₂.2⟩
  have hre : ∀ q ∈ R, q.re ∈ Icc (-3 / 2 : ℝ) (-9 / 8) := fun q hq => (h.bundle q hq).1
  have hbottom : 0 ≤ 2 - δ / 2 ∧ 2 - δ / 2 < 2 := ⟨by linarith [hd.2], by linarith [hd.1]⟩
  -- a lower bound of the dip, raised to the height of the bundle on the row
  set η : ℝ → ℝ → ℝ := fun s z => yp - (yp - s * (2 - δ / 2)) * dipProfile z with hη
  have hηm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z, η s z ∈ Icc 0 yp ∧ s * (2 - δ / 2) ≤ η s z := fun s hs z =>
    by
      obtain ⟨-, -, c, e⟩ := profiles_mem z
      have h₁ : s * (2 - δ / 2) ≤ 2 - δ / 2 := by nlinarith [hs.2, hbottom.1]
      have h₀ : 0 ≤ s * (2 - δ / 2) := mul_nonneg hs.1 hbottom.1
      simp only [hη, mem_Icc]
      refine ⟨⟨?_, ?_⟩, ?_⟩ <;>
        nlinarith [mul_nonneg c (show 0 ≤ yp - s * (2 - δ / 2) by linarith [hd.1]),
          mul_le_mul_of_nonneg_left e (show 0 ≤ yp - s * (2 - δ / 2) by linarith [hd.1])]
  have hmiss : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ R, ∀ z, q.re + 2 * shiftProfile z = 0 →
      η s z ≠ L + (2 - L) * riseProfile z := fun s hs q hq z e => by
    obtain ⟨-, hu, -⟩ := profiles_mem z
    obtain ⟨i, j⟩ := hre q hq
    have hne : shiftProfile z ≠ 0 := fun e' => by rw [e'] at e; linarith
    rw [rise_of_shift hne]
    have h₁ : s * (2 - δ / 2) ≤ 2 - δ / 2 := by nlinarith [hs.2, hbottom.1]
    rcases dip_cases ⟨hu.1.lt_of_ne' hne, by linarith⟩ with ⟨-, hv⟩ | hv
    · intro e'
      simp only [hη, hv] at e'
      linarith [hbottom.2]
    · intro e'
      simp only [hη, hv] at e'
      linarith [hd.1]
  have hdata : ∀ s ∈ Icc (0 : ℝ) 1, IsBandData L yp R (η s)
      (fun z => L + (2 - L) * riseProfile z) (fun z => (1 - s) * ((2 - L) * riseProfile z))
      fun q z => q.re + 2 * shiftProfile z := fun s hs => by
    have hk := fun z => (profiles_mem z).1
    have hu := fun z => (profiles_mem z).2.1
    refine ⟨contDiff_const.sub (contDiff_const.mul hvs),
      contDiff_const.add (contDiff_const.mul hks), contDiff_const.mul (contDiff_const.mul hks),
      fun q _ => contDiff_const.add (contDiff_const.mul hus), fun z hz => ?_,
      fun z => (hηm s hs z).1, fun z => ?_, fun z => ?_, fun q hq z => ?_,
      fun q _ q' _ hlt z => by linarith, fun q _ z hne => ?_, hmiss s hs⟩
    · obtain ⟨a, b, c⟩ := profiles_ends hz
      simp [hη, a, b, c]
    · constructor <;> nlinarith [(hk z).1, (hk z).2]
    · have : 0 ≤ (2 - L) * riseProfile z := mul_nonneg (by linarith) (hk z).1
      constructor <;> nlinarith [hs.1, hs.2]
    · constructor <;> linarith [(hre q hq).1, (hre q hq).2, (hu z).1, (hu z).2]
    · rw [rise_of_shift fun e => hne (by rw [e]; ring)]
      ring
  have mk : ∀ {a b : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ a → ContDiff ℝ ∞ b →
      ContDiff ℝ ∞ fun x => (⟨a x, b x⟩ : ℂ) :=
    fun ha hb => Complex.equivRealProdCLM.symm.contDiff.comp (ha.prodMk hb)
  set Δ : ℝ → ℂ → ℝ → ℂ := fun s => bandTracks L yp (η s)
    (fun z => L + (2 - L) * riseProfile z) (fun z => (1 - s) * ((2 - L) * riseProfile z))
    fun q z => q.re + 2 * shiftProfile z
  have hΔ : ∀ s ∈ Icc (0 : ℝ) 1, IsTracks C (bandPoints yp R Q S) (Δ s) := fun s hs =>
    h.isTracks_bandTracks (hdata s hs) hS hC' hQC
  have step₁ : IsHomotopyStep C (bandPoints yp R Q S) (bandExchange L yp δ).tracks (Δ 1) := by
    refine IsHomotopyStep.of_family (Γ := Δ) (fun q hq => ?_) hΔ (fun q hq => funext fun z => ?_)
      fun _ _ => rfl
    · have hks' : ContDiff ℝ ∞ fun x : ℝ × ℝ => riseProfile x.2 := hks.comp contDiff_snd
      rcases h.cases hq with rfl | ⟨hR, -⟩ | ⟨hQ, -⟩ | ⟨hS', -⟩
      · simp only [Δ, bandTracks_point]
        exact mk contDiff_const (contDiff_const.sub ((contDiff_const.sub
          (contDiff_fst.mul contDiff_const)).mul (hvs.comp contDiff_snd)))
      · simp only [Δ, h.tracks_bundle hR]
        exact mk (contDiff_const.add (contDiff_const.mul (hus.comp contDiff_snd)))
          (contDiff_const.add (contDiff_const.mul hks'))
      · simp only [Δ, h.tracks_below hQ]
        exact mk contDiff_const (contDiff_const.add
          ((contDiff_const.sub contDiff_fst).mul (contDiff_const.mul hks')))
      · simp only [Δ, h.tracks_row hS']
        exact contDiff_const
    · rw [tracks, h.bandExchange_toFun hq]
      simp only [Δ, hη, sub_zero, zero_mul, one_mul, mul_sub, mul_one]
  -- translate the bundle back, the point the other way
  set τ : ℝ → ℂ := fun z => ⟨2 * shiftProfile z, (2 - L) * riseProfile z⟩ with hτ
  have hτs : ContDiff ℝ ∞ τ := Complex.equivRealProdCLM.symm.contDiff.comp
    ((contDiff_const.mul hus).prodMk (contDiff_const.mul hks))
  open Classical in
  set Γ : ℝ → ℂ → ℝ → ℂ := fun s q z => if q = ⟨0, yp⟩ then ⟨0, η 1 z⟩ - (s : ℂ) * τ z
    else if q ∈ R then q + (1 - s : ℝ) * τ z else q with hΓ
  have hΓp : ∀ s z, Γ s ⟨0, yp⟩ z = ⟨-(2 * s * shiftProfile z),
      η 1 z - s * ((2 - L) * riseProfile z)⟩ := fun s z => by
    simp only [hΓ, if_true]
    apply Complex.ext <;> simp [hτ]
    ring
  have hΓR : ∀ q ∈ R, q ≠ ⟨0, yp⟩ → ∀ s z, Γ s q z =
      ⟨q.re + (1 - s) * (2 * shiftProfile z), L + (1 - s) * ((2 - L) * riseProfile z)⟩ :=
    fun q hq hne s z => by
      simp only [hΓ, if_neg hne, if_pos hq]
      apply Complex.ext <;> simp [hτ, (h.bundle q hq).2]
  have hΓ0 : ∀ q, q ≠ ⟨0, yp⟩ → q ∉ R → ∀ s, Γ s q = fun _ => q := fun q hne hq s => funext
    fun z => by simp only [hΓ, if_neg hne, if_neg hq]
  have hQR : ∀ q ∈ Q, q ∉ R := fun q hq hq' => by
    linarith [(h.below q hq).2, (h.bundle q hq').2, hd.1]
  have hSR : ∀ q ∈ S, q ∉ R := fun q hq hq' => by
    linarith [(h.row q hq).1, (hre q hq').2]
  refine (Homotopic.trans (.single step₁) (.single (IsHomotopyStep.of_family (Γ := Γ)
    (fun q _ => ?_) (fun s hs => ?_) (fun q hq => funext fun z => ?_)
    fun q hq => funext fun z => ?_)))
  · simp only [hΓ]
    split_ifs
    · exact (mk contDiff_const
        (contDiff_const.sub (contDiff_const.mul (hvs.comp contDiff_snd)))).sub
        ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul (hτs.comp contDiff_snd))
    · exact contDiff_const.add ((Complex.ofRealCLM.contDiff.comp
        (contDiff_const.sub contDiff_fst)).mul (hτs.comp contDiff_snd))
    · exact contDiff_const
  · have hp' : ∀ z, (Γ s ⟨0, yp⟩ z).re ∈ Icc (-2 : ℝ) 0 ∧
        (Γ s ⟨0, yp⟩ z).im ∈ Icc (L - δ / 2) yp := fun z => by
      obtain ⟨⟨c, e⟩, ⟨a, b⟩, -⟩ := profiles_mem z
      obtain ⟨⟨-, hη₁⟩, hη₂⟩ := hηm 1 ⟨zero_le_one, le_rfl⟩ z
      rw [one_mul] at hη₂
      have hk₀ : 0 ≤ (2 - L) * riseProfile z := mul_nonneg (by linarith) c
      have hk₁ : (2 - L) * riseProfile z ≤ 2 - L := by nlinarith
      rw [hΓp]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp only <;>
        nlinarith [hs.1, hs.2, mul_nonneg hs.1 a]
    have hR' : ∀ q ∈ R, q ≠ ⟨0, yp⟩ → ∀ z, (Γ s q z).re ∈ Icc (-3 / 2 : ℝ) (7 / 8) ∧
        (Γ s q z).im ∈ Icc L 2 := fun q hq hne z => by
      obtain ⟨⟨c, e⟩, ⟨a, b⟩, -⟩ := profiles_mem z
      obtain ⟨i, j⟩ := hre q hq
      have hk₀ : 0 ≤ (2 - L) * riseProfile z := mul_nonneg (by linarith) c
      have hk₁ : (2 - L) * riseProfile z ≤ 2 - L := by nlinarith
      rw [hΓR q hq hne]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp only <;>
        nlinarith [hs.1, hs.2, mul_nonneg (sub_nonneg.2 hs.2) a]
    have pR : ∀ q ∈ R, q ≠ ⟨0, yp⟩ → ∀ z, Γ s ⟨0, yp⟩ z ≠ Γ s q z := fun q hq hne z e => by
      rw [hΓp, hΓR q hq hne, Complex.mk.injEq] at e
      exact hmiss 1 ⟨zero_le_one, le_rfl⟩ q hq z (by linarith [e.1]) (by linarith [e.2])
    have pQ : ∀ q ∈ Q, ∀ z, Γ s ⟨0, yp⟩ z ≠ q := fun q hq z e => by
      have := (hp' z).2.1
      rw [e] at this
      linarith [(h.below q hq).2, hd.1]
    have pS : ∀ q ∈ S, ∀ z, Γ s ⟨0, yp⟩ z ≠ q := fun q hq z e => by
      have := (hp' z).1.2
      rw [e] at this
      linarith [(h.row q hq).1]
    have RQ : ∀ q ∈ R, q ≠ ⟨0, yp⟩ → ∀ q' ∈ Q, ∀ z, Γ s q z ≠ q' := fun q hq hne q' hq' z e => by
      have := (hR' q hq hne z).2.1
      rw [e] at this
      linarith [(h.below q' hq').2, hd.1]
    have RS : ∀ q ∈ R, q ≠ ⟨0, yp⟩ → ∀ q' ∈ S, ∀ z, Γ s q z ≠ q' := fun q hq hne q' hq' z e => by
      have := (hR' q hq hne z).1.2
      rw [e] at this
      linarith [(h.row q' hq').1]
    refine ⟨fun q hq => ?_, fun q hq z hz => ?_, fun q hq z => ?_, fun q hq q' hq' z e => ?_⟩
    · simp only [hΓ]
      split_ifs
      · exact (Complex.equivRealProdCLM.symm.contDiff.comp (contDiff_const.prodMk
          (contDiff_const.sub (contDiff_const.mul hvs)))).sub (contDiff_const.mul hτs)
      · exact contDiff_const.add (contDiff_const.mul hτs)
      · exact contDiff_const
    · obtain ⟨a, b, c⟩ := profiles_ends hz
      simp only [hΓ]
      split_ifs with h₁ h₂
      · rw [h₁]
        apply Complex.ext <;> simp [hτ, hη, a, b, c]
      · apply Complex.ext <;> simp [hτ, a, b]
      · rfl
    · rcases h.cases hq with rfl | ⟨hR, hne, -⟩ | ⟨hQ, hne, -⟩ | ⟨hS', hne, -⟩
      · obtain ⟨⟨a, b⟩, c, d⟩ := hp' z
        exact hC _ ⟨by linarith, by linarith⟩ ⟨by linarith [hd.1], d⟩
      · obtain ⟨⟨a, b⟩, c, d⟩ := hR' q hR hne z
        exact hC _ ⟨by linarith, by linarith⟩ ⟨by linarith [hd.1], by linarith [hd.1]⟩
      · rw [hΓ0 q hne (hQR q hQ)]
        exact hS hq
      · rw [hΓ0 q hne (hSR q hS')]
        exact hS hq
    · have fQ : ∀ q ∈ Q, q ≠ ⟨0, yp⟩ → Γ s q z = q := fun q hq hne => by
        rw [hΓ0 q hne (hQR q hq)]
      have fS : ∀ q ∈ S, q ≠ ⟨0, yp⟩ → Γ s q z = q := fun q hq hne => by
        rw [hΓ0 q hne (hSR q hq)]
      rcases h.cases hq with rfl | ⟨hR, hne, -⟩ | ⟨hQ, hne, -⟩ | ⟨hS', hne, -⟩ <;>
        rcases h.cases hq' with rfl | ⟨hR', hne', -⟩ | ⟨hQ', hne', -⟩ | ⟨hS'', hne', -⟩
      · rfl
      · exact (pR _ hR' hne' z e).elim
      · exact (pQ _ hQ' z (e.trans (fQ _ hQ' hne'))).elim
      · exact (pS _ hS'' z (e.trans (fS _ hS'' hne'))).elim
      · exact (pR _ hR hne z e.symm).elim
      · rw [hΓR q hR hne, hΓR q' hR' hne', Complex.mk.injEq] at e
        exact Complex.ext (by linarith [e.1]) ((h.bundle q hR).2.trans (h.bundle q' hR').2.symm)
      · exact (RQ _ hR hne _ hQ' z (e.trans (fQ _ hQ' hne'))).elim
      · exact (RS _ hR hne _ hS'' z (e.trans (fS _ hS'' hne'))).elim
      · exact (pQ _ hQ z (e.symm.trans (fQ _ hQ hne))).elim
      · exact (RQ _ hR' hne' _ hQ z (e.symm.trans (fQ _ hQ hne))).elim
      · exact (fQ _ hQ hne).symm.trans (e.trans (fQ _ hQ' hne'))
      · exact (fQ _ hQ hne).symm.trans (e.trans (fS _ hS'' hne'))
      · exact (pS _ hS' z (e.symm.trans (fS _ hS' hne))).elim
      · exact (RS _ hR' hne' _ hS' z (e.symm.trans (fS _ hS' hne))).elim
      · exact (fS _ hS' hne).symm.trans (e.trans (fQ _ hQ' hne'))
      · exact (fS _ hS' hne).symm.trans (e.trans (fS _ hS'' hne'))
  · rcases h.cases hq with rfl | ⟨hR, hne, -⟩ | ⟨hQ, hne, -⟩ | ⟨hS', hne, -⟩
    · simp [hΓp, Δ, bandTracks_point]
    · simp [hΓR q hR hne, Δ, h.tracks_bundle hR]
    · simp [hΓ0 q hne (hQR q hQ), Δ, h.tracks_below hQ, Complex.eta]
    · simp [hΓ0 q hne (hSR q hS'), Δ, h.tracks_row hS']
  · by_cases hne : q = ⟨0, yp⟩
    · subst hne
      rw [hΓp, moveOne_self, exchangeLoop]
      simp only [hη]
      apply Complex.ext <;> dsimp only <;> ring
    · rw [moveOne_of_ne hne]
      by_cases hR : q ∈ R
      · simp [hΓR q hR hne, ← (h.bundle q hR).2, Complex.eta]
      · rw [hΓ0 q hne hR]

end IsBandConfig

end Canon.PlaneMotion
