/-
The pieces between the decker curves of the turning trefoil.
-/
import Canon.Lemmas.SurfaceKnot.TwistSpun.Sides
import Mathlib.Topology.LocallyConstant.Basic

/-!
# The pieces between the decker curves

Over an interval of parameters free of branch points the points at which the two numbers of curves
passed are given integers form a connected strip.  A function that is constant near every point
off the lower decker set is therefore constant on each strip, and at a branch parameter the strips
on the two sides join.

## Main results

* `SurfaceKnot.TwistSpun.IsConstNear.eq_of_strip`: constancy on a strip;
* `SurfaceKnot.TwistSpun.IsConstNear.exists_neg_one` and
  `SurfaceKnot.TwistSpun.IsConstNear.exists_one`:
  the joins at the branch parameters.
-/

noncomputable section

open Real Set Filter Topology

namespace SurfaceKnot.TwistSpun

/-- The function is constant near every point off the closed lower decker set. -/
def IsConstNear {X : Type*} (F : ℝ × ℝ → X) : Prop :=
  ∀ q ∉ lowerSet, ∀ᶠ q' in 𝓝 q, F q' = F q

/-- The point has `i` curves of the first family passed and `m` more of the second. -/
def InStrip (m i : ℤ) (q : ℝ × ℝ) : Prop :=
  q ∉ lowerSet ∧ turnsPlus q = i ∧ turnsMinus q = i + m

theorem ne_of_notMem_lowerSet {φ t : ℝ} (h : (φ, t) ∉ lowerSet) (ht : t ∈ Icc (-2 : ℝ) 2) :
    (t ≠ 1 → ∀ k : ℤ, φ - deckerPlus t ≠ 2 * π * k) ∧
      (t ≠ -1 → ∀ k : ℤ, φ - deckerMinus t ≠ 2 * π * k) :=
  ⟨fun h1 k e => h ⟨ht, Or.inl ((mem_plus_iff ht h1).2 ⟨k, e⟩)⟩,
    fun h1 k e => h ⟨ht, Or.inr ((mem_minus_iff ht h1).2 ⟨k, e⟩)⟩⟩

theorem notMem_lowerSet {φ t : ℝ} (h1 : t ≠ 1) (h2 : t ≠ -1)
    (hp : ∀ k : ℤ, φ - deckerPlus t ≠ 2 * π * k) (hm : ∀ k : ℤ, φ - deckerMinus t ≠ 2 * π * k) :
    (φ, t) ∉ lowerSet := by
  rintro ⟨ht, hc | hc⟩
  · obtain ⟨k, hk⟩ := (mem_plus_iff ht h1).1 hc
    exact hp k hk
  · obtain ⟨k, hk⟩ := (mem_minus_iff ht h2).1 hc
    exact hm k hk

theorem floor_div_eq_and_ne {x : ℝ} {n : ℤ} :
    (⌊x / (2 * π)⌋ = n ∧ ∀ k : ℤ, x ≠ 2 * π * k) ↔ x ∈ Ioo (2 * π * n) (2 * π * (n + 1)) := by
  have h2 : (0 : ℝ) < 2 * π := by positivity
  rw [Int.floor_eq_iff, le_div_iff₀ h2, div_lt_iff₀ h2]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, hne⟩
    exact ⟨lt_of_le_of_ne (by linarith) (hne n).symm, by linarith⟩
  · rintro ⟨hlo, hhi⟩
    refine ⟨⟨by linarith, by linarith⟩, fun k e => ?_⟩
    rw [e] at hlo hhi
    have a : n < k := by
      have := (mul_lt_mul_iff_right₀ h2).1 hlo
      exact_mod_cast this
    have b : k < n + 1 := by
      have := (mul_lt_mul_iff_right₀ h2).1 hhi
      exact_mod_cast this
    omega

theorem inStrip_iff {m i : ℤ} {φ t : ℝ} (ht : t ∈ Icc (-2 : ℝ) 2) (h1 : t ≠ 1) (h2 : t ≠ -1) :
    InStrip m i (φ, t) ↔ φ - deckerPlus t ∈ Ioo (2 * π * i) (2 * π * (i + 1)) ∧
      φ - deckerMinus t ∈ Ioo (2 * π * (i + m : ℤ)) (2 * π * ((i + m : ℤ) + 1)) := by
  rw [← floor_div_eq_and_ne, ← floor_div_eq_and_ne]
  constructor
  · rintro ⟨hn, hp, hm⟩
    exact ⟨⟨hp, (ne_of_notMem_lowerSet hn ht).1 h1⟩, hm, (ne_of_notMem_lowerSet hn ht).2 h2⟩
  · rintro ⟨⟨hp, hp'⟩, hm, hm'⟩
    exact ⟨notMem_lowerSet h1 h2 hp' hm', hp, hm⟩

/-- The two families differ by about `m` turns at a point of the strip. -/
theorem InStrip.gap_mem {m i : ℤ} {q : ℝ × ℝ} (h : InStrip m i q) :
    deckerPlus q.2 - deckerMinus q.2 ∈ Ioo (2 * π * (m - 1)) (2 * π * (m + 1)) := by
  obtain ⟨-, hp, hm⟩ := h
  have h2 : (0 : ℝ) < 2 * π := by positivity
  simp only [turnsPlus, turnsMinus, Int.floor_eq_iff, le_div_iff₀ h2, div_lt_iff₀ h2] at hp hm
  push_cast at hm
  constructor <;> nlinarith [hp.1, hp.2, hm.1, hm.2]

namespace IsConstNear

variable {X : Type*} {F : ℝ × ℝ → X}

theorem eq_of_isPreconnected (hF : IsConstNear F) {S : Set (ℝ × ℝ)} (hS : IsPreconnected S)
    (h : ∀ q ∈ S, q ∉ lowerSet) {p q : ℝ × ℝ} (hp : p ∈ S) (hq : q ∈ S) : F p = F q := by
  have := Subtype.preconnectedSpace hS
  have hl : IsLocallyConstant fun x : S => F x.1 :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun x =>
      (continuous_subtype_val.tendsto x).eventually (hF x.1 (h x.1 x.2))
  exact hl.apply_eq_of_preconnectedSpace ⟨p, hp⟩ ⟨q, hq⟩

/-- A function that is constant near the points off the lower decker set is constant on a strip
over an interval free of branch points. -/
theorem eq_of_strip (hF : IsConstNear F) {J : Set ℝ} (hJ : IsPreconnected J)
    (hI : J ⊆ Icc (-2) 2) (h1 : (1 : ℝ) ∉ J) (h2 : (-1 : ℝ) ∉ J) {m : ℤ}
    (hD : ∀ t ∈ J, deckerPlus t - deckerMinus t ∈ Ioo (2 * π * (m - 1)) (2 * π * (m + 1)))
    {i : ℤ} {p q : ℝ × ℝ} (hp : InStrip m i p) (hq : InStrip m i q) (hpJ : p.2 ∈ J)
    (hqJ : q.2 ∈ J) : F p = F q := by
  set lo : ℝ → ℝ := fun t => max (deckerPlus t + 2 * π * i) (deckerMinus t + 2 * π * (i + m : ℤ))
  set hi : ℝ → ℝ := fun t =>
    min (deckerPlus t + 2 * π * (i + 1)) (deckerMinus t + 2 * π * ((i + m : ℤ) + 1))
  have hne : ∀ t ∈ J, t ≠ 1 ∧ t ≠ -1 := fun t ht => ⟨fun e => h1 (e ▸ ht), fun e => h2 (e ▸ ht)⟩
  have hcp : ContinuousOn deckerPlus J := fun t ht =>
    (continuousAt_deckerPlus (hne t ht).1).continuousWithinAt
  have hcm : ContinuousOn deckerMinus J := fun t ht =>
    (continuousAt_deckerMinus (hne t ht).2).continuousWithinAt
  have hlo : ContinuousOn lo J := (hcp.add continuousOn_const).sup (hcm.add continuousOn_const)
  have hhi : ContinuousOn hi J := (hcp.add continuousOn_const).inf (hcm.add continuousOn_const)
  have hlh : ∀ t ∈ J, lo t < hi t := fun t ht => by
    obtain ⟨a, b⟩ := hD t ht
    simp only [lo, hi, max_lt_iff, lt_min_iff]
    push_cast
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [pi_pos]
  set S : Set (ℝ × ℝ) :=
    (fun p : ℝ × ℝ => (lo p.1 + p.2 * (hi p.1 - lo p.1), p.1)) '' (J ×ˢ Ioo (0 : ℝ) 1) with hS
  have hmem : ∀ r : ℝ × ℝ, r.2 ∈ J → (InStrip m i r ↔ r.1 ∈ Ioo (lo r.2) (hi r.2)) := fun r hr => by
    obtain ⟨φ, t⟩ := r
    rw [inStrip_iff (hI hr) (hne t hr).1 (hne t hr).2]
    simp only [lo, hi, mem_Ioo, max_lt_iff, lt_min_iff]
    constructor
    · rintro ⟨⟨a, b⟩, c, d⟩
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · rintro ⟨⟨a, c⟩, b, d⟩
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hin : ∀ r, InStrip m i r → r.2 ∈ J → r ∈ S := fun r hr hrJ => by
    obtain ⟨a, b⟩ := (hmem r hrJ).1 hr
    refine ⟨(r.2, (r.1 - lo r.2) / (hi r.2 - lo r.2)), ⟨hrJ, ?_⟩, ?_⟩
    · exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
    · refine Prod.ext ?_ rfl
      show lo r.2 + (r.1 - lo r.2) / (hi r.2 - lo r.2) * (hi r.2 - lo r.2) = r.1
      rw [div_mul_cancel₀ _ (by linarith : hi r.2 - lo r.2 ≠ 0)]
      ring
  refine hF.eq_of_isPreconnected (S := S) ((hJ.prod isPreconnected_Ioo).image _ ?_) ?_
    (hin p hp hpJ) (hin q hq hqJ)
  · have hfst : ContinuousOn Prod.fst (J ×ˢ Ioo (0 : ℝ) 1) := continuous_fst.continuousOn
    have l := hlo.comp hfst fun x hx => hx.1
    have r := hhi.comp hfst fun x hx => hx.1
    exact (l.add (continuous_snd.continuousOn.mul (r.sub l))).prodMk hfst
  · rintro _ ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩
    refine ((hmem _ ht).2 ⟨?_, ?_⟩).1
    · have := mul_pos hs.1 (sub_pos.2 (hlh t ht))
      show lo t < lo t + s * (hi t - lo t)
      linarith
    · have := mul_lt_mul_of_pos_right hs.2 (sub_pos.2 (hlh t ht))
      show lo t + s * (hi t - lo t) < hi t
      linarith

/-- The strips on the two sides of a point off the lower decker set at the parameter `-1` join. -/
theorem exists_neg_one (hF : IsConstNear F) {i j j' : ℤ} {φ : ℝ}
    (hn : φ - deckerPlus (-1) ∈ Ioo (2 * π * i) (2 * π * (i + 1)))
    (hR : φ - deckerMinus (-1) ∈ Ioo (2 * π * (i + j : ℤ)) (2 * π * ((i + j : ℤ) + 1)))
    (hL : φ - deckerMinus (-1) - π ∈ Ioo (2 * π * (i + j' : ℤ)) (2 * π * ((i + j' : ℤ) + 1)))
    (U : Set ℝ) (hU : U ∈ 𝓝 (-1 : ℝ)) :
    ∃ p q : ℝ × ℝ, p.2 ∈ U ∩ Ioo (-2) (-1) ∧ q.2 ∈ U ∩ Ioo (-1) 0 ∧
      InStrip j' i p ∧ InStrip j i q ∧ F p = F q := by
  have hnot : (φ, (-1 : ℝ)) ∉ lowerSet := by
    rintro ⟨ht, hc | hc⟩
    · obtain ⟨k, hk⟩ := (mem_plus_iff ht (by norm_num)).1 hc
      exact (floor_div_eq_and_ne.2 hn).2 k hk
    · have hd : deckerMinus (-1) = chordAngle (thirdRight (-1)) := by
        simp [deckerMinus]
      rw [← hd] at hc
      obtain ⟨l, hl⟩ := sin_eq_zero_iff.1 hc.1
      rcases Int.even_or_odd l with ⟨c, hc'⟩ | ⟨c, hc'⟩
      · exact (floor_div_eq_and_ne.2 hR).2 c (by rw [← hl, hc']; push_cast; ring)
      · exact (floor_div_eq_and_ne.2 hL).2 c (by rw [← hl, hc']; push_cast; ring)
  set g : ℝ → ℝ := fun t => φ - chordAngle (thirdRight t)
  have hg : Continuous g :=
    continuous_const.sub (continuous_chordAngle.comp continuous_thirdRight)
  have hg1 : g (-1) = φ - deckerMinus (-1) := by simp [g, deckerMinus]
  have hline : Tendsto (fun t => ((φ, t) : ℝ × ℝ)) (𝓝 (-1)) (𝓝 (φ, -1)) :=
    (continuous_const.prodMk continuous_id).tendsto _
  have hev : ∀ᶠ t in 𝓝 (-1 : ℝ), F (φ, t) = F (φ, -1) ∧
      φ - deckerPlus t ∈ Ioo (2 * π * i) (2 * π * (i + 1)) ∧
      g t ∈ Ioo (2 * π * (i + j : ℤ)) (2 * π * ((i + j : ℤ) + 1)) ∧
      g t - π ∈ Ioo (2 * π * (i + j' : ℤ)) (2 * π * ((i + j' : ℤ) + 1)) ∧
      t ∈ U ∧ t ∈ Ioo (-2 : ℝ) 0 :=
    (hline.eventually (hF _ hnot)).and
      (((continuousAt_const.sub (continuousAt_deckerPlus (by norm_num))).eventually
          (isOpen_Ioo.mem_nhds hn)).and
        ((hg.continuousAt.eventually (isOpen_Ioo.mem_nhds (hg1 ▸ hR))).and
          (((hg.sub continuous_const).continuousAt.eventually
              (isOpen_Ioo.mem_nhds (show g (-1) - π ∈ _ from hg1 ▸ hL))).and
            (Filter.Eventually.and hU (Ioo_mem_nhds (by norm_num) (by norm_num))))))
  obtain ⟨s, ⟨hFs, hps, -, hLs, hsU, hsI⟩, hs⟩ :=
    ((eventually_nhdsWithin_of_eventually_nhds hev).and
      (eventually_mem_nhdsWithin (s := Iio (-1 : ℝ)))).exists
  obtain ⟨t, ⟨hFt, hpt, hRt, -, htU, htI⟩, ht⟩ :=
    ((eventually_nhdsWithin_of_eventually_nhds hev).and
      (eventually_mem_nhdsWithin (s := Ioi (-1 : ℝ)))).exists
  have hs' : s < -1 := hs
  have ht' : -1 < t := ht
  refine ⟨(φ, s), (φ, t), ⟨hsU, hsI.1, hs'⟩, ⟨htU, ht', htI.2⟩,
    (inStrip_iff ⟨hsI.1.le, by linarith⟩ (by linarith) hs'.ne).2 ⟨hps, ?_⟩,
    (inStrip_iff ⟨hsI.1.le.trans (by linarith), by linarith [htI.2]⟩ (by linarith [htI.2])
      ht'.ne').2 ⟨hpt, ?_⟩, hFs.trans hFt.symm⟩
  · rw [deckerMinus, if_pos hs', ← sub_sub]; exact hLs
  · rw [deckerMinus, if_neg (not_lt.2 ht'.le), add_zero]; exact hRt

/-- The strips on the two sides of a point off the lower decker set at the parameter `1` join. -/
theorem exists_one (hF : IsConstNear F) {i i' j : ℤ} {φ : ℝ}
    (hn : φ - deckerMinus 1 ∈ Ioo (2 * π * j) (2 * π * (j + 1)))
    (hR : φ - deckerPlus 1 ∈ Ioo (2 * π * i) (2 * π * (i + 1)))
    (hL : φ - deckerPlus 1 - π ∈ Ioo (2 * π * i') (2 * π * (i' + 1)))
    (U : Set ℝ) (hU : U ∈ 𝓝 (1 : ℝ)) :
    ∃ p q : ℝ × ℝ, p.2 ∈ U ∩ Ioo 0 1 ∧ q.2 ∈ U ∩ Ioo 1 2 ∧
      InStrip (j - i') i' p ∧ InStrip (j - i) i q ∧ F p = F q := by
  have hnot : (φ, (1 : ℝ)) ∉ lowerSet := by
    rintro ⟨ht, hc | hc⟩
    · have hd : deckerPlus 1 = chordAngle (thirdLeft 1) := by simp [deckerPlus]
      rw [← hd] at hc
      obtain ⟨l, hl⟩ := sin_eq_zero_iff.1 hc.1
      rcases Int.even_or_odd l with ⟨c, hc'⟩ | ⟨c, hc'⟩
      · exact (floor_div_eq_and_ne.2 hR).2 c (by rw [← hl, hc']; push_cast; ring)
      · exact (floor_div_eq_and_ne.2 hL).2 c (by rw [← hl, hc']; push_cast; ring)
    · obtain ⟨k, hk⟩ := (mem_minus_iff ht (by norm_num)).1 hc
      exact (floor_div_eq_and_ne.2 hn).2 k hk
  set g : ℝ → ℝ := fun t => φ - chordAngle (thirdLeft t)
  have hg : Continuous g :=
    continuous_const.sub (continuous_chordAngle.comp continuous_thirdLeft)
  have hg1 : g 1 = φ - deckerPlus 1 := by simp [g, deckerPlus]
  have hline : Tendsto (fun t => ((φ, t) : ℝ × ℝ)) (𝓝 1) (𝓝 (φ, 1)) :=
    (continuous_const.prodMk continuous_id).tendsto _
  have hev : ∀ᶠ t in 𝓝 (1 : ℝ), F (φ, t) = F (φ, 1) ∧
      φ - deckerMinus t ∈ Ioo (2 * π * j) (2 * π * (j + 1)) ∧
      g t ∈ Ioo (2 * π * i) (2 * π * (i + 1)) ∧
      g t - π ∈ Ioo (2 * π * i') (2 * π * (i' + 1)) ∧ t ∈ U ∧ t ∈ Ioo (0 : ℝ) 2 :=
    (hline.eventually (hF _ hnot)).and
      (((continuousAt_const.sub (continuousAt_deckerMinus (by norm_num))).eventually
          (isOpen_Ioo.mem_nhds hn)).and
        ((hg.continuousAt.eventually (isOpen_Ioo.mem_nhds (hg1 ▸ hR))).and
          (((hg.sub continuous_const).continuousAt.eventually
              (isOpen_Ioo.mem_nhds (show g 1 - π ∈ _ from hg1 ▸ hL))).and
            (Filter.Eventually.and hU (Ioo_mem_nhds (by norm_num) (by norm_num))))))
  obtain ⟨s, ⟨hFs, hps, -, hLs, hsU, hsI⟩, hs⟩ :=
    ((eventually_nhdsWithin_of_eventually_nhds hev).and
      (eventually_mem_nhdsWithin (s := Iio (1 : ℝ)))).exists
  obtain ⟨t, ⟨hFt, hpt, hRt, -, htU, htI⟩, ht⟩ :=
    ((eventually_nhdsWithin_of_eventually_nhds hev).and
      (eventually_mem_nhdsWithin (s := Ioi (1 : ℝ)))).exists
  have hs' : s < 1 := hs
  have ht' : 1 < t := ht
  refine ⟨(φ, s), (φ, t), ⟨hsU, hsI.1, hs'⟩, ⟨htU, ht', htI.2⟩,
    (inStrip_iff ⟨by linarith [hsI.1], by linarith⟩ hs'.ne (by linarith [hsI.1])).2 ⟨?_, ?_⟩,
    (inStrip_iff ⟨by linarith, htI.2.le⟩ ht'.ne' (by linarith)).2 ⟨?_, ?_⟩, hFs.trans hFt.symm⟩
  · rw [deckerPlus, if_pos hs', ← sub_sub]; exact hLs
  · rw [add_sub_cancel]; exact hps
  · rw [deckerPlus, if_neg (not_lt.2 ht'.le), add_zero]; exact hRt
  · rw [add_sub_cancel]; exact hpt

end IsConstNear

end SurfaceKnot.TwistSpun
