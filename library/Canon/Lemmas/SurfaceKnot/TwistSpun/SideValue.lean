/-
The standard colouring just off a point below others.
-/
import Canon.Lemmas.SurfaceKnot.TwistSpun.Side

/-!
# The colour just off a point below others

A curve that leaves a point below others to the negative side of all sheets above runs at once
off the lower decker set, and the standard colouring along it is `sideShift`.  With one sheet
above, the values on the two sides and the value at the point above add up to zero.

## Main results

* `SurfaceKnot.TwistSpun.eventually_sideShift`: the value along such curves;
* `SurfaceKnot.TwistSpun.sideShift_add_neg`: the sum;
* `SurfaceKnot.TwistSpun.exists_negative_direction`: such directions exist.
-/

noncomputable section

open Real Set Filter
open scoped Topology

namespace SurfaceKnot.TwistSpun

variable {φ t : ℝ} {ε : ℝ} {γ : ℝ → ℝ × ℝ} {x : ℝ × ℝ}

theorem exists_plus_of_isBelow (ht : t ∈ Icc (-2 : ℝ) 2) (h : IsBelow φ t (thirdRight t))
    (ht' : t ∈ Ioo (-2 : ℝ) 2) : t ≠ 1 ∧ ∃ k : ℤ, φ - deckerPlus t = 2 * π * k := by
  have h1 : t ≠ 1 := by
    rintro rfl
    rw [(thirdLeft_eq (a := 1) (b := -2) (c := 1) (by norm_num) (by norm_num) (by norm_num)).2] at h
    exact lt_irrefl _ h.2.2
  obtain ⟨-, ⟨-, hs, hp⟩ | ⟨e, -⟩⟩ := isBelow_iff.1 h
  · exact ⟨h1, (mem_plus_iff ht h1).1 ⟨hs, hp.le⟩⟩
  · exact absurd e (thirdLeft_lt_thirdRight ht').ne'

theorem exists_minus_of_isBelow (ht : t ∈ Icc (-2 : ℝ) 2) (h : IsBelow φ t (thirdLeft t))
    (ht' : t ∈ Ioo (-2 : ℝ) 2) : t ≠ -1 ∧ ∃ k : ℤ, φ - deckerMinus t = 2 * π * k := by
  have h1 : t ≠ -1 := by
    rintro rfl
    rw [(thirdLeft_eq (a := -1) (b := -1) (c := 2) (by norm_num) (by norm_num) (by norm_num)).1] at h
    exact lt_irrefl _ h.2.2
  obtain ⟨-, ⟨e, -⟩ | ⟨-, hs, hp⟩⟩ := isBelow_iff.1 h
  · exact absurd e (thirdLeft_lt_thirdRight ht').ne
  · exact ⟨h1, (mem_minus_iff ht h1).1 ⟨hs, hp.le⟩⟩

theorem isBelow_of_plus (ht : t ∈ Ioo (-2 : ℝ) 2) (h1 : t ≠ 1) {k : ℤ}
    (hk : φ - deckerPlus t = 2 * π * k) : IsBelow φ t (thirdRight t) := by
  have ht' := Ioo_subset_Icc_self ht
  obtain ⟨hs, hp⟩ := (mem_plus_iff ht' h1).2 ⟨k, hk⟩
  refine isBelow_iff.2 ⟨ht', Or.inl ⟨rfl, hs, lt_of_le_of_ne hp fun e => ?_⟩⟩
  rcases mul_eq_zero.1 e.symm with e | e
  · rcases lt_or_gt_of_ne h1 with h | h
    · linarith [lt_thirdRight ⟨ht'.1, h⟩]
    · linarith [thirdRight_lt ⟨h, ht'.2⟩]
  · have := sin_sq_add_cos_sq (φ - chordAngle (thirdLeft t))
    rw [hs, e] at this
    norm_num at this

theorem isBelow_of_minus (ht : t ∈ Ioo (-2 : ℝ) 2) (h1 : t ≠ -1) {k : ℤ}
    (hk : φ - deckerMinus t = 2 * π * k) : IsBelow φ t (thirdLeft t) := by
  have ht' := Ioo_subset_Icc_self ht
  obtain ⟨hs, hp⟩ := (mem_minus_iff ht' h1).2 ⟨k, hk⟩
  refine isBelow_iff.2 ⟨ht', Or.inr ⟨rfl, hs, lt_of_le_of_ne hp fun e => ?_⟩⟩
  rcases mul_eq_zero.1 e.symm with e | e
  · rcases lt_or_gt_of_ne h1 with h | h
    · linarith [lt_thirdLeft ⟨ht'.1, h⟩]
    · linarith [thirdLeft_lt ⟨h, ht'.2⟩]
  · have := sin_sq_add_cos_sq (φ - chordAngle (thirdRight t))
    rw [hs, e] at this
    norm_num at this

theorem eventually_third_mem (ht : t ∈ Ioo (-2 : ℝ) 2) : ∀ᶠ s in 𝓝 t,
    (|s| ≤ 2 ∧ |thirdRight s| ≤ 2 ∧ thirdRight s ^ 2 + thirdRight s * s + s ^ 2 = 3) ∧
      |s| ≤ 2 ∧ |thirdLeft s| ≤ 2 ∧ thirdLeft s ^ 2 + thirdLeft s * s + s ^ 2 = 3 := by
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  have hs' : s ∈ Icc (-2 : ℝ) 2 := Ioo_subset_Icc_self hs
  exact ⟨⟨abs_le.2 hs', (abs_third_le hs').2, by linarith [quad_third hs' (Or.inr rfl)]⟩,
    abs_le.2 hs', (abs_third_le hs').1, by linarith [quad_third hs' (Or.inl rfl)]⟩

theorem tendsto_of_hasDerivAt (hγ0 : γ 0 = (φ, t)) (hγ : HasDerivAt γ x 0) :
    Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 (φ, t)) :=
  hγ0 ▸ hγ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- A continuous angle near a turn is between two turns. -/
theorem eventually_mem_turn {X : Type*} [TopologicalSpace X] {y : X} {f : X → ℝ}
    (hf : ContinuousAt f y) (h : ∀ k : ℤ, f y ≠ 2 * π * k) :
    ∀ᶠ z in 𝓝 y, f z ∈ Ioo (2 * π * ⌊f y / (2 * π)⌋) (2 * π * (⌊f y / (2 * π)⌋ + 1)) :=
  hf.eventually (isOpen_Ioo.mem_nhds (floor_div_eq_and_ne.1 ⟨rfl, h⟩))

theorem eventually_plus (ht : t ∈ Ioo (-2 : ℝ) 2) (h1 : t ≠ 1)
    (hneg : ∀ w, IsBelow φ t w → ε * crossRate φ t w x < 0) (hγ0 : γ 0 = (φ, t))
    (hγ : HasDerivAt γ x 0) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), (γ s).1 - deckerPlus (γ s).2 ∈
      Ioo (2 * π * (turnsPlus (φ, t) - sideCount ε (φ, t) (thirdRight t) : ℤ))
        (2 * π * ((turnsPlus (φ, t) - sideCount ε (φ, t) (thirdRight t) : ℤ) + 1)) := by
  have hγt := tendsto_of_hasDerivAt hγ0 hγ
  have hcont : ContinuousAt (fun q : ℝ × ℝ => q.1 - deckerPlus q.2) (φ, t) :=
    continuous_fst.continuousAt.sub (ContinuousAt.comp (g := deckerPlus) (f := Prod.snd)
      (x := ((φ, t) : ℝ × ℝ)) (continuousAt_deckerPlus h1) continuous_snd.continuousAt)
  by_cases hb : IsBelow φ t (thirdRight t)
  · obtain ⟨-, k, hk⟩ := exists_plus_of_isBelow (Ioo_subset_Icc_self ht) hb ht
    have hG' : ∀ᶠ s in 𝓝 t, ∃ τ : ℝ, 0 < τ * (s - thirdRight s) ∧
        sin (deckerPlus s - chordAngle (-s - thirdRight s)) = 0 ∧
        cos (deckerPlus s - chordAngle (-s - thirdRight s)) = τ := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2, eventually_ne_nhds h1] with s hs hs1
      rw [show -s - thirdRight s = thirdLeft s by linarith [thirdLeft_add_thirdRight s]]
      rcases lt_or_gt_of_ne hs1 with c | c
      · exact ⟨-1, by linarith [lt_thirdRight ⟨hs.1.le, c⟩], by simp [deckerPlus, c],
          by simp [deckerPlus, c]⟩
      · exact ⟨1, by linarith [thirdRight_lt ⟨c, hs.2.le⟩], by simp [deckerPlus, c.not_gt],
          by simp [deckerPlus, c.not_gt]⟩
    have hside := eventually_side_of_family (U := thirdRight) (G := deckerPlus)
      (differentiableAt_third ht).2 ((eventually_third_mem ht).mono fun s hs => hs.1)
      (continuousAt_deckerPlus h1) hG' hk hb (deriv_trefoilX_over_ne_zero ht hb) hγ0 hγ
      (hneg _ hb)
    have hn : turnsPlus (φ, t) = k := by
      simp only [turnsPlus, hk]
      rw [mul_div_cancel_left₀ _ (by positivity), Int.floor_intCast]
    have hnear := hγt.eventually (hcont.eventually (Ioo_mem_nhds
      (show 2 * π * ((k : ℝ) - 1) < φ - deckerPlus t by rw [hk]; linarith [pi_pos])
      (show φ - deckerPlus t < 2 * π * ((k : ℝ) + 1) by rw [hk]; linarith [pi_pos])))
    filter_upwards [hside, hnear] with s ⟨hne, hiff⟩ ⟨hlo, hhi⟩
    simp only [sideCount, hb, true_and, hn]
    split_ifs with h <;> push_cast
    · exact ⟨hlo, by linarith [hiff.2 h]⟩
    · have hge := lt_of_le_of_ne (not_lt.1 fun h' => h (hiff.1 h')) hne.symm
      exact ⟨by linarith, by linarith⟩
  · have hk : ∀ k : ℤ, φ - deckerPlus t ≠ 2 * π * k := fun k e => hb (isBelow_of_plus ht h1 e)
    filter_upwards [hγt.eventually (eventually_mem_turn hcont hk)] with s hs
    simp only [sideCount, hb, false_and, if_false, sub_zero]
    exact hs

theorem eventually_minus (ht : t ∈ Ioo (-2 : ℝ) 2) (h1 : t ≠ -1)
    (hneg : ∀ w, IsBelow φ t w → ε * crossRate φ t w x < 0) (hγ0 : γ 0 = (φ, t))
    (hγ : HasDerivAt γ x 0) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), (γ s).1 - deckerMinus (γ s).2 ∈
      Ioo (2 * π * (turnsMinus (φ, t) - sideCount ε (φ, t) (thirdLeft t) : ℤ))
        (2 * π * ((turnsMinus (φ, t) - sideCount ε (φ, t) (thirdLeft t) : ℤ) + 1)) := by
  have hγt := tendsto_of_hasDerivAt hγ0 hγ
  have hcont : ContinuousAt (fun q : ℝ × ℝ => q.1 - deckerMinus q.2) (φ, t) :=
    continuous_fst.continuousAt.sub (ContinuousAt.comp (g := deckerMinus) (f := Prod.snd)
      (x := ((φ, t) : ℝ × ℝ)) (continuousAt_deckerMinus h1) continuous_snd.continuousAt)
  by_cases hb : IsBelow φ t (thirdLeft t)
  · obtain ⟨-, k, hk⟩ := exists_minus_of_isBelow (Ioo_subset_Icc_self ht) hb ht
    have hG' : ∀ᶠ s in 𝓝 t, ∃ τ : ℝ, 0 < τ * (s - thirdLeft s) ∧
        sin (deckerMinus s - chordAngle (-s - thirdLeft s)) = 0 ∧
        cos (deckerMinus s - chordAngle (-s - thirdLeft s)) = τ := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2, eventually_ne_nhds h1] with s hs hs1
      rw [show -s - thirdLeft s = thirdRight s by linarith [thirdLeft_add_thirdRight s]]
      rcases lt_or_gt_of_ne hs1 with c | c
      · exact ⟨-1, by linarith [lt_thirdLeft ⟨hs.1.le, c⟩], by simp [deckerMinus, c],
          by simp [deckerMinus, c]⟩
      · exact ⟨1, by linarith [thirdLeft_lt ⟨c, hs.2.le⟩], by simp [deckerMinus, c.not_gt],
          by simp [deckerMinus, c.not_gt]⟩
    have hside := eventually_side_of_family (U := thirdLeft) (G := deckerMinus)
      (differentiableAt_third ht).1 ((eventually_third_mem ht).mono fun s hs => hs.2)
      (continuousAt_deckerMinus h1) hG' hk hb (deriv_trefoilX_over_ne_zero ht hb) hγ0 hγ
      (hneg _ hb)
    have hn : turnsMinus (φ, t) = k := by
      simp only [turnsMinus, hk]
      rw [mul_div_cancel_left₀ _ (by positivity), Int.floor_intCast]
    have hnear := hγt.eventually (hcont.eventually (Ioo_mem_nhds
      (show 2 * π * ((k : ℝ) - 1) < φ - deckerMinus t by rw [hk]; linarith [pi_pos])
      (show φ - deckerMinus t < 2 * π * ((k : ℝ) + 1) by rw [hk]; linarith [pi_pos])))
    filter_upwards [hside, hnear] with s ⟨hne, hiff⟩ ⟨hlo, hhi⟩
    simp only [sideCount, hb, true_and, hn]
    split_ifs with h <;> push_cast
    · exact ⟨hlo, by linarith [hiff.2 h]⟩
    · have hge := lt_of_le_of_ne (not_lt.1 fun h' => h (hiff.1 h')) hne.symm
      exact ⟨by linarith, by linarith⟩
  · have hk : ∀ k : ℤ, φ - deckerMinus t ≠ 2 * π * k := fun k e => hb (isBelow_of_minus ht h1 e)
    filter_upwards [hγt.eventually (eventually_mem_turn hcont hk)] with s hs
    simp only [sideCount, hb, false_and, if_false, sub_zero]
    exact hs

theorem eventually_sideShift_regular (ht : t ∈ Ioo (-2 : ℝ) 2) (h1 : t ≠ 1) (h2 : t ≠ -1)
    (hneg : ∀ w, IsBelow φ t w → ε * crossRate φ t w x < 0) (hγ0 : γ 0 = (φ, t))
    (hγ : HasDerivAt γ x 0) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), γ s ∉ lowerSet ∧ colourShift (γ s) = sideShift ε (φ, t) := by
  set n := turnsPlus (φ, t) - sideCount ε (φ, t) (thirdRight t)
  set m := turnsMinus (φ, t) - sideCount ε (φ, t) (thirdLeft t)
  have hsnd : Tendsto (fun s => (γ s).2) (𝓝[>] (0 : ℝ)) (𝓝 t) :=
    (continuous_snd.tendsto _).comp (tendsto_of_hasDerivAt hγ0 hγ)
  have hkey : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      γ s ∉ lowerSet ∧ turnsPlus (γ s) = n ∧ turnsMinus (γ s) = m ∧ (γ s).2 ∈ Ioo (-2 : ℝ) 2 := by
    filter_upwards [eventually_plus ht h1 hneg hγ0 hγ, eventually_minus ht h2 hneg hγ0 hγ,
      hsnd.eventually (Ioo_mem_nhds ht.1 ht.2), hsnd.eventually (eventually_ne_nhds h1),
      hsnd.eventually (eventually_ne_nhds h2)] with s hp hm hI h1' h2'
    have hp' := floor_div_eq_and_ne.2 hp
    have hm' := floor_div_eq_and_ne.2 hm
    exact ⟨notMem_lowerSet h1' h2' hp'.2 hm'.2, hp'.1, hm'.1, hI⟩
  have hgap : t = 0 → n - m = -3 ∨ n - m = -2 := by
    intro h0
    have hev : ∀ᶠ r in 𝓝 t, deckerPlus r - deckerMinus r ∈
        Ioo (2 * π * ((2 : ℤ) : ℝ)) (2 * π * (((2 : ℤ) : ℝ) + 1)) :=
      ((continuousAt_deckerPlus h1).sub (continuousAt_deckerMinus h2)).eventually
        (isOpen_Ioo.mem_nhds (show deckerPlus t - deckerMinus t ∈ _ from h0 ▸ deckerGap_zero))
    obtain ⟨s, ⟨-, hn, hm, -⟩, hs⟩ := (hkey.and (hsnd.eventually hev)).exists
    have := turns_sub (γ s).1 (γ s).2 hs
    rw [hn, hm] at this
    omega
  filter_upwards [hkey, hsnd.eventually (shiftOfTurns_sign (n := n) (m := m) hgap)]
    with s ⟨hl, hn, hm, hI⟩ hsg
  refine ⟨hl, ?_⟩
  rw [colourShift, if_pos hI, hn, hm, hsg, sideShift, if_pos ht]

theorem eventually_sideShift_one (hneg : ∀ w, IsBelow φ 1 w → ε * crossRate φ 1 w x < 0)
    (hb : ∃ w, IsBelow φ 1 w) (hγ0 : γ 0 = (φ, 1)) (hγ : HasDerivAt γ x 0) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), γ s ∉ lowerSet ∧ colourShift (γ s) = sideShift ε (φ, 1) := by
  have h1I : (1 : ℝ) ∈ Ioo (-2 : ℝ) 2 := by norm_num
  have hR := (thirdLeft_eq (a := 1) (b := -2) (c := 1) (by norm_num) (by norm_num) (by norm_num)).2
  have hnoR : ¬ IsBelow φ 1 (thirdRight 1) := fun h => by rw [hR] at h; exact lt_irrefl _ h.2.2
  obtain ⟨w, hw⟩ := hb
  obtain ⟨-, ⟨rfl, -⟩ | ⟨rfl, hsin, -⟩⟩ := isBelow_iff.1 hw
  · exact absurd hw hnoR
  obtain ⟨-, k, hk⟩ := exists_minus_of_isBelow (Ioo_subset_Icc_self h1I) hw h1I
  have hoff : sin (φ - chordAngle (thirdLeft 1)) ≠ 0 := fun h =>
    not_both h1I (by norm_num [cubic]) h hsin
  have hγt := tendsto_of_hasDerivAt hγ0 hγ
  have hoff' : ∀ᶠ q in 𝓝 ((φ, 1) : ℝ × ℝ), sin (q.1 - chordAngle (thirdLeft q.2)) ≠ 0 :=
    (continuous_sin.comp (continuous_fst.sub (continuous_chordAngle.comp
      (continuous_thirdLeft.comp continuous_snd)))).continuousAt.eventually_ne hoff
  set m := turnsMinus (φ, 1) - sideCount ε (φ, 1) (thirdLeft 1)
  have hM : turnsMinus (φ, 1) = k := by
    simp only [turnsMinus, hk]
    rw [mul_div_cancel_left₀ _ (by positivity), Int.floor_intCast]
  have hN : turnsPlus (φ, 1) = k - 1 - 1 :=
    exact_sub' (a := φ - deckerPlus 1) (b := φ - deckerMinus 1) (j := 1) hk (by
      rw [sub_sub_sub_cancel_left]; exact decker_gap_near_one.self_of_nhds)
  have hval : sideShift ε (φ, 1) = if Even m then 1 else -1 := by
    rw [sideShift, if_pos (show ((φ, (1 : ℝ)) : ℝ × ℝ).2 ∈ Ioo (-2 : ℝ) 2 from h1I),
      decide_eq_false (show ¬ ((φ, (1 : ℝ)) : ℝ × ℝ).2 < 0 by norm_num), shiftOfTurns_of_sub]
    · simp [m]
    · have : sideCount ε (φ, 1) (thirdRight 1) = 0 := if_neg fun h => hnoR h.1
      rw [this, hN, hM]
      simp only [sideCount]
      split_ifs <;> omega
  filter_upwards [eventually_minus h1I (by norm_num) hneg hγ0 hγ, hγt.eventually hoff',
    ((continuous_snd.tendsto _).comp hγt).eventually (decker_gap_near_one.and
      (Ioo_mem_nhds (show (0 : ℝ) < 1 by norm_num) (show (1 : ℝ) < 2 by norm_num)))]
    with s hm hs ⟨hg, hI⟩
  have hg' := hg
  obtain ⟨hm', hne⟩ := floor_div_eq_and_ne.2 hm
  have hI : (γ s).2 ∈ Ioo (0 : ℝ) 2 := hI
  refine ⟨?_, ?_⟩
  · rintro ⟨hI', ⟨hc, -⟩ | hc⟩
    · exact hs hc
    · obtain ⟨j, hj⟩ := (mem_minus_iff hI' (by linarith [hI.1])).1 hc
      exact hne j hj
  · rw [colourShift, if_pos (show (γ s).2 ∈ Ioo (-2 : ℝ) 2 from ⟨by linarith [hI.1], hI.2⟩),
      decide_eq_false (not_lt.2 hI.1.le),
      shiftOfTurns_of_sub _ (by simpa using turns_sub (γ s).1 (γ s).2 hg'), hval]
    simp only [Bool.false_eq_true, if_false]
    rw [show turnsMinus (γ s) = m from hm']

theorem eventually_sideShift_neg_one (hneg : ∀ w, IsBelow φ (-1) w → ε * crossRate φ (-1) w x < 0)
    (hb : ∃ w, IsBelow φ (-1) w) (hγ0 : γ 0 = (φ, -1)) (hγ : HasDerivAt γ x 0) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), γ s ∉ lowerSet ∧ colourShift (γ s) = sideShift ε (φ, -1) := by
  have h1I : (-1 : ℝ) ∈ Ioo (-2 : ℝ) 2 := by norm_num
  have hL := (thirdLeft_eq (a := -1) (b := -1) (c := 2) (by norm_num) (by norm_num) (by norm_num)).1
  have hnoL : ¬ IsBelow φ (-1) (thirdLeft (-1)) := fun h => by
    rw [hL] at h; exact lt_irrefl _ h.2.2
  obtain ⟨w, hw⟩ := hb
  obtain ⟨-, ⟨rfl, hsin, -⟩ | ⟨rfl, -⟩⟩ := isBelow_iff.1 hw
  swap
  · exact absurd hw hnoL
  obtain ⟨-, k, hk⟩ := exists_plus_of_isBelow (Ioo_subset_Icc_self h1I) hw h1I
  have hoff : sin (φ - chordAngle (thirdRight (-1))) ≠ 0 := fun h =>
    not_both h1I (by norm_num [cubic]) hsin h
  have hγt := tendsto_of_hasDerivAt hγ0 hγ
  have hoff' : ∀ᶠ q in 𝓝 ((φ, -1) : ℝ × ℝ), sin (q.1 - chordAngle (thirdRight q.2)) ≠ 0 :=
    (continuous_sin.comp (continuous_fst.sub (continuous_chordAngle.comp
      (continuous_thirdRight.comp continuous_snd)))).continuousAt.eventually_ne hoff
  set n := turnsPlus (φ, -1) - sideCount ε (φ, -1) (thirdRight (-1))
  have hN : turnsPlus (φ, -1) = k := by
    simp only [turnsPlus, hk]
    rw [mul_div_cancel_left₀ _ (by positivity), Int.floor_intCast]
  have hM : turnsMinus (φ, -1) = k + 1 :=
    exact_sub (a := φ - deckerPlus (-1)) hk (by
      rw [sub_sub_sub_cancel_left]; exact decker_gap_near_neg_one.self_of_nhds)
  have hval : sideShift ε (φ, -1) = if Even n then 1 else -1 := by
    rw [sideShift, if_pos (show ((φ, (-1 : ℝ)) : ℝ × ℝ).2 ∈ Ioo (-2 : ℝ) 2 from h1I),
      decide_eq_true (show ((φ, (-1 : ℝ)) : ℝ × ℝ).2 < 0 by norm_num), shiftOfTurns_of_sub]
    · simp [n]
    · have : sideCount ε (φ, -1) (thirdLeft (-1)) = 0 := if_neg fun h => hnoL h.1
      rw [this, hN, hM]
      simp only [sideCount]
      split_ifs <;> omega
  filter_upwards [eventually_plus h1I (by norm_num) hneg hγ0 hγ, hγt.eventually hoff',
    ((continuous_snd.tendsto _).comp hγt).eventually (decker_gap_near_neg_one.and
      (Ioo_mem_nhds (show (-2 : ℝ) < -1 by norm_num) (show (-1 : ℝ) < 0 by norm_num)))]
    with s hp hs ⟨hg, hI⟩
  have hg' := hg
  obtain ⟨hn', hne⟩ := floor_div_eq_and_ne.2 hp
  have hI : (γ s).2 ∈ Ioo (-2 : ℝ) 0 := hI
  refine ⟨?_, ?_⟩
  · rintro ⟨hI', hc | ⟨hc, -⟩⟩
    · obtain ⟨j, hj⟩ := (mem_plus_iff hI' (by linarith [hI.2])).1 hc
      exact hne j hj
    · exact hs hc
  · rw [colourShift, if_pos (show (γ s).2 ∈ Ioo (-2 : ℝ) 2 from ⟨hI.1, by linarith [hI.2]⟩),
      decide_eq_true hI.2, shiftOfTurns_of_sub _ (by simpa using turns_sub (γ s).1 (γ s).2 hg'),
      hval]
    simp only [if_true]
    rw [show turnsPlus (γ s) = n from hn']

/-! ### The fold -/

/-- At the parameters `±2` the point below has the fold of its plane above it, at one angle modulo
a full turn. -/
theorem fold_data (ht : t = 2 ∨ t = -2) {w : ℝ} (h : IsBelow φ t w) :
    w = -t / 2 ∧ deriv trefoilX t = 9 ∧ deriv trefoilX w = 0 ∧ turnedSlope φ w < 0 ∧
      ∃ k : ℤ, φ - deckerPlus t = 2 * π * k ∧ deckerMinus t = deckerPlus t := by
  have e : thirdLeft t = -t / 2 ∧ thirdRight t = -t / 2 := by
    rcases ht with rfl | rfl <;> norm_num [thirdLeft, thirdRight]
  have hI : t ∈ Icc (-2 : ℝ) 2 := by rcases ht with rfl | rfl <;> norm_num
  have h1 : t ≠ 1 ∧ t ≠ -1 := by rcases ht with rfl | rfl <;> norm_num
  have hw : w = -t / 2 ∧ ∃ k : ℤ, φ - deckerPlus t = 2 * π * k := by
    obtain ⟨-, ⟨rfl, hs, hp⟩ | ⟨rfl, hs, hp⟩⟩ := isBelow_iff.1 h
    · exact ⟨e.2, (mem_plus_iff hI h1.1).1 ⟨hs, hp.le⟩⟩
    · refine ⟨e.1, (mem_plus_iff hI h1.1).1 ⟨?_, ?_⟩⟩
      · rw [e.1, ← e.2]; exact hs
      · rw [e.1, e.2]; rw [e.1, e.2] at hp; exact hp.le
  obtain ⟨rfl, k, hk⟩ := hw
  have heq : deckerMinus t = deckerPlus t := by
    rcases ht with rfl | rfl <;> norm_num [deckerPlus, deckerMinus, e]
  have hd : deckerPlus t = if t = 2 then 3 * π / 4 else π / 4 := by
    rcases ht with rfl | rfl
    · rw [if_pos rfl, deckerPlus, e.1, show -(2 : ℝ) / 2 = -1 by norm_num, chordAngle_neg,
        chordAngle_one, if_neg (by norm_num)]
      ring
    · rw [if_neg (by norm_num), deckerPlus, e.1, show -(-2 : ℝ) / 2 = 1 by norm_num,
        chordAngle_one, if_pos (by norm_num)]
      ring
  refine ⟨rfl, ?_, ?_, ?_, k, hk, heq⟩
  · rw [(deriv_trefoil_eq (abs_le.2 hI)).1]
    rcases ht with rfl | rfl <;> norm_num
  · rcases ht with rfl | rfl <;>
      rw [(deriv_trefoil_eq (by norm_num)).1] <;> norm_num
  · have hφ : φ = deckerPlus t + k * (2 * π) := by linarith
    rw [turnedSlope, hφ, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi, hd]
    have hr := sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num)
    rcases ht with rfl | rfl
    · rw [if_pos rfl, (deriv_trefoil_eq (by norm_num)).2.1, (deriv_trefoil_eq (by norm_num)).2.2,
        show 3 * π / 4 = π - π / 4 by ring, cos_pi_sub, sin_pi_sub, cos_pi_div_four,
        sin_pi_div_four]
      norm_num
      linarith
    · rw [if_neg (by norm_num), (deriv_trefoil_eq (by norm_num)).2.1,
        (deriv_trefoil_eq (by norm_num)).2.2, cos_pi_div_four, sin_pi_div_four]
      norm_num
      linarith

theorem eventually_sideShift_fold (hε : ε = 1 ∨ ε = -1) (ht : t = 2 ∨ t = -2)
    (hneg : ∀ w, IsBelow φ t w → ε * crossRate φ t w x < 0) (hb : ∃ w, IsBelow φ t w)
    (hγ0 : γ 0 = (φ, t)) (hγ : HasDerivAt γ x 0) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), γ s ∉ lowerSet ∧ colourShift (γ s) = sideShift ε (φ, t) := by
  obtain ⟨w, hw⟩ := hb
  obtain ⟨rfl, hXt, hXw, hH, k, hk, heq⟩ := fold_data ht hw
  have hx : ε * x.2 < 0 := by
    have := hneg _ hw
    simp only [crossRate, hXw, hXt, zero_mul, mul_zero, zero_sub, zero_add] at this
    nlinarith
  have hγt := tendsto_of_hasDerivAt hγ0 hγ
  have h2d : HasDerivAt (fun s => (γ s).2) x.2 0 :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hγ
  have h1d : HasDerivAt (fun s => (γ s).1) x.1 0 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hγ
  have hx0 : x.2 ≠ 0 := fun e => by rw [e, mul_zero] at hx; exact lt_irrefl _ hx
  by_cases hout : 0 < ε * t
  swap
  · have hval : sideShift ε (φ, t) = 0 := by
      rw [sideShift, if_neg (by rcases ht with rfl | rfl <;> simp), if_neg fun h => hout h.2]
    have hfar : ∀ᶠ s in 𝓝[>] (0 : ℝ), (γ s).2 ∉ Icc (-2 : ℝ) 2 := by
      rcases ht with rfl | rfl
      · filter_upwards [eventually_pos_right (h2d.sub_const 2) (by simp [hγ0])
          (by rcases hε with rfl | rfl <;> linarith)] with s hs h
        linarith [h.2]
      · filter_upwards [eventually_pos_right (h2d.neg.sub_const 2) (by simp [hγ0])
          (by rcases hε with rfl | rfl <;> linarith)] with s hs h
        simp only [Pi.neg_apply] at hs
        linarith [h.1]
    filter_upwards [hfar] with s hs
    exact ⟨fun h => hs h.1, by rw [hval, colourShift, if_neg fun h => hs (Ioo_subset_Icc_self h)]⟩
  have hval : sideShift ε (φ, t) =
      shiftOfTurns (decide (t < 0)) (k - 1) k := by
    rw [sideShift, if_neg (by rcases ht with rfl | rfl <;> simp), if_pos ⟨⟨_, hw⟩, hout⟩]
    simp only [turnsPlus, turnsMinus, heq, hk]
    rw [mul_div_cancel_left₀ _ (by positivity : (2 : ℝ) * π ≠ 0), Int.floor_intCast]
  have hI : t ∈ Icc (-2 : ℝ) 2 := by rcases ht with rfl | rfl <;> norm_num
  have hin : ∀ᶠ s in 𝓝[>] (0 : ℝ), (γ s).2 ∈ Ioo (-2 : ℝ) 2 ∧ (γ s).2 ≠ 1 ∧ (γ s).2 ≠ -1 ∧
      ((γ s).2 < 0 ↔ t < 0) ∧ ((γ s).2 < -1 ↔ t < 0) ∧ ((γ s).2 < 1 ↔ t < 0) := by
    have hsnd : Tendsto (fun s => (γ s).2) (𝓝[>] (0 : ℝ)) (𝓝 t) :=
      (continuous_snd.tendsto _).comp hγt
    rcases ht with rfl | rfl
    · filter_upwards [eventually_pos_right (h2d.const_sub 2) (by simp [hγ0])
        (by rcases hε with rfl | rfl <;> linarith),
        hsnd.eventually (eventually_gt_nhds (show (1 : ℝ) < 2 by norm_num))] with s hs hs'
      refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith,
        iff_of_false (by linarith) (by norm_num), iff_of_false (by linarith) (by norm_num),
        iff_of_false (by linarith) (by norm_num)⟩
    · filter_upwards [eventually_pos_right (h2d.add_const 2) (by simp [hγ0])
        (by rcases hε with rfl | rfl <;> linarith),
        hsnd.eventually (eventually_lt_nhds (show (-2 : ℝ) < -1 by norm_num))] with s hs hs'
      refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith,
        iff_of_true (by linarith) (by norm_num), iff_of_true hs' (by norm_num),
        iff_of_true (by linarith) (by norm_num)⟩
  set w := -t / 2
  set d := deriv chordAngle w
  have hψ : HasDerivAt chordAngle d w := (hasDerivAt_chordAngle w).differentiableAt.hasDerivAt
  have hd : d < 0 := by
    simp only [d, (hasDerivAt_chordAngle w).deriv]
    exact chordSpeed_neg w
  obtain ⟨K, hK0, hK⟩ : ∃ K : ℝ, 0 < K ∧ |x.1| < -d * K := by
    refine ⟨(|x.1| + 1) / -d, div_pos (by positivity) (neg_pos.2 hd), ?_⟩
    rw [mul_div_cancel₀ _ (by linarith : -d ≠ 0)]
    linarith
  set A := chordAngle w + (φ - deckerPlus t - 2 * π * k) with hA
  set c := deckerPlus t - chordAngle w with hc
  have hsides : ∀ (σ : ℝ), σ = 1 ∨ σ = -1 → ∀ᶠ s in 𝓝[>] (0 : ℝ),
      0 < σ * (chordAngle (w - σ * K * s) - ((γ s).1 - c - 2 * π * k)) ∧
        (w - σ * K * s) ^ 2 + (γ s).2 * (w - σ * K * s) + (γ s).2 ^ 2 - 3 < 0 := by
    intro σ hσ
    have hu : HasDerivAt (fun s : ℝ => w - σ * K * s) (-(σ * K)) 0 :=
      (((hasDerivAt_id' (0 : ℝ)).const_mul (σ * K)).const_sub w).congr_deriv (by ring)
    have hψs : HasDerivAt (fun s => chordAngle (w - σ * K * s)) (d * -(σ * K)) 0 :=
      HasDerivAt.comp (h := fun s : ℝ => w - σ * K * s) (h₂ := chordAngle) (0 : ℝ) (by simpa using hψ) hu
    have hd1 := ((hψs.sub ((h1d.sub_const c).sub_const (2 * π * k))).const_mul σ)
    have hq := (((hu.pow 2).add (h2d.mul hu)).add (h2d.pow 2)).sub_const 3
    have hq0 : (-t / 2) ^ 2 + t * (-t / 2) + t ^ 2 - 3 = 0 := by
      rcases ht with rfl | rfl <;> norm_num
    refine ((eventually_pos_right hd1 (by simp [hγ0, c]; right; linarith) ?_).and
      (eventually_pos_right hq.neg ?_ ?_)).mono fun s hs => ⟨hs.1, by simpa using hs.2⟩
    · have := abs_lt.1 hK
      rcases hσ with rfl | rfl <;> linarith
    · simp [hγ0, w, hq0]
    · simp [hγ0, w]
      rcases ht with rfl | rfl <;> rcases hε with rfl | rfl <;> linarith
  have hcont : ContinuousAt (fun q : ℝ × ℝ => q.1 - deckerPlus q.2) (φ, t) ∧
      ContinuousAt (fun q : ℝ × ℝ => q.1 - deckerMinus q.2) (φ, t) :=
    ⟨continuous_fst.continuousAt.sub (ContinuousAt.comp (g := deckerPlus) (f := Prod.snd)
      (x := ((φ, t) : ℝ × ℝ)) (continuousAt_deckerPlus (by rcases ht with rfl | rfl <;> norm_num))
        continuous_snd.continuousAt),
    continuous_fst.continuousAt.sub (ContinuousAt.comp (g := deckerMinus) (f := Prod.snd)
      (x := ((φ, t) : ℝ × ℝ)) (continuousAt_deckerMinus (by rcases ht with rfl | rfl <;> norm_num))
        continuous_snd.continuousAt)⟩
  have hcase : c = if t < 0 then π else 0 := by
    have e : thirdLeft t = w := by
      rcases ht with rfl | rfl <;> norm_num [thirdLeft, w]
    simp only [c, deckerPlus, e]
    rcases ht with rfl | rfl <;> norm_num
  filter_upwards [hsides 1 (Or.inl rfl), hsides (-1) (Or.inr rfl), hin,
    hγt.eventually (hcont.1.eventually (Ioo_mem_nhds
      (show 2 * π * ((k : ℝ) - 1) < φ - deckerPlus t by rw [hk]; linarith [pi_pos])
      (show φ - deckerPlus t < 2 * π * ((k : ℝ) + 1) by rw [hk]; linarith [pi_pos]))),
    hγt.eventually (hcont.2.eventually (Ioo_mem_nhds
      (show 2 * π * ((k : ℝ) - 1) < φ - deckerMinus t by rw [heq, hk]; linarith [pi_pos])
      (show φ - deckerMinus t < 2 * π * ((k : ℝ) + 1) by rw [heq, hk]; linarith [pi_pos])))]
    with s ⟨hl, hlq⟩ ⟨hr, hrq⟩ ⟨hI', h1', h2', hs0, hsm, hsp⟩ hnp hnm
  obtain ⟨r1, r2⟩ := (quad_third_iff (Ioo_subset_Icc_self hI')).1 hlq
  obtain ⟨r3, r4⟩ := (quad_third_iff (Ioo_subset_Icc_self hI')).1 hrq
  have hL := strictAnti_chordAngle r1
  have hR := strictAnti_chordAngle r4
  have hp : deckerPlus (γ s).2 = chordAngle (thirdLeft (γ s).2) + c := by
    simp only [deckerPlus, hsp, hcase]
  have hm : deckerMinus (γ s).2 = chordAngle (thirdRight (γ s).2) + c := by
    simp only [deckerMinus, hsm, hcase]
  simp only [one_mul, neg_mul] at hl hr hL hR
  have hplus : (γ s).1 - deckerPlus (γ s).2 ∈
      Ioo (2 * π * ((k - 1 : ℤ) : ℝ)) (2 * π * (((k - 1 : ℤ) : ℝ) + 1)) := by
    push_cast
    exact ⟨hnp.1, by linarith⟩
  have hminus : (γ s).1 - deckerMinus (γ s).2 ∈
      Ioo (2 * π * (k : ℝ)) (2 * π * ((k : ℝ) + 1)) :=
    ⟨by linarith, hnm.2⟩
  have hp' := floor_div_eq_and_ne.2 hplus
  have hm' := floor_div_eq_and_ne.2 hminus
  refine ⟨notMem_lowerSet h1' h2' hp'.2 hm'.2, ?_⟩
  rw [colourShift, if_pos hI', hval, show turnsPlus (γ s) = k - 1 from hp'.1,
    show turnsMinus (γ s) = k from hm'.1, decide_eq_decide.2 hs0]

/-- **The colour on the negative sides.**  Along a curve that leaves a point below others to the
negative sides of all sheets above, the standard colouring is `sideShift`. -/
theorem eventually_sideShift (hε : ε = 1 ∨ ε = -1) (hb : ∃ w, IsBelow φ t w)
    (hneg : ∀ w, IsBelow φ t w → ε * crossRate φ t w x < 0) (hγ0 : γ 0 = (φ, t))
    (hγ : HasDerivAt γ x 0) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), γ s ∉ lowerSet ∧ colourShift (γ s) = sideShift ε (φ, t) := by
  obtain ⟨w, hw⟩ := hb
  have hI := (isBelow_iff.1 hw).1
  by_cases h1 : t = 1
  · subst h1; exact eventually_sideShift_one hneg ⟨w, hw⟩ hγ0 hγ
  by_cases h2 : t = -1
  · subst h2; exact eventually_sideShift_neg_one hneg ⟨w, hw⟩ hγ0 hγ
  by_cases h3 : t = 2 ∨ t = -2
  · exact eventually_sideShift_fold hε h3 hneg ⟨w, hw⟩ hγ0 hγ
  push Not at h3
  exact eventually_sideShift_regular
    ⟨lt_of_le_of_ne hI.1 (Ne.symm h3.2), lt_of_le_of_ne hI.2 h3.1⟩ h1 h2 hneg hγ0 hγ

/-- **The rule between the two sides.**  With one sheet above, the values on its two sides and
the value at the point above add up to zero. -/
theorem sideShift_add_neg (hε : ε = 1 ∨ ε = -1) {w : ℝ} (hw : IsBelow φ t w)
    (huniq : ∀ z, IsBelow φ t z → z = w) :
    sideShift ε (φ, t) + sideShift (-ε) (φ, t) + colourShift (φ, w) = 0 := by
  have hI := (isBelow_iff.1 hw).1
  by_cases hIo : t ∈ Ioo (-2 : ℝ) 2
  · have hne := deriv_trefoilX_over_ne_zero hIo hw
    have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
    have hlr := (thirdLeft_lt_thirdRight hIo).ne
    have flip : (if ε * deriv trefoilX w < 0 then (1 : ℤ) else 0) = 1 ∧
        (if -ε * deriv trefoilX w < 0 then (1 : ℤ) else 0) = 0 ∨
        (if ε * deriv trefoilX w < 0 then (1 : ℤ) else 0) = 0 ∧
        (if -ε * deriv trefoilX w < 0 then (1 : ℤ) else 0) = 1 := by
      rcases lt_or_gt_of_ne (mul_ne_zero hε0 hne) with h | h
      · exact Or.inl ⟨if_pos h, if_neg (by linarith)⟩
      · exact Or.inr ⟨if_neg (not_lt.2 h.le), if_pos (by linarith)⟩
    obtain ⟨-, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := isBelow_iff.1 hw
    · obtain ⟨h1, k, hk⟩ := exists_plus_of_isBelow hI hw hIo
      have hno : ¬ IsBelow φ t (thirdLeft t) := fun h => hlr (huniq _ h)
      have hrule := rule_plus hIo h1 hk fun h2 j e => hno (isBelow_of_minus hIo h2 e)
      have hn : turnsPlus (φ, t) = k := by
        simp only [turnsPlus, hk]
        rw [mul_div_cancel_left₀ _ (by positivity), Int.floor_intCast]
      simp only [sideShift, if_pos hIo, sideCount, hno, hw, false_and, true_and, if_false,
        sub_zero, hn]
      rcases flip with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b, sub_zero] <;> linear_combination hrule
    · obtain ⟨h1, k, hk⟩ := exists_minus_of_isBelow hI hw hIo
      have hno : ¬ IsBelow φ t (thirdRight t) := fun h => hlr (huniq _ h).symm
      have hrule := rule_minus hIo h1 hk fun h2 j e => hno (isBelow_of_plus hIo h2 e)
      have hn : turnsMinus (φ, t) = k := by
        simp only [turnsMinus, hk]
        rw [mul_div_cancel_left₀ _ (by positivity), Int.floor_intCast]
      simp only [sideShift, if_pos hIo, sideCount, hno, hw, false_and, true_and, if_false,
        sub_zero, hn]
      rcases flip with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b, sub_zero] <;> linear_combination hrule
  · have ht : t = 2 ∨ t = -2 := by
      rcases eq_or_lt_of_le hI.2 with e | e
      · exact Or.inl e
      · rcases eq_or_lt_of_le hI.1 with e' | e'
        · exact Or.inr e'.symm
        · exact absurd ⟨e', e⟩ hIo
    obtain ⟨rfl, -, -, -, k, hk, heq⟩ := fold_data ht hw
    have hex : ∃ z, IsBelow φ t z := ⟨_, hw⟩
    simp only [sideShift, if_neg hIo, hex, true_and, turnsPlus, turnsMinus, heq, hk]
    rw [mul_div_cancel_left₀ _ (by positivity : (2 : ℝ) * π ≠ 0), Int.floor_intCast]
    rcases ht with rfl | rfl
    · have eL : thirdLeft (-1) = -1 :=
        (thirdLeft_eq (a := -1) (b := -1) (c := 2) (by norm_num) (by norm_num) (by norm_num)).1
      have d2 : deckerPlus 2 = chordAngle (-1) := by
        norm_num [deckerPlus, thirdLeft]
      have hn : turnsPlus (φ, -(2 : ℝ) / 2) = k - 1 := by
        simp only [turnsPlus]
        rw [show -(2 : ℝ) / 2 = -1 by norm_num, deckerPlus, eL, if_pos (by norm_num),
          Int.floor_eq_iff, le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
        push_cast
        constructor <;> linarith [pi_pos]
      have hκ : colourShift (φ, -(2 : ℝ) / 2) = if Even (k - 1) then 1 else -1 := by
        rw [colourShift, if_pos (by norm_num), decide_eq_true (by norm_num), shiftOfTurns_of_sub _
          (turns_sub φ _ (k := 1) (show -(2 : ℝ) / 2 = -1 by norm_num ▸
            decker_gap_near_neg_one.self_of_nhds)), hn]
        rfl
      rw [hκ, decide_eq_false (show ¬(2 : ℝ) < 0 by norm_num),
        shiftOfTurns_of_sub (n := k - 1) (m := k) false (by omega)]
      rcases Int.even_or_odd k with hk' | hk'
      · rcases hε with rfl | rfl <;> norm_num [hk', Int.not_odd_iff_even.2 hk']
      · rcases hε with rfl | rfl <;> norm_num [hk', Int.not_even_iff_odd.2 hk']
    · have eR : thirdRight 1 = 1 :=
        (thirdLeft_eq (a := 1) (b := -2) (c := 1) (by norm_num) (by norm_num) (by norm_num)).2
      have d2 : deckerPlus (-2) = chordAngle 1 + π := by
        norm_num [deckerPlus, thirdLeft]
      have hm : turnsMinus (φ, -(-2 : ℝ) / 2) = k := by
        simp only [turnsMinus]
        rw [show -(-2 : ℝ) / 2 = 1 by norm_num, deckerMinus, eR, if_neg (by norm_num),
          Int.floor_eq_iff, le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
        constructor <;> linarith [pi_pos]
      have hκ : colourShift (φ, -(-2 : ℝ) / 2) = if Even k then 1 else -1 := by
        rw [colourShift, if_pos (by norm_num), decide_eq_false (by norm_num), shiftOfTurns_of_sub _
          (turns_sub φ _ (k := 1) (show -(-2 : ℝ) / 2 = 1 by norm_num ▸
            decker_gap_near_one.self_of_nhds)), hm]
        rfl
      rw [hκ, decide_eq_true (show (-2 : ℝ) < 0 by norm_num),
        shiftOfTurns_of_sub (n := k - 1) (m := k) true (by omega)]
      rcases Int.even_or_odd k with hk' | hk'
      · rcases hε with rfl | rfl <;> norm_num [hk', Int.not_odd_iff_even.2 hk']
      · rcases hε with rfl | rfl <;> norm_num [hk', Int.not_even_iff_odd.2 hk']

/-- **Negative directions exist** at every point below others. -/
theorem exists_negative_direction (hε : ε = 1 ∨ ε = -1) (hb : ∃ w, IsBelow φ t w) :
    ∃ x : ℝ × ℝ, ∀ w, IsBelow φ t w → ε * crossRate φ t w x < 0 := by
  obtain ⟨w, hw⟩ := hb
  have hne : ∀ {z}, IsBelow φ t z → turnedZ φ t - turnedZ φ z < 0 := fun h => sub_neg.2 h.2.2
  by_cases huniq : ∀ z, IsBelow φ t z → z = w
  · by_cases hX : deriv trefoilX w = 0
    · have ht : t = 2 ∨ t = -2 := by
        by_contra h
        push Not at h
        have hI := (isBelow_iff.1 hw).1
        exact deriv_trefoilX_over_ne_zero
          ⟨lt_of_le_of_ne hI.1 (Ne.symm h.2), lt_of_le_of_ne hI.2 h.1⟩ hw hX
      obtain ⟨-, hXt, -, hH, -⟩ := fold_data ht hw
      refine ⟨(0, -ε), fun z hz => ?_⟩
      obtain rfl := huniq z hz
      simp only [crossRate, hX, hXt, zero_mul, zero_add, zero_sub]
      rcases hε with rfl | rfl <;> linarith
    · refine ⟨(ε * deriv trefoilX w, 0), fun z hz => ?_⟩
      obtain rfl := huniq z hz
      simp only [crossRate, zero_mul, add_zero]
      have h1 : 0 < ε ^ 2 * deriv trefoilX z ^ 2 :=
        mul_pos (by rcases hε with rfl | rfl <;> norm_num) (by positivity)
      nlinarith [mul_neg_of_pos_of_neg h1 (hne hz)]
  · push Not at huniq
    obtain ⟨z, hz, hzw⟩ := huniq
    have htw : t ≠ w := fun e => lt_irrefl _ (e ▸ hw.2.2)
    have htz : t ≠ z := fun e => lt_irrefl _ (e ▸ hz.2.2)
    set a₁ := deriv trefoilX w * (turnedZ φ t - turnedZ φ w)
    set a₂ := deriv trefoilX z * (turnedZ φ t - turnedZ φ z)
    set b₁ := deriv trefoilX w * turnedSlope φ t - deriv trefoilX t * turnedSlope φ w
    set b₂ := deriv trefoilX z * turnedSlope φ t - deriv trefoilX t * turnedSlope φ z
    have hD : a₁ * b₂ - a₂ * b₁ ≠ 0 := by
      have hinj : Function.Injective ![t, w, z] := fun i j e => by
        fin_cases i <;> fin_cases j <;> simp at e <;>
          first
            | rfl
            | exact absurd e htw
            | exact absurd e.symm htw
            | exact absurd e htz
            | exact absurd e.symm htz
            | exact absurd e hzw
            | exact absurd e.symm hzw
      have := IsModel.det_ne_zero (φ := φ) hinj
        (fun i => by fin_cases i; exacts [rfl, hw.1.symm, hz.1.symm])
        (fun i => by fin_cases i; exacts [rfl, hw.2.1.symm, hz.2.1.symm])
      intro h
      refine this ?_
      simp [Matrix.det_fin_three]
      linear_combination h
    have hall : ∀ v, IsBelow φ t v → v = w ∨ v = z := fun v hv => by
      by_contra h
      push Not at h
      have e1 := (triple_condition (φ := φ) htw htz (Ne.symm hzw) hw.1 hz.1 hw.2.1 hz.2.1).2.2.2.1
      have htv : t ≠ v := fun e => lt_irrefl _ (e ▸ hv.2.2)
      have e2 := (triple_condition (φ := φ) htw htv (Ne.symm h.1) hw.1 hv.1 hw.2.1 hv.2.1).2.2.2.1
      exact h.2 (by linarith)
    refine ⟨((-ε) * (b₂ - b₁) / (a₁ * b₂ - a₂ * b₁), (-ε) * (a₁ - a₂) / (a₁ * b₂ - a₂ * b₁)),
      fun v hv => ?_⟩
    have hεε : ε * -ε = -1 := by rcases hε with rfl | rfl <;> norm_num
    rcases hall v hv with rfl | rfl
    · have hc : crossRate φ t v ((-ε) * (b₂ - b₁) / (a₁ * b₂ - a₂ * b₁),
          (-ε) * (a₁ - a₂) / (a₁ * b₂ - a₂ * b₁)) =
            -ε * ((a₁ * (b₂ - b₁) + b₁ * (a₁ - a₂)) / (a₁ * b₂ - a₂ * b₁)) := by
        simp only [crossRate, a₁, a₂, b₁, b₂]
        ring
      rw [hc, show a₁ * (b₂ - b₁) + b₁ * (a₁ - a₂) = a₁ * b₂ - a₂ * b₁ by ring, div_self hD,
        mul_one, hεε]
      norm_num
    · have hc : crossRate φ t v ((-ε) * (b₂ - b₁) / (a₁ * b₂ - a₂ * b₁),
          (-ε) * (a₁ - a₂) / (a₁ * b₂ - a₂ * b₁)) =
            -ε * ((a₂ * (b₂ - b₁) + b₂ * (a₁ - a₂)) / (a₁ * b₂ - a₂ * b₁)) := by
        simp only [crossRate, a₁, a₂, b₁, b₂]
        ring
      rw [hc, show a₂ * (b₂ - b₁) + b₂ * (a₁ - a₂) = a₁ * b₂ - a₂ * b₁ by ring, div_self hD,
        mul_one, hεε]
      norm_num

end SurfaceKnot.TwistSpun
