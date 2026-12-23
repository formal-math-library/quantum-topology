import Canon.Models.TrianglePair.Pair


namespace TrianglePair

open Set Real Khovanov

noncomputable def topDelta : ℝ := arccos (49 / 50) / (2 * π)

lemma topSq_eq (t : ℝ) : topSq t = 50 - 50 * sin (2 * π * t) := by
  unfold topSq flipFun
  simp only [flipC]
  linear_combination 25 * sin_sq_add_cos_sq (2 * π * t)

lemma cos_window_iff {φ κ t : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (ht : |t - φ / (2 * π)| ≤ 1 / 2) :
    (κ ≤ cos (2 * π * t - φ) ↔ |t - φ / (2 * π)| ≤ arccos κ / (2 * π)) ∧
      (cos (2 * π * t - φ) = κ ↔ |t - φ / (2 * π)| = arccos κ / (2 * π)) := by
  have hpi : 0 < 2 * π := by positivity
  have hsc : cos (2 * π * t - φ) = cos (2 * π * |t - φ / (2 * π)|) := by
    rw [← cos_abs (2 * π * t - φ), show 2 * π * t - φ = 2 * π * (t - φ / (2 * π)) by
      field_simp, abs_mul, abs_of_pos hpi]
  have e : 2 * π * (arccos κ / (2 * π)) = arccos κ := by field_simp
  have hb : cos (2 * π * (arccos κ / (2 * π))) = κ := by
    rw [e, cos_arccos (by linarith) hκ1.le]
  have hb0 : 0 ≤ 2 * π * (arccos κ / (2 * π)) := by rw [e]; exact arccos_nonneg _
  have hb1 : 2 * π * (arccos κ / (2 * π)) ≤ π := by rw [e]; exact arccos_le_pi _
  have h0 : 0 ≤ 2 * π * |t - φ / (2 * π)| := by positivity
  have h1 : 2 * π * |t - φ / (2 * π)| ≤ π := by nlinarith [pi_pos]
  set α := arccos κ / (2 * π) with hα
  set u := |t - φ / (2 * π)| with hu
  rw [hsc, ← hb]
  constructor
  · constructor
    · intro h
      by_contra hlt
      exact absurd h (not_le.2 (cos_lt_cos_of_nonneg_of_le_pi hb0 h1
        (mul_lt_mul_of_pos_left (not_le.1 hlt) hpi)))
    · intro h
      exact cos_le_cos_of_nonneg_of_le_pi h0 hb1 (mul_le_mul_of_nonneg_left h hpi.le)
  · constructor
    · intro h
      have := strictAntiOn_cos.injOn ⟨h0, h1⟩ ⟨hb0, hb1⟩ h
      exact mul_left_cancel₀ hpi.ne' this
    · intro h; rw [h]

theorem flipBase_isArcIn_of (k : Fin 3) {φ κ B : ℝ} (hB : 0 < B) (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hsq : ∀ t, (flipFun k t).1.1 ^ 2 + (flipFun k t).1.2 ^ 2 =
      1 + B * (κ - cos (2 * π * t - φ))) :
    flipBase.IsArcIn flipDisc k (φ / (2 * π) - arccos κ / (2 * π))
      (φ / (2 * π) + arccos κ / (2 * π)) := by
  have h0 : 0 < arccos κ / (2 * π) := div_pos (arccos_pos.2 hκ1) (by positivity)
  have h4 : arccos κ / (2 * π) < 1 / 4 := by
    have h := arccos_lt_pi_div_two.2 hκ0
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hrim : ∀ t, |t - φ / (2 * π)| = arccos κ / (2 * π) →
      (flipFun k t).1 ∈ frontier flipDisc := fun t ht => by
    have hs := (cos_window_iff (φ := φ) (t := t) hκ0 hκ1 (by linarith)).2.2 ht
    rw [mem_frontier_flipDisc, hsq, hs]
    ring
  refine ⟨?_, ?_, hrim _ ?_, hrim _ ?_, fun t ht => ?_, fun s hs t ht h => ?_⟩
  · linarith
  · linarith
  · rw [show φ / (2 * π) - arccos κ / (2 * π) - φ / (2 * π) = -(arccos κ / (2 * π)) by ring,
      abs_neg, abs_of_pos h0]
  · rw [show φ / (2 * π) + arccos κ / (2 * π) - φ / (2 * π) = arccos κ / (2 * π) by ring,
      abs_of_pos h0]
  · have hlt : |t - φ / (2 * π)| < arccos κ / (2 * π) :=
      abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hc := cos_window_iff (φ := φ) (t := t) hκ0 hκ1 (by linarith)
    have hle := hc.1.2 hlt.le
    have hne : cos (2 * π * t - φ) ≠ κ := fun e => hlt.ne (hc.2.1 e)
    have hgt : κ < cos (2 * π * t - φ) := lt_of_le_of_ne hle (Ne.symm hne)
    show (flipFun k t).1 ∈ interior flipDisc
    rw [mem_interior_flipDisc, hsq]
    nlinarith
  · have e : flipBase.toFun k s = flipBase.toFun k t := Prod.ext h rfl
    obtain ⟨-, n, hn⟩ := flipBase.eq k k s t e
    have h1 : (-1 : ℝ) < n := by linarith [hs.2, ht.1]
    have h2 : (n : ℝ) < 1 := by linarith [hs.1, ht.2]
    have : n = 0 := by
      have h1' : (-1 : ℤ) < n := by exact_mod_cast h1
      have h2' : n < (1 : ℤ) := by exact_mod_cast h2
      omega
    rw [hn, this, Int.cast_zero, add_zero]

noncomputable def flipPhi0 : ℝ := arccos (43 / √2018)

lemma flipSq_zero (t : ℝ) : (flipFun 0 t).1.1 ^ 2 + (flipFun 0 t).1.2 ^ 2 =
    1 + √2018 * (2209 / (50 * √2018) - cos (2 * π * t - flipPhi0)) := by
  have hr : √2018 ^ 2 = 2018 := sq_sqrt (by norm_num)
  have hr0 : 0 < √2018 := sqrt_pos.2 (by norm_num)
  have hc : cos flipPhi0 = 43 / √2018 := by
    rw [flipPhi0, cos_arccos]
    · rw [le_div_iff₀ hr0]; nlinarith
    · rw [div_le_one hr0]; nlinarith
  have hs : sin flipPhi0 = 13 / √2018 := by
    rw [flipPhi0, sin_arccos, show (1 : ℝ) - (43 / √2018) ^ 2 = (13 / √2018) ^ 2 by
      field_simp; linarith, sqrt_sq (by positivity)]
  have e : √2018 * (2209 / (50 * √2018) - (cos (2 * π * t) * (43 / √2018) +
      sin (2 * π * t) * (13 / √2018))) =
      2209 / 50 - 43 * cos (2 * π * t) - 13 * sin (2 * π * t) := by
    field_simp
    ring
  rw [cos_sub, hc, hs, e]
  simp only [flipFun, flipC]
  linear_combination 25 * sin_sq_add_cos_sq (2 * π * t)

noncomputable def flipPhi1 : ℝ := arccos ((-53) / √2978)

lemma flipSq_one (t : ℝ) : (flipFun 1 t).1.1 ^ 2 + (flipFun 1 t).1.2 ^ 2 =
    1 + √2978 * (2689 / (50 * √2978) - cos (2 * π * t - flipPhi1)) := by
  have hr : √2978 ^ 2 = 2978 := sq_sqrt (by norm_num)
  have hr0 : 0 < √2978 := sqrt_pos.2 (by norm_num)
  have hc : cos flipPhi1 = (-53) / √2978 := by
    rw [flipPhi1, cos_arccos]
    · rw [le_div_iff₀ hr0]; nlinarith
    · rw [div_le_one hr0]; nlinarith
  have hs : sin flipPhi1 = 13 / √2978 := by
    rw [flipPhi1, sin_arccos, show (1 : ℝ) - ((-53) / √2978) ^ 2 = (13 / √2978) ^ 2 by
      field_simp; linarith, sqrt_sq (by positivity)]
  have e : √2978 * (2689 / (50 * √2978) - (cos (2 * π * t) * ((-53) / √2978) +
      sin (2 * π * t) * (13 / √2978))) =
      2689 / 50 - (-53) * cos (2 * π * t) - 13 * sin (2 * π * t) := by
    field_simp
    ring
  rw [cos_sub, hc, hs, e]
  simp only [flipFun, flipC]
  linear_combination 25 * sin_sq_add_cos_sq (2 * π * t)

noncomputable def flipPhi : Fin 3 → ℝ
  | 0 => flipPhi0
  | 1 => flipPhi1
  | 2 => π / 2

noncomputable def flipKappa : Fin 3 → ℝ
  | 0 => 2209 / (50 * √2018)
  | 1 => 2689 / (50 * √2978)
  | 2 => 49 / 50

noncomputable def flipScale : Fin 3 → ℝ
  | 0 => √2018
  | 1 => √2978
  | 2 => 50

lemma flipSq : ∀ (k : Fin 3) (t : ℝ), (flipFun k t).1.1 ^ 2 + (flipFun k t).1.2 ^ 2 =
    1 + flipScale k * (flipKappa k - cos (2 * π * t - flipPhi k))
  | 0, t => flipSq_zero t
  | 1, t => flipSq_one t
  | 2, t => by
    have h := topSq_eq t
    unfold topSq at h
    rw [h, flipScale, flipKappa, flipPhi, cos_sub_pi_div_two]
    ring

lemma flip_consts : ∀ k : Fin 3, 0 < flipScale k ∧ 0 < flipKappa k ∧ flipKappa k < 1
  | 0 => by
    have hr : √2018 ^ 2 = 2018 := sq_sqrt (by norm_num)
    have hr0 : 0 < √2018 := sqrt_pos.2 (by norm_num)
    refine ⟨hr0, by rw [flipKappa]; positivity, ?_⟩
    rw [flipKappa, div_lt_one (by positivity)]
    nlinarith
  | 1 => by
    have hr : √2978 ^ 2 = 2978 := sq_sqrt (by norm_num)
    have hr0 : 0 < √2978 := sqrt_pos.2 (by norm_num)
    refine ⟨hr0, by rw [flipKappa]; positivity, ?_⟩
    rw [flipKappa, div_lt_one (by positivity)]
    nlinarith
  | 2 => by refine ⟨?_, ?_, ?_⟩ <;> norm_num [flipScale, flipKappa]

noncomputable def flipW (k : Fin 3) : ℝ := arccos (flipKappa k) / (2 * π)

noncomputable def flipA (k : Fin 3) : ℝ := flipPhi k / (2 * π) - flipW k

noncomputable def flipB (k : Fin 3) : ℝ := flipPhi k / (2 * π) + flipW k

lemma flipW_bounds (k : Fin 3) : 0 < flipW k ∧ flipW k < 1 / 4 := by
  obtain ⟨-, h0, h1⟩ := flip_consts k
  refine ⟨div_pos (arccos_pos.2 h1) (by positivity), ?_⟩
  have h := arccos_lt_pi_div_two.2 h0
  rw [flipW, div_lt_iff₀ (by positivity)]
  linarith

theorem flipBase_isArcIn' (k : Fin 3) : flipBase.IsArcIn flipDisc k (flipA k) (flipB k) :=
  flipBase_isArcIn_of k (flip_consts k).1 (flip_consts k).2.1 (flip_consts k).2.2 (flipSq k)

theorem flipMoved_isArcIn' (k : Fin 3) : flipMoved.IsArcIn flipDisc k (flipA k) (flipB k) :=
  isArcIn_of_twist flipBase_isLevel (fun _ => rfl) (flipBase_isArcIn' k)

lemma flipFun_reduce (k : Fin 3) (t : ℝ) :
    ∃ t', |t' - flipPhi k / (2 * π)| ≤ 1 / 2 ∧ flipFun k t' = flipFun k t := by
  refine ⟨t - round (t - flipPhi k / (2 * π)), ?_, ?_⟩
  · rw [show t - round (t - flipPhi k / (2 * π)) - flipPhi k / (2 * π) =
      (t - flipPhi k / (2 * π)) - round (t - flipPhi k / (2 * π)) by ring]
    exact abs_sub_round _
  · have := toFun_add_int flipBase k (-round (t - flipPhi k / (2 * π))) t
    rw [Int.cast_neg, ← sub_eq_add_neg] at this
    exact this

lemma mem_flipDisc_iff_window (k : Fin 3) {t : ℝ} (ht : |t - flipPhi k / (2 * π)| ≤ 1 / 2) :
    (flipFun k t).1 ∈ flipDisc ↔ t ∈ Icc (flipA k) (flipB k) := by
  obtain ⟨hB, h0, h1⟩ := flip_consts k
  have hc := (cos_window_iff (φ := flipPhi k) h0 h1 ht).1
  have e : (flipFun k t).1 ∈ flipDisc ↔ flipKappa k ≤ cos (2 * π * t - flipPhi k) := by
    show (flipFun k t).1.1 ^ 2 + (flipFun k t).1.2 ^ 2 ≤ 1 ↔ _
    rw [flipSq]
    constructor <;> intro h <;> nlinarith
  rw [e, hc, abs_le, mem_Icc, flipA, flipB, flipW]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma eq_end_of_frontier (k : Fin 3) {t : ℝ} (ht : |t - flipPhi k / (2 * π)| ≤ 1 / 2)
    (hf : (flipFun k t).1 ∈ frontier flipDisc) : t = flipA k ∨ t = flipB k := by
  obtain ⟨hB, h0, h1⟩ := flip_consts k
  rw [mem_frontier_flipDisc, flipSq] at hf
  have hc : cos (2 * π * t - flipPhi k) = flipKappa k := by
    have : flipScale k * (flipKappa k - cos (2 * π * t - flipPhi k)) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hB.ne'
    · linarith
  have ha := (cos_window_iff (φ := flipPhi k) h0 h1 ht).2.1 hc
  rcases (abs_eq (flipW_bounds k).1.le).1 ha with h | h
  · right; rw [flipB]; linarith
  · left; rw [flipA]; linarith

lemma window_mem (k : Fin 3) {t : ℝ} (ht : t ∈ Icc (flipA k) (flipB k)) :
    (flipFun k t).1 ∈ flipDisc := by
  have hw := flipW_bounds k
  refine (mem_flipDisc_iff_window k ?_).2 ht
  rw [flipA, flipB] at ht
  exact abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩

def flipArc (k : Fin 3) : Set (ℝ × ℝ) := (fun t => (flipFun k t).1) '' Icc (flipA k) (flipB k)

def movedArc (k : Fin 3) : Set (ℝ × ℝ) := (fun t => (movedFun k t).1) '' Icc (flipA k) (flipB k)

lemma range_inter_flipDisc (k : Fin 3) :
    (range fun t => (flipFun k t).1) ∩ flipDisc = flipArc k := by
  ext x
  constructor
  · rintro ⟨⟨t, rfl⟩, hx⟩
    obtain ⟨t', ht', e⟩ := flipFun_reduce k t
    refine ⟨t', (mem_flipDisc_iff_window k ht').1 (by rw [e]; exact hx), ?_⟩
    show (flipFun k t').1 = (flipFun k t).1
    rw [e]
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨t, rfl⟩, window_mem k ht⟩

lemma range_moved_inter_flipDisc (k : Fin 3) :
    (range fun t => (movedFun k t).1) ∩ flipDisc = movedArc k := by
  ext x
  constructor
  · rintro ⟨⟨t, rfl⟩, hx⟩
    have hx' : (flipFun k t).1 ∈ flipDisc := (twist_mem_flipDisc_iff turnAngle _).1 hx
    obtain ⟨t', ht', e⟩ := flipFun_reduce k t
    refine ⟨t', (mem_flipDisc_iff_window k ht').1 (by rw [e]; exact hx'), ?_⟩
    show (twist turnAngle (flipFun k t')).1 = (twist turnAngle (flipFun k t)).1
    rw [e]
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨t, rfl⟩, (twist_mem_flipDisc_iff turnAngle _).2 (window_mem k ht)⟩

theorem flipBase_image_inter : flipBase.image ∩ flipDisc = ⋃ k, flipArc k := by
  simp only [PlaneDiagram.image, iUnion_inter]
  exact iUnion_congr fun k => range_inter_flipDisc k

theorem flipMoved_image_inter : flipMoved.image ∩ flipDisc = ⋃ k, movedArc k := by
  simp only [PlaneDiagram.image, iUnion_inter]
  exact iUnion_congr fun k => range_moved_inter_flipDisc k

lemma mem_flipDisc_of_lt {p : ℝ × ℝ} (h : p.1 ^ 2 + p.2 ^ 2 < 49 / 100) : p ∈ flipDisc := by
  show p.1 ^ 2 + p.2 ^ 2 ≤ 1
  linarith

lemma exists_flipFun_of_onCirc {k : Fin 3} {x : ℝ × ℝ} (hx : OnCirc (flipC k) x) :
    ∃ t, (flipFun k t).1 = x := by
  set X := (x.1 - (flipC k).1) / 5
  set Y := (x.2 - (flipC k).2) / 5
  have hXY : X ^ 2 + Y ^ 2 = 1 := by
    unfold OnCirc at hx
    simp only [X, Y]
    linear_combination hx / 25
  set z : ℂ := ⟨X, Y⟩
  have hz : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk, ← pow_two, ← pow_two, hXY, sqrt_one]
  have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; exact zero_ne_one hz
  refine ⟨Complex.arg z / (2 * π), ?_⟩
  have e : 2 * π * (Complex.arg z / (2 * π)) = Complex.arg z := by field_simp
  have hc : cos (Complex.arg z) = X := by rw [Complex.cos_arg hz0, hz, div_one]
  have hs : sin (Complex.arg z) = Y := by rw [Complex.sin_arg, hz, div_one]
  simp only [flipFun, e, hc, hs, X, Y]
  ext <;> ring

noncomputable def flipMeet : Fin 3 → Fin 3 → ℝ × ℝ
  | 0, 1 | 1, 0 => (1 / 2, 1 / 10)
  | 0, 2 | 2, 0 => meet02
  | 1, 2 | 2, 1 => meet12
  | _, _ => 0

lemma eq_flipMeet : ∀ {k l : Fin 3}, k ≠ l → ∀ {x : ℝ × ℝ}, OnCirc (flipC k) x →
    OnCirc (flipC l) x → x ∈ flipDisc → x = flipMeet k l
  | 0, 0, h, _, _, _, _ | 1, 1, h, _, _, _, _ | 2, 2, h, _, _, _, _ => absurd rfl h
  | 0, 1, _, _, hk, hl, hx => eq_meet01 hk hl hx
  | 1, 0, _, _, hk, hl, hx => eq_meet01 hl hk hx
  | 0, 2, _, _, hk, hl, hx => eq_of_meet02 hk hl meet02_spec.1 meet02_spec.2.1 hx
      (mem_flipDisc_of_lt meets_sq_lt.1)
  | 2, 0, _, _, hk, hl, hx => eq_of_meet02 hl hk meet02_spec.1 meet02_spec.2.1 hx
      (mem_flipDisc_of_lt meets_sq_lt.1)
  | 1, 2, _, _, hk, hl, hx => eq_of_meet12 hk hl meet12_spec.1 meet12_spec.2.1 hx
      (mem_flipDisc_of_lt meets_sq_lt.2.1)
  | 2, 1, _, _, hk, hl, hx => eq_of_meet12 hl hk meet12_spec.1 meet12_spec.2.1 hx
      (mem_flipDisc_of_lt meets_sq_lt.2.1)

lemma flipMeet_spec : ∀ {k l : Fin 3}, k ≠ l → OnCirc (flipC k) (flipMeet k l) ∧
    OnCirc (flipC l) (flipMeet k l) ∧ (flipMeet k l).1 ^ 2 + (flipMeet k l).2 ^ 2 < 49 / 100
  | 0, 0, h | 1, 1, h | 2, 2, h => absurd rfl h
  | 0, 1, _ | 1, 0, _ => by refine ⟨?_, ?_, ?_⟩ <;> norm_num [OnCirc, flipC, flipMeet]
  | 0, 2, _ => ⟨meet02_spec.1, meet02_spec.2.1, meets_sq_lt.1⟩
  | 2, 0, _ => ⟨meet02_spec.2.1, meet02_spec.1, meets_sq_lt.1⟩
  | 1, 2, _ => ⟨meet12_spec.1, meet12_spec.2.1, meets_sq_lt.2.1⟩
  | 2, 1, _ => ⟨meet12_spec.2.1, meet12_spec.1, meets_sq_lt.2.1⟩

lemma flipMeet_mem_three : ∀ {k l : Fin 3}, k ≠ l →
    flipMeet k l ∈ ({flipMeet 0 1, flipMeet 0 2, flipMeet 1 2} : Set (ℝ × ℝ))
  | 0, 0, h | 1, 1, h | 2, 2, h => absurd rfl h
  | 0, 1, _ | 1, 0, _ => Or.inl rfl
  | 0, 2, _ | 2, 0, _ => Or.inr (Or.inl rfl)
  | 1, 2, _ | 2, 1, _ => Or.inr (Or.inr rfl)

lemma flipFun_ne_of_ne {k l : Fin 3} (hkl : k ≠ l) (s t : ℝ) : flipFun k s ≠ flipFun l t := by
  intro h
  have := congrArg Prod.snd h
  simp only [flipFun, Nat.cast_inj] at this
  exact hkl (Fin.ext this)

theorem flipBase_crossings_inter : flipBase.crossings ∩ flipDisc =
    {flipMeet 0 1, flipMeet 0 2, flipMeet 1 2} := by
  ext x
  constructor
  · rintro ⟨⟨i, j, s, t, hs, ht, hne⟩, hK⟩
    have hij := flipFun_ne (hs.trans ht.symm) hne
    have hi := onCirc_flipFun i s
    have hj := onCirc_flipFun j t
    change (flipFun i s).1 = x at hs
    change (flipFun j t).1 = x at ht
    rw [hs] at hi
    rw [ht] at hj
    rw [eq_flipMeet hij hi hj hK]
    exact flipMeet_mem_three hij
  · intro hx
    have key : ∀ k l : Fin 3, k ≠ l → flipMeet k l ∈ flipBase.crossings ∩ flipDisc := by
      intro k l hkl
      obtain ⟨hk, hl, hK⟩ := flipMeet_spec hkl
      obtain ⟨s, hs⟩ := exists_flipFun_of_onCirc hk
      obtain ⟨t, ht⟩ := exists_flipFun_of_onCirc hl
      exact ⟨⟨k, l, s, t, hs, ht, flipFun_ne_of_ne hkl s t⟩, mem_flipDisc_of_lt hK⟩
    rcases hx with rfl | rfl | rfl
    · exact key 0 1 (by decide)
    · exact key 0 2 (by decide)
    · exact key 1 2 (by decide)

noncomputable def movedMeet : Fin 3 → Fin 3 → ℝ × ℝ
  | 0, 1 | 1, 0 => (1 / 2, 1 / 10)
  | 0, 2 | 2, 0 => turn02
  | 1, 2 | 2, 1 => turn12
  | _, _ => 0

lemma exists_moved_low {k : Fin 3} (hk : k ≠ 2) {x : ℝ × ℝ} (hx : OnCirc (flipC k) x) :
    ∃ s, (movedFun k s).1 = x := by
  obtain ⟨s, hs⟩ := exists_flipFun_of_onCirc hx
  exact ⟨s, by rw [movedFun_of_ne hk, hs]⟩

lemma exists_moved_two {p : ℝ × ℝ} (hp : OnCirc (7 / 5, -24 / 5) p)
    (hp' : p.1 ^ 2 + p.2 ^ 2 < 49 / 100) : ∃ t, (movedFun 2 t).1 = p := by
  obtain ⟨t, ht⟩ := exists_flipFun_of_onCirc (k := 2) (onCirc_unturn hp)
  have hq : topSq t < 49 / 100 := by rw [topSq, ht, unturn_sq]; exact hp'
  refine ⟨t, ?_⟩
  rw [movedFun_two, radialCut_of_le_one hq.le, mul_one, ht, rot2_unturn]

lemma movedMeet_spec : ∀ {k l : Fin 3}, k ≠ l → (∃ s, (movedFun k s).1 = movedMeet k l) ∧
    (movedMeet k l).1 ^ 2 + (movedMeet k l).2 ^ 2 < 49 / 100
  | 0, 0, h | 1, 1, h | 2, 2, h => absurd rfl h
  | 0, 1, _ => ⟨exists_moved_low (k := 0) (by decide) (by norm_num [OnCirc, flipC, movedMeet]),
      by norm_num [movedMeet]⟩
  | 1, 0, _ => ⟨exists_moved_low (k := 1) (by decide) (by norm_num [OnCirc, flipC, movedMeet]),
      by norm_num [movedMeet]⟩
  | 0, 2, _ => ⟨exists_moved_low (k := 0) (by decide) turn02_spec.1, meets_sq_lt.2.2.1⟩
  | 1, 2, _ => ⟨exists_moved_low (k := 1) (by decide) turn12_spec.1, meets_sq_lt.2.2.2⟩
  | 2, 0, _ => ⟨exists_moved_two turn02_spec.2.1 meets_sq_lt.2.2.1, meets_sq_lt.2.2.1⟩
  | 2, 1, _ => ⟨exists_moved_two turn12_spec.2.1 meets_sq_lt.2.2.2, meets_sq_lt.2.2.2⟩

lemma movedMeet_comm (k l : Fin 3) : movedMeet k l = movedMeet l k := by
  fin_cases k <;> fin_cases l <;> rfl

lemma moved_two_meet {i : Fin 3} (hi : i ≠ 2) {t : ℝ} {x : ℝ × ℝ} (h2 : (movedFun 2 t).1 = x)
    (hx : OnCirc (flipC i) x) (hK : x ∈ flipDisc) : x = movedMeet i 2 := by
  subst h2
  rcases moved_two_cases hi t hx with ⟨hf, e⟩ | ⟨-, e⟩
  · exfalso
    rw [e] at hx hK
    have h := eq_flipMeet hi hx (onCirc_flipFun 2 t) hK
    have hs := (flipMeet_spec hi).2.2
    rw [← h] at hs
    unfold topSq at hf
    linarith
  · rw [e] at hx hK ⊢
    have hE := onCirc_rot_turn (onCirc_top t)
    fin_cases i
    · exact eq_of_turn02 hx hE turn02_spec.1 turn02_spec.2.1 hK
        (mem_flipDisc_of_lt meets_sq_lt.2.2.1)
    · exact eq_of_turn12 hx hE turn12_spec.1 turn12_spec.2.1 hK
        (mem_flipDisc_of_lt meets_sq_lt.2.2.2)
    · exact absurd rfl hi

lemma movedMeet_eq_flipMeet : ∀ {k l : Fin 3}, k ≠ l → k ≠ 2 → l ≠ 2 →
    movedMeet k l = flipMeet k l
  | 0, 1, _, _, _ | 1, 0, _, _, _ => rfl
  | 0, 0, h, _, _ | 1, 1, h, _, _ => absurd rfl h
  | 2, 2, h, _, _ => absurd rfl h
  | 0, 2, _, _, h | 1, 2, _, _, h => absurd rfl h
  | 2, 0, _, h, _ | 2, 1, _, h, _ => absurd rfl h

lemma eq_movedMeet {k l : Fin 3} (hkl : k ≠ l) {s t : ℝ} {x : ℝ × ℝ}
    (hs : (movedFun k s).1 = x) (ht : (movedFun l t).1 = x) (hK : x ∈ flipDisc) :
    x = movedMeet k l := by
  by_cases hk : k = 2
  · subst hk
    have hl : l ≠ 2 := Ne.symm hkl
    have hx := moved_on hl t
    rw [ht] at hx
    rw [movedMeet_comm]
    exact moved_two_meet hl hs hx hK
  by_cases hl : l = 2
  · subst hl
    have hx := moved_on hk s
    rw [hs] at hx
    exact moved_two_meet hk ht hx hK
  have hx := moved_on hk s
  have hy := moved_on hl t
  rw [hs] at hx
  rw [ht] at hy
  rw [movedMeet_eq_flipMeet hkl hk hl]
  exact eq_flipMeet hkl hx hy hK

lemma movedFun_ne_of_ne {k l : Fin 3} (hkl : k ≠ l) (s t : ℝ) : movedFun k s ≠ movedFun l t := by
  intro h
  have := congrArg Prod.snd h
  simp only [movedFun, twist_snd, flipFun, Nat.cast_inj] at this
  exact hkl (Fin.ext this)

lemma movedMeet_mem_three : ∀ {k l : Fin 3}, k ≠ l →
    movedMeet k l ∈ ({movedMeet 0 1, movedMeet 0 2, movedMeet 1 2} : Set (ℝ × ℝ))
  | 0, 0, h | 1, 1, h | 2, 2, h => absurd rfl h
  | 0, 1, _ | 1, 0, _ => Or.inl rfl
  | 0, 2, _ | 2, 0, _ => Or.inr (Or.inl rfl)
  | 1, 2, _ | 2, 1, _ => Or.inr (Or.inr rfl)

theorem flipMoved_crossings_inter : flipMoved.crossings ∩ flipDisc =
    {movedMeet 0 1, movedMeet 0 2, movedMeet 1 2} := by
  ext x
  constructor
  · rintro ⟨⟨i, j, s, t, hs, ht, hne⟩, hK⟩
    have hij := movedFun_ne (hs.trans ht.symm) hne
    rw [eq_movedMeet hij hs ht hK]
    exact movedMeet_mem_three hij
  · intro hx
    have key : ∀ k l : Fin 3, k ≠ l → movedMeet k l ∈ flipMoved.crossings ∩ flipDisc := by
      intro k l hkl
      obtain ⟨⟨s, hs⟩, hK⟩ := movedMeet_spec hkl
      obtain ⟨⟨t, ht⟩, -⟩ := movedMeet_spec (Ne.symm hkl)
      rw [movedMeet_comm] at ht
      exact ⟨⟨k, l, s, t, hs, ht, movedFun_ne_of_ne hkl s t⟩, mem_flipDisc_of_lt hK⟩
    rcases hx with rfl | rfl | rfl
    · exact key 0 1 (by decide)
    · exact key 0 2 (by decide)
    · exact key 1 2 (by decide)

noncomputable def flipEnd (ke : Fin 3 × Bool) : ℝ × ℝ :=
  (flipFun ke.1 (if ke.2 then flipB ke.1 else flipA ke.1)).1

lemma flipEnd_mem_frontier (ke : Fin 3 × Bool) : flipEnd ke ∈ frontier flipDisc := by
  obtain ⟨k, e⟩ := ke
  cases e
  · exact (flipBase_isArcIn' k).2.2.1
  · exact (flipBase_isArcIn' k).2.2.2.1

lemma flipEnd_injective : Function.Injective flipEnd := by
  rintro ⟨k, e⟩ ⟨l, e'⟩ h
  by_cases hkl : k = l
  · subst hkl
    obtain ⟨-, n, hn⟩ := flipBase.eq k k _ _ (Prod.ext h rfl)
    obtain ⟨hab, hba, -⟩ := flipBase_isArcIn' k
    cases e <;> cases e' <;> simp only [if_true, if_false, Bool.false_eq_true] at hn
    · rfl
    · have h1 : (0 : ℝ) < n := by linarith
      have h2 : (n : ℝ) < 1 := by linarith
      have h1' : (0 : ℤ) < n := by exact_mod_cast h1
      have h2' : n < (1 : ℤ) := by exact_mod_cast h2
      omega
    · have h1 : (n : ℝ) < 0 := by linarith
      have h2 : (-1 : ℝ) < n := by linarith
      have h1' : n < (0 : ℤ) := by exact_mod_cast h1
      have h2' : (-1 : ℤ) < n := by exact_mod_cast h2
      omega
    · rfl
  · exfalso
    have hf := mem_frontier_flipDisc.1 (flipEnd_mem_frontier (k, e))
    have hk := onCirc_flipFun k (if e then flipB k else flipA k)
    have hl := onCirc_flipFun l (if e' then flipB l else flipA l)
    change OnCirc (flipC k) (flipEnd (k, e)) at hk
    change OnCirc (flipC l) (flipEnd (l, e')) at hl
    rw [← h] at hl
    have hK : flipEnd (k, e) ∈ flipDisc := by
      show (flipEnd (k, e)).1 ^ 2 + (flipEnd (k, e)).2 ^ 2 ≤ 1
      exact hf.le
    have hm := eq_flipMeet hkl hk hl hK
    have hs := (flipMeet_spec hkl).2.2
    rw [← hm] at hs
    linarith

theorem flipBase_rim : flipBase.image ∩ frontier flipDisc = range flipEnd := by
  ext x
  constructor
  · rintro ⟨hx, hf⟩
    obtain ⟨k, t, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨t', ht', e⟩ := flipFun_reduce k t
    change (flipFun k t).1 ∈ frontier flipDisc at hf
    rw [← e] at hf
    rcases eq_end_of_frontier k ht' hf with h | h
    · exact ⟨(k, false), by
        show (flipFun k (if false = true then flipB k else flipA k)).1 = (flipFun k t).1
        rw [if_neg Bool.false_ne_true, ← h, e]⟩
    · exact ⟨(k, true), by
        show (flipFun k (if true = true then flipB k else flipA k)).1 = (flipFun k t).1
        rw [if_pos rfl, ← h, e]⟩
  · rintro ⟨⟨k, e⟩, rfl⟩
    exact ⟨mem_iUnion.2 ⟨k, _, rfl⟩, flipEnd_mem_frontier (k, e)⟩

theorem flipMoved_rim : flipMoved.image ∩ frontier flipDisc = range flipEnd := by
  rw [← flipBase_rim]
  ext x
  constructor
  · rintro ⟨hx, hf⟩
    obtain ⟨k, t, rfl⟩ := mem_iUnion.1 hx
    change (twist turnAngle (flipFun k t)).1 ∈ frontier flipDisc at hf
    have hf' := (twist_mem_frontier_iff turnAngle _).1 hf
    refine ⟨mem_iUnion.2 ⟨k, t, ?_⟩, ?_⟩
    · show (flipFun k t).1 = (twist turnAngle (flipFun k t)).1
      rw [twist_of_mem_frontier hf']
    · show (twist turnAngle (flipFun k t)).1 ∈ frontier flipDisc
      exact hf
  · rintro ⟨hx, hf⟩
    obtain ⟨k, t, rfl⟩ := mem_iUnion.1 hx
    change (flipFun k t).1 ∈ frontier flipDisc at hf
    refine ⟨mem_iUnion.2 ⟨k, t, ?_⟩, hf⟩
    show (twist turnAngle (flipFun k t)).1 = (flipFun k t).1
    rw [twist_of_mem_frontier hf]

lemma flipArc_inter {k l : Fin 3} (hkl : k ≠ l) : flipArc k ∩ flipArc l = {flipMeet k l} := by
  ext x
  constructor
  · rintro ⟨hk, hl⟩
    rw [← range_inter_flipDisc] at hk hl
    obtain ⟨⟨s, rfl⟩, hK⟩ := hk
    obtain ⟨⟨t, ht⟩, -⟩ := hl
    change (flipFun l t).1 = (flipFun k s).1 at ht
    have hx := onCirc_flipFun l t
    rw [ht] at hx
    exact eq_flipMeet hkl (onCirc_flipFun k s) hx hK
  · rintro rfl
    obtain ⟨hk, hl, hK⟩ := flipMeet_spec hkl
    rw [← range_inter_flipDisc, ← range_inter_flipDisc]
    exact ⟨⟨exists_flipFun_of_onCirc hk, mem_flipDisc_of_lt hK⟩,
      ⟨exists_flipFun_of_onCirc hl, mem_flipDisc_of_lt hK⟩⟩

lemma movedArc_inter {k l : Fin 3} (hkl : k ≠ l) : movedArc k ∩ movedArc l = {movedMeet k l} := by
  ext x
  constructor
  · rintro ⟨hk, hl⟩
    rw [← range_moved_inter_flipDisc] at hk hl
    obtain ⟨⟨s, hs⟩, hK⟩ := hk
    obtain ⟨⟨t, ht⟩, -⟩ := hl
    exact eq_movedMeet hkl hs ht hK
  · rintro rfl
    obtain ⟨hs, hK⟩ := movedMeet_spec hkl
    obtain ⟨⟨t, ht⟩, -⟩ := movedMeet_spec (Ne.symm hkl)
    rw [movedMeet_comm] at ht
    rw [← range_moved_inter_flipDisc, ← range_moved_inter_flipDisc]
    exact ⟨⟨hs, mem_flipDisc_of_lt hK⟩, ⟨⟨t, ht⟩, mem_flipDisc_of_lt hK⟩⟩

lemma ne_of_fst_ne {p q : ℝ × ℝ} (h : p.1 ≠ q.1) : p ≠ q := fun e => h (congrArg Prod.fst e)

theorem flipBase_isTriangleIn : flipBase.IsTriangleIn flipDisc := by
  obtain ⟨-, -, a1, -, -, -⟩ := meet02_spec
  obtain ⟨-, -, -, b2, -, -⟩ := meet12_spec
  refine ⟨fun k => k, flipA, flipB, flipBase_image_inter, ?_, ?_, fun k =>
    ⟨(flipBase_isArcIn' k).1, (flipBase_isArcIn' k).2.2.2.2.2, (flipBase_isArcIn' k).2.2.2.2.1⟩,
    ?_, ?_, ![flipMeet 1 2, flipMeet 0 2, flipMeet 0 1], ?_, ?_⟩
  · rw [flipBase_crossings_inter]
    refine ncard_eq_three.2 ⟨_, _, _, ne_of_fst_ne ?_, ne_of_fst_ne ?_, ne_of_fst_ne ?_, rfl⟩
    · show (1 / 2 : ℝ) ≠ meet02.1; exact ne_of_lt (by linarith)
    · show (1 / 2 : ℝ) ≠ meet12.1; exact ne_of_gt (by linarith)
    · show meet02.1 ≠ meet12.1; exact ne_of_gt (by linarith)
  · rw [flipBase_rim, ncard_range_of_injective flipEnd_injective, Nat.card_eq_fintype_card,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  · intro k l hkl
    rw [disjoint_left]
    rintro _ ⟨s, -, rfl⟩ ⟨t, -, h⟩
    exact flipFun_ne_of_ne hkl s t h.symm
  · rw [flipBase_rim]
    refine Subset.antisymm ?_ (iUnion_subset fun k => ?_)
    · rintro _ ⟨⟨k, e⟩, rfl⟩
      refine mem_iUnion.2 ⟨k, ?_⟩
      cases e
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro _ (rfl | rfl)
      · exact ⟨(k, false), rfl⟩
      · exact ⟨(k, true), rfl⟩
  · rw [flipBase_crossings_inter]
    ext x
    constructor
    · rintro (rfl | rfl | rfl)
      exacts [⟨2, rfl⟩, ⟨1, rfl⟩, ⟨0, rfl⟩]
    · rintro ⟨m, rfl⟩
      fin_cases m
      exacts [Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), Or.inl rfl]
  · intro k l m hkl hkm hlm
    change flipArc k ∩ flipArc l = _
    rw [flipArc_inter hkl]
    fin_cases k <;> fin_cases l <;> fin_cases m <;>
      first | exact absurd rfl hkl | exact absurd rfl hkm | exact absurd rfl hlm | rfl

theorem flipMoved_isTriangleIn : flipMoved.IsTriangleIn flipDisc := by
  obtain ⟨-, -, c1, c2, -, -⟩ := turn02_spec
  obtain ⟨-, -, d1, -, -, -⟩ := turn12_spec
  refine ⟨fun k => k, flipA, flipB, flipMoved_image_inter, ?_, ?_, fun k =>
    ⟨(flipMoved_isArcIn' k).1, (flipMoved_isArcIn' k).2.2.2.2.2,
      (flipMoved_isArcIn' k).2.2.2.2.1⟩,
    ?_, ?_, ![movedMeet 1 2, movedMeet 0 2, movedMeet 0 1], ?_, ?_⟩
  · rw [flipMoved_crossings_inter]
    refine ncard_eq_three.2 ⟨_, _, _, ne_of_fst_ne ?_, ne_of_fst_ne ?_, ne_of_fst_ne ?_, rfl⟩
    · show (1 / 2 : ℝ) ≠ turn02.1; exact ne_of_gt (by linarith)
    · show (1 / 2 : ℝ) ≠ turn12.1; exact ne_of_lt (by linarith)
    · show turn02.1 ≠ turn12.1; exact ne_of_lt (by linarith)
  · rw [flipMoved_rim, ncard_range_of_injective flipEnd_injective, Nat.card_eq_fintype_card,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  · intro k l hkl
    rw [disjoint_left]
    rintro _ ⟨s, -, rfl⟩ ⟨t, -, h⟩
    exact movedFun_ne_of_ne hkl s t h.symm
  · rw [flipMoved_rim]
    refine Subset.antisymm ?_ (iUnion_subset fun k => ?_)
    · rintro _ ⟨⟨k, e⟩, rfl⟩
      refine mem_iUnion.2 ⟨k, ?_⟩
      have hf := flipEnd_mem_frontier (k, e)
      cases e
      · refine Or.inl ?_
        show flipEnd (k, false) = (twist turnAngle (flipFun k (flipA k))).1
        rw [twist_of_mem_frontier (p := flipFun k (flipA k)) hf]
        rfl
      · refine Or.inr ?_
        show flipEnd (k, true) = (twist turnAngle (flipFun k (flipB k))).1
        rw [twist_of_mem_frontier (p := flipFun k (flipB k)) hf]
        rfl
    · rintro _ (rfl | rfl)
      · refine ⟨(k, false), ?_⟩
        have hf := flipEnd_mem_frontier (k, false)
        show flipEnd (k, false) = (twist turnAngle (flipFun k (flipA k))).1
        rw [twist_of_mem_frontier (p := flipFun k (flipA k)) hf]
        rfl
      · refine ⟨(k, true), ?_⟩
        have hf := flipEnd_mem_frontier (k, true)
        show flipEnd (k, true) = (twist turnAngle (flipFun k (flipB k))).1
        rw [twist_of_mem_frontier (p := flipFun k (flipB k)) hf]
        rfl
  · rw [flipMoved_crossings_inter]
    ext x
    constructor
    · rintro (rfl | rfl | rfl)
      exacts [⟨2, rfl⟩, ⟨1, rfl⟩, ⟨0, rfl⟩]
    · rintro ⟨m, rfl⟩
      fin_cases m
      exacts [Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), Or.inl rfl]
  · intro k l m hkl hkm hlm
    change movedArc k ∩ movedArc l = _
    rw [movedArc_inter hkl]
    fin_cases k <;> fin_cases l <;> fin_cases m <;>
      first | exact absurd rfl hkl | exact absurd rfl hkm | exact absurd rfl hlm | rfl

theorem flipBase_hasLayersIn :
    flipBase.HasLayersIn flipDisc (m := 3) (fun k => k) flipA flipB := by
  refine ⟨flipBase_isArcIn', flipBase_image_inter, fun x hx => ?_⟩
  have key : ∀ k l : Fin 3, l < k → x = flipMeet l k → ∃ k l : Fin 3, l < k ∧
      ∃ p ∈ Icc (flipA k) (flipB k), ∃ q ∈ Icc (flipA l) (flipB l),
        flipBase.IsCrossing x k p l q := by
    intro k l hlk hx
    have hm : x ∈ flipArc l ∩ flipArc k := by rw [flipArc_inter hlk.ne, hx]; rfl
    obtain ⟨⟨q, hq, eq⟩, p, hp, ep⟩ := hm
    exact ⟨k, l, hlk, p, hp, q, hq, ep, eq, show ((l : ℕ) : ℝ) < (k : ℕ) by exact_mod_cast hlk⟩
  rw [flipBase_crossings_inter] at hx
  rcases hx with h | h | h
  exacts [key 1 0 (by decide) h, key 2 0 (by decide) h, key 2 1 (by decide) h]

theorem flipMoved_hasLayersIn :
    flipMoved.HasLayersIn flipDisc (m := 3) (fun k => k) flipA flipB := by
  refine ⟨flipMoved_isArcIn', flipMoved_image_inter, fun x hx => ?_⟩
  have key : ∀ k l : Fin 3, l < k → x = movedMeet l k → ∃ k l : Fin 3, l < k ∧
      ∃ p ∈ Icc (flipA k) (flipB k), ∃ q ∈ Icc (flipA l) (flipB l),
        flipMoved.IsCrossing x k p l q := by
    intro k l hlk hx
    have hm : x ∈ movedArc l ∩ movedArc k := by rw [movedArc_inter hlk.ne, hx]; rfl
    obtain ⟨⟨q, hq, eq⟩, p, hp, ep⟩ := hm
    exact ⟨k, l, hlk, p, hp, q, hq, ep, eq, show ((l : ℕ) : ℝ) < (k : ℕ) by exact_mod_cast hlk⟩
  rw [flipMoved_crossings_inter] at hx
  rcases hx with h | h | h
  exacts [key 1 0 (by decide) h, key 2 0 (by decide) h, key 2 1 (by decide) h]

noncomputable def flipMu : Fin 3 → ℝ × ℝ → ℝ
  | 0 => fun p => p.2
  | 1 => fun p => -p.2
  | 2 => fun p => -p.1

lemma sin_lt_sin_of_mid {s s' : ℝ} (h : s < s') (h1 : s' < s + 1)
    (hc : 0 < cos (2 * π * ((s + s') / 2))) : sin (2 * π * s) < sin (2 * π * s') := by
  have hd : 0 < sin (π * (s' - s)) :=
    sin_pos_of_pos_of_lt_pi (mul_pos pi_pos (by linarith)) (by nlinarith [pi_pos])
  have e := Real.sin_sub_sin (2 * π * s') (2 * π * s)
  rw [show (2 * π * s' - 2 * π * s) / 2 = π * (s' - s) by ring,
    show (2 * π * s' + 2 * π * s) / 2 = 2 * π * ((s + s') / 2) by ring] at e
  nlinarith [mul_pos hd hc]

lemma sin_gt_sin_of_mid {s s' : ℝ} (h : s < s') (h1 : s' < s + 1)
    (hc : cos (2 * π * ((s + s') / 2)) < 0) : sin (2 * π * s') < sin (2 * π * s) := by
  have hd : 0 < sin (π * (s' - s)) :=
    sin_pos_of_pos_of_lt_pi (mul_pos pi_pos (by linarith)) (by nlinarith [pi_pos])
  have e := Real.sin_sub_sin (2 * π * s') (2 * π * s)
  rw [show (2 * π * s' - 2 * π * s) / 2 = π * (s' - s) by ring,
    show (2 * π * s' + 2 * π * s) / 2 = 2 * π * ((s + s') / 2) by ring] at e
  nlinarith [mul_pos hd (neg_pos.2 hc)]

lemma cos_lt_cos_of_mid {s s' : ℝ} (h : s < s') (h1 : s' < s + 1)
    (hc : 0 < sin (2 * π * ((s + s') / 2))) : cos (2 * π * s') < cos (2 * π * s) := by
  have hd : 0 < sin (π * (s' - s)) :=
    sin_pos_of_pos_of_lt_pi (mul_pos pi_pos (by linarith)) (by nlinarith [pi_pos])
  have e := Real.cos_sub_cos (2 * π * s') (2 * π * s)
  rw [show (2 * π * s' - 2 * π * s) / 2 = π * (s' - s) by ring,
    show (2 * π * s' + 2 * π * s) / 2 = 2 * π * ((s + s') / 2) by ring] at e
  nlinarith [mul_pos hc hd]

lemma arc_mid {k : Fin 3} {s s' : ℝ} (hs : s ∈ Icc (flipA k) (flipB k))
    (hs' : s' ∈ Icc (flipA k) (flipB k)) :
    s' < s + 1 ∧ (flipFun k ((s + s') / 2)).1.1 ^ 2 + (flipFun k ((s + s') / 2)).1.2 ^ 2 ≤ 1 := by
  obtain ⟨-, hba, -⟩ := flipBase_isArcIn' k
  exact ⟨by linarith [hs.1, hs'.2],
    window_mem k ⟨by linarith [hs.1, hs'.1], by linarith [hs.2, hs'.2]⟩⟩

lemma flipMu_strictMonoOn : ∀ k : Fin 3,
    StrictMonoOn (fun t => flipMu k (flipFun k t).1) (Icc (flipA k) (flipB k))
  | 0 => fun s hs s' hs' h => by
    obtain ⟨h1, hK⟩ := arc_mid hs hs'
    obtain ⟨hx, -, -, -⟩ := coords_of_disc hK
    simp only [flipMu, flipFun, flipC] at hx ⊢
    linarith [sin_lt_sin_of_mid h h1 (by linarith)]
  | 1 => fun s hs s' hs' h => by
    obtain ⟨h1, hK⟩ := arc_mid hs hs'
    obtain ⟨-, hx, -, -⟩ := coords_of_disc hK
    simp only [flipMu, flipFun, flipC] at hx ⊢
    linarith [sin_gt_sin_of_mid h h1 (by linarith)]
  | 2 => fun s hs s' hs' h => by
    obtain ⟨h1, hK⟩ := arc_mid hs hs'
    obtain ⟨-, -, hy, -⟩ := coords_of_disc hK
    simp only [flipMu, flipFun, flipC] at hy ⊢
    linarith [cos_lt_cos_of_mid h h1 (by linarith)]

noncomputable def movedMu : Fin 3 → ℝ × ℝ → ℝ
  | 0 => fun p => p.2
  | 1 => fun p => -p.2
  | 2 => fun p => -(unturn p).1

lemma flip_pt {k l : Fin 3} (hkl : k ≠ l) {s u : ℝ} (hs : s ∈ Icc (flipA k) (flipB k))
    (hu : u ∈ Icc (flipA l) (flipB l)) (e : (flipFun k s).1 = (flipFun l u).1) :
    (flipFun k s).1 = flipMeet k l := by
  have hx : (flipFun k s).1 ∈ flipArc k ∩ flipArc l := ⟨⟨s, hs, rfl⟩, ⟨u, hu, e.symm⟩⟩
  rw [flipArc_inter hkl] at hx
  exact hx

lemma moved_pt {k l : Fin 3} (hkl : k ≠ l) {t u : ℝ} (ht : t ∈ Icc (flipA k) (flipB k))
    (hu : u ∈ Icc (flipA l) (flipB l)) (e : (movedFun k t).1 = (movedFun l u).1) :
    (movedFun k t).1 = movedMeet k l := by
  have hx : (movedFun k t).1 ∈ movedArc k ∩ movedArc l := ⟨⟨t, ht, rfl⟩, ⟨u, hu, e.symm⟩⟩
  rw [movedArc_inter hkl] at hx
  exact hx

lemma movedMu_eq {k l : Fin 3} (hkl : k ≠ l) {t : ℝ} (ht : (movedFun k t).1 = movedMeet k l) :
    flipMu k (flipFun k t).1 = movedMu k (movedMeet k l) := by
  have hsq := (movedMeet_spec hkl).2
  rw [← ht]
  by_cases hk : k = 2
  · subst hk
    have hq : topSq t < 49 / 100 := by
      have e := twist_sq turnAngle (flipFun 2 t)
      rw [topSq]
      rw [← ht] at hsq
      change (twist turnAngle (flipFun 2 t)).1.1 ^ 2 + (twist turnAngle (flipFun 2 t)).1.2 ^ 2 <
        49 / 100 at hsq
      linarith
    rw [movedFun_two, radialCut_of_le_one hq.le, mul_one]
    show -(flipFun 2 t).1.1 = -(unturn (rot2 turnAngle (flipFun 2 t).1)).1
    rw [unturn_rot2]
  · rw [movedFun_of_ne hk]
    fin_cases k
    · rfl
    · rfl
    · exact absurd rfl hk

lemma flip_orders : ∀ k l m : Fin 3, k ≠ l → k ≠ m → l ≠ m →
    (flipMu k (flipMeet k l) < flipMu k (flipMeet k m) ↔
      movedMu k (movedMeet k m) < movedMu k (movedMeet k l))
  | 0, 0, 0, h, _, _ | 0, 0, 1, h, _, _ | 0, 0, 2, h, _, _ | 1, 1, 0, h, _, _
  | 1, 1, 1, h, _, _ | 1, 1, 2, h, _, _ | 2, 2, 0, h, _, _ | 2, 2, 1, h, _, _
  | 2, 2, 2, h, _, _ => absurd rfl h
  | 0, 1, 0, _, h, _ | 0, 2, 0, _, h, _ | 1, 0, 1, _, h, _ | 1, 2, 1, _, h, _
  | 2, 0, 2, _, h, _ | 2, 1, 2, _, h, _ => absurd rfl h
  | 0, 1, 1, _, _, h | 0, 2, 2, _, _, h | 1, 0, 0, _, _, h | 1, 2, 2, _, _, h
  | 2, 0, 0, _, _, h | 2, 1, 1, _, _, h => absurd rfl h
  | 0, 1, 2, _, _, _ | 0, 2, 1, _, _, _ | 1, 0, 2, _, _, _ | 1, 2, 0, _, _, _
  | 2, 0, 1, _, _, _ | 2, 1, 0, _, _, _ => by
    obtain ⟨-, -, a1, a2, a3, a4⟩ := meet02_spec
    obtain ⟨-, -, b1, b2, b3, b4⟩ := meet12_spec
    obtain ⟨-, -, c1, c2, c3, c4⟩ := turn02_spec
    obtain ⟨-, -, d1, d2, d3, d4⟩ := turn12_spec
    constructor <;> intro h <;>
      simp only [flipMu, movedMu, flipMeet, movedMeet, unturn] at h ⊢ <;> linarith

theorem flip_reversed : ∀ k l m : Fin 3, k ≠ l → k ≠ m → l ≠ m →
    ∀ s ∈ Icc (flipA k) (flipB k), ∀ s' ∈ Icc (flipA k) (flipB k),
    ∀ t ∈ Icc (flipA k) (flipB k), ∀ t' ∈ Icc (flipA k) (flipB k),
    (∃ u ∈ Icc (flipA l) (flipB l), (flipFun k s).1 = (flipFun l u).1) →
    (∃ u ∈ Icc (flipA m) (flipB m), (flipFun k s').1 = (flipFun m u).1) →
    (∃ u ∈ Icc (flipA l) (flipB l), (movedFun k t).1 = (movedFun l u).1) →
    (∃ u ∈ Icc (flipA m) (flipB m), (movedFun k t').1 = (movedFun m u).1) →
    (s < s' ↔ t' < t) := by
  intro k l m hkl hkm hlm s hs s' hs' t ht t' ht' ⟨u, hu, e1⟩ ⟨u', hu', e2⟩ ⟨v, hv, e3⟩
    ⟨v', hv', e4⟩
  have p1 := flip_pt hkl hs hu e1
  have p2 := flip_pt hkm hs' hu' e2
  have q1 := moved_pt hkl ht hv e3
  have q2 := moved_pt hkm ht' hv' e4
  rw [← (flipMu_strictMonoOn k).lt_iff_lt hs hs', ← (flipMu_strictMonoOn k).lt_iff_lt ht' ht]
  show flipMu k (flipFun k s).1 < flipMu k (flipFun k s').1 ↔
    flipMu k (flipFun k t').1 < flipMu k (flipFun k t).1
  rw [p1, p2, movedMu_eq hkl q1, movedMu_eq hkm q2]
  exact flip_orders k l m hkl hkm hlm

lemma flip_onCirc_meet {i j m : Fin 3} (hij : i ≠ j) (h : OnCirc (flipC m) (flipMeet i j)) :
    m = i ∨ m = j := by
  obtain ⟨hi, hj, -⟩ := flipMeet_spec hij
  by_contra hm
  push Not at hm
  obtain ⟨hmi, hmj⟩ := hm
  fin_cases i <;> fin_cases j <;> fin_cases m <;>
    first
    | exact absurd rfl hij | exact absurd rfl hmi | exact absurd rfl hmj
    | exact not_onCirc_three hi hj h | exact not_onCirc_three hj hi h
    | exact not_onCirc_three hi h hj | exact not_onCirc_three hj h hi
    | exact not_onCirc_three h hi hj | exact not_onCirc_three h hj hi

lemma flip_arc_shift {i : Fin 3} {a b : ℝ} (hab : a < b) (hba : b < a + 1)
    (ha : (flipFun i a).1 ∈ frontier flipDisc) (hb : (flipFun i b).1 ∈ frontier flipDisc)
    (hin : ∀ t ∈ Ioo a b, (flipFun i t).1 ∈ interior flipDisc) :
    ∃ n : ℤ, a = flipA i + n ∧ b = flipB i + n := by
  obtain ⟨hw0, hw1⟩ := flipW_bounds i
  have hred : ∀ (x : ℝ) (n : ℤ), flipFun i (x - n) = flipFun i x := fun x n => by
    have := toFun_add_int flipBase i (-n) x
    rw [Int.cast_neg, ← sub_eq_add_neg] at this
    exact this
  have hwin : ∀ x : ℝ, ∃ n : ℤ, |x - n - flipPhi i / (2 * π)| ≤ 1 / 2 := fun x =>
    ⟨round (x - flipPhi i / (2 * π)), by
      rw [show x - round (x - flipPhi i / (2 * π)) - flipPhi i / (2 * π) =
        (x - flipPhi i / (2 * π)) - round (x - flipPhi i / (2 * π)) by ring]
      exact abs_sub_round _⟩
  have hAB : flipB i = flipA i + 2 * flipW i := by rw [flipA, flipB]; ring
  obtain ⟨n, hn⟩ := hwin a
  have ha' : a - n = flipA i := by
    rcases eq_end_of_frontier i hn (by rw [hred]; exact ha) with h | h
    · exact h
    · exfalso
      have hε0 : 0 < min ((b - a) / 2) (1 / 8) := lt_min (by linarith) (by norm_num)
      have hε1 : min ((b - a) / 2) (1 / 8) ≤ (b - a) / 2 := min_le_left _ _
      have hε2 : min ((b - a) / 2) (1 / 8) ≤ 1 / 8 := min_le_right _ _
      have hK := interior_subset (hin (a + min ((b - a) / 2) (1 / 8)) ⟨by linarith, by linarith⟩)
      rw [← hred (a + min ((b - a) / 2) (1 / 8)) n] at hK
      have hw' : |a + min ((b - a) / 2) (1 / 8) - n - flipPhi i / (2 * π)| ≤ 1 / 2 := by
        rw [show a + min ((b - a) / 2) (1 / 8) - n - flipPhi i / (2 * π) =
          (a - n - flipPhi i / (2 * π)) + min ((b - a) / 2) (1 / 8) by ring, h, flipB, abs_le]
        constructor <;> linarith
      have := ((mem_flipDisc_iff_window i hw').1 hK).2
      linarith
  obtain ⟨m, hm⟩ := hwin b
  rcases eq_end_of_frontier i hm (by rw [hred]; exact hb) with h | h
  · exfalso
    have h1 : (n : ℝ) < m := by linarith
    have h2 : (m : ℝ) < n + 1 := by linarith
    have h1' : n < m := by exact_mod_cast h1
    have h2' : m < n + 1 := by exact_mod_cast h2
    omega
  · have h1 : (n : ℝ) < m + 1 := by linarith
    have h2 : (m : ℝ) < n + 1 := by linarith
    have h1' : n < m + 1 := by exact_mod_cast h1
    have h2' : m < n + 1 := by exact_mod_cast h2
    have hmn : (m : ℝ) = n := by exact_mod_cast (show m = n by omega)
    exact ⟨n, by linarith, by linarith⟩

lemma flipBase_arc_shift {i : Fin 3} {a b : ℝ} (h : flipBase.IsArcIn flipDisc i a b) :
    ∃ n : ℤ, a = flipA i + n ∧ b = flipB i + n :=
  flip_arc_shift h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1

lemma flipBase_layer_hits {c : Fin 3 → Fin 3} {a b : Fin 3 → ℝ}
    (h : flipBase.HasLayersIn flipDisc c a b) {i j : Fin 3} (hij : i ≠ j) :
    ∃ k l, c k ≠ c l ∧ (c k = i ∨ c k = j) ∧ (c l = i ∨ c l = j) := by
  have hx : flipMeet i j ∈ flipBase.crossings ∩ flipDisc := by
    rw [flipBase_crossings_inter]; exact flipMeet_mem_three hij
  obtain ⟨k, l, -, p, -, q, -, hp, hq, hz⟩ := h.2.2 _ hx
  refine ⟨k, l, fun e => ?_, flip_onCirc_meet hij ?_, flip_onCirc_meet hij ?_⟩
  · rw [e] at hz; exact absurd hz (lt_irrefl _)
  · rw [← hp]; exact onCirc_flipFun _ p
  · rw [← hq]; exact onCirc_flipFun _ q

lemma flipBase_layer_injective {c : Fin 3 → Fin 3} {a b : Fin 3 → ℝ}
    (h : flipBase.HasLayersIn flipDisc c a b) : Function.Injective c := by
  refine Finite.injective_iff_surjective.2 fun v => ?_
  obtain ⟨k, l, hkl, hk, hl⟩ := flipBase_layer_hits h (show (0 : Fin 3) ≠ 1 by decide)
  obtain ⟨k', l', hkl', hk', hl'⟩ := flipBase_layer_hits h (show (0 : Fin 3) ≠ 2 by decide)
  have hv : v = 0 ∨ v = 1 ∨ v = 2 := by revert v; decide
  rcases hv with rfl | rfl | rfl
  · rcases hk with e | e
    · exact ⟨k, e⟩
    · rcases hl with e' | e'
      · exact ⟨l, e'⟩
      · exact absurd (e.trans e'.symm) hkl
  · rcases hk with e | e
    · rcases hl with e' | e'
      · exact absurd (e.trans e'.symm) hkl
      · exact ⟨l, e'⟩
    · exact ⟨k, e⟩
  · rcases hk' with e | e
    · rcases hl' with e' | e'
      · exact absurd (e.trans e'.symm) hkl'
      · exact ⟨l', e'⟩
    · exact ⟨k', e⟩

lemma flip_meet_params {i j : Fin 3} (hij : i ≠ j) :
    ∃ s ∈ Icc (flipA i) (flipB i), ∃ u ∈ Icc (flipA j) (flipB j),
      (flipFun i s).1 = flipMeet i j ∧ (flipFun j u).1 = flipMeet i j := by
  have hx : flipMeet i j ∈ flipArc i ∩ flipArc j := by rw [flipArc_inter hij]; rfl
  obtain ⟨⟨s, hs, es⟩, u, hu, eu⟩ := hx
  exact ⟨s, hs, u, hu, es, eu⟩

end TrianglePair
