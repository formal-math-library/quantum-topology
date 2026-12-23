import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SeifertHandle.FirstEllipse

/-!
# The walls with the first ellipse drawn in

On the side of the first ellipse the map drawing it in carries the walls of the quadrant domain
onto the walls drawn over the three levels.

## Main results

* `Canon.SeifertHandle.firstMap_mem_graphWall_iff`
-/

noncomputable section

open Set

namespace Canon.SeifertHandle

theorem levels_of_pos {ρ : ℝ} (h : 0 < ρ) :
    lowerLevel ρ = cornerGraph ρ * notch (ρ - 1 / 3) ∧
      middleLevel ρ = cornerGraph ρ * (1 - notch (ρ - 1 / 3)) ∧ upperLevel ρ = 1 := by
  have hb : notch (ρ + 1 / 3) = 0 := notch_eq_zero (le_abs.2 (Or.inl (by linarith)))
  refine ⟨rfl, ?_, ?_⟩
  · rw [middleLevel, hb]; ring
  · rw [upperLevel, hb]; ring

theorem notch_sub_of_abs_le {ρ : ℝ} (h : |bandAcross ρ| ≤ 1) :
    notch (ρ - 1 / 3) = min (1 - |bandAcross ρ|) (1 / 2) :=
  max_eq_right (le_min (sub_nonneg.2 h) (by norm_num))

theorem cornerGraph_of_abs_le {ρ : ℝ} (h : |bandAcross ρ| ≤ 1) :
    cornerGraph ρ = bandHeight ρ := by
  obtain ⟨h0, h1⟩ := abs_le.1 h
  rw [bandAcross] at h0 h1
  rw [bandHeight_of_abs_le h, cornerGraph, clampUnit_of_mem ⟨by linarith, by linarith⟩]

theorem tentPoint_mem_graphWall_iff {r ω t : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) (hω : |ω| ≤ 1)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (tentPoint r ω t ∈ graphWall 0 ↔ t = 1) ∧ (tentPoint r ω t ∈ graphWall 1 ↔ |ω| = 1) ∧
      (tentPoint r ω t ∈ graphWall 2 ↔ t = 0) := by
  obtain ⟨e, eT, eY, hY⟩ := tentPoint_coords (ω := ω) (t := t) (Ioc_subset_Icc_self hr)
  set ρ := (tentPoint r ω t).1 with hρdef
  have hX : |bandAcross ρ| ≤ 1 := hY.trans hω
  obtain ⟨hX0, hX1⟩ := abs_le.1 hX
  rw [bandAcross] at hX0 hX1
  obtain ⟨eL, eM, eU⟩ := levels_of_pos (show 0 < ρ by linarith)
  set n := notch (ρ - 1 / 3) with hndef
  have hn : n = min (1 - |ω| * (1 + r) / 2) (1 / 2) := by rw [hndef, notch_sub_of_abs_le hX, eY]
  have hn2 : n ≤ 1 / 2 := hn ▸ min_le_right _ _
  have hn1 : n ≤ 1 - |ω| * (1 + r) / 2 := hn ▸ min_le_left _ _
  have hn0 : (1 - r) / 2 ≤ n := by
    rw [hn]; refine le_min ?_ (by linarith [hr.1])
    nlinarith [hr.1, abs_nonneg ω]
  rw [cornerGraph_of_abs_le hX] at eL eM
  have hg := bandHeight_pos ρ
  have hs : (tentPoint r ω t).2.1 = bandHeight ρ * (1 / 2 + r * (t - 1 / 2)) := rfl
  have hg1 : bandHeight ρ * (1 / 2 + r * (t - 1 / 2)) < 1 := by
    rw [bandHeight_of_abs_le hX]
    have : 1 / 2 + r * (t - 1 / 2) ≤ 1 := by nlinarith [hr.1, hr.2, ht.1, ht.2]
    nlinarith
  have hτ : (tentPoint r ω t).2.2 = 0 ↔ |ω| = 1 ∨ t = 0 ∨ t = 1 := by
    show 1 / 10 * (r * (1 - |ω|) * (1 / 2 - |t - 1 / 2|)) = 0 ↔ _
    rw [mul_eq_zero, mul_eq_zero, mul_eq_zero, or_iff_right (by norm_num : (1 / 10 : ℝ) ≠ 0),
      or_iff_right hr.1.ne', sub_eq_zero, sub_eq_zero, eq_comm (a := (1 : ℝ))]
    refine or_congr_right ⟨fun h => ?_, fun h => ?_⟩
    · rcases abs_choice (t - 1 / 2) with e' | e' <;> rw [e'] at h
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · rcases h with rfl | rfl <;> norm_num
  have hpart : |ω| = 1 → ρ ∈ levelLowerPart := fun h => by
    have h2 : 1 / 2 ≤ |bandAcross ρ| := by rw [eY, h]; linarith [hr.1]
    rcases le_abs.1 h2 with h' | h' <;> rw [bandAcross] at h'
    · exact Or.inr (show 43 / 120 ≤ ρ by linarith)
    · exact Or.inl ⟨by linarith, by linarith⟩
  have hne : n ≤ (1 - r) / 2 → |ω| = 1 := fun h => by
    rw [hn] at h
    rcases min_choice (1 - |ω| * (1 + r) / 2) (1 / 2 : ℝ) with e' | e' <;> rw [e'] at h
    · by_contra hc
      have := mul_pos (show 0 < 1 + r by linarith [hr.1]) (sub_pos.2 (lt_of_le_of_ne hω hc))
      linarith
    · linarith [hr.1]
  have hω1 : |ω| = 1 → n ≤ (1 - r) / 2 := fun h => by rw [h] at hn1; linarith
  have hrt := mul_nonneg hr.1.le ht.1
  have hrt' := mul_nonneg hr.1.le (sub_nonneg.2 ht.2)
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨h0, ⟨h1, -⟩, -⟩ := h
    rw [eM, hs, mul_le_mul_iff_right₀ hg] at h1
    rcases hτ.1 h0 with hw | ht' | ht'
    · by_contra hc
      have := mul_pos hr.1 (sub_pos.2 (lt_of_le_of_ne ht.2 hc))
      linarith [hω1 hw]
    · rw [ht'] at h1; linarith [hr.1]
    · exact ht'
  · subst h
    refine ⟨hτ.2 (Or.inr (Or.inr rfl)), ⟨?_, ?_⟩, Or.inr ⟨by linarith, by linarith⟩⟩
    · rw [eM, hs, mul_le_mul_iff_right₀ hg]; linarith
    · rw [eU, hs]; linarith
  · obtain ⟨h0, ⟨h1, h2⟩, -⟩ := h
    rw [eL, hs, mul_le_mul_iff_right₀ hg] at h1
    rw [eM, hs, mul_le_mul_iff_right₀ hg] at h2
    rcases hτ.1 h0 with hw | ht' | ht'
    · exact hw
    · rw [ht'] at h1; exact hne (by linarith)
    · rw [ht'] at h2; exact hne (by linarith)
  · refine ⟨hτ.2 (Or.inl h), ⟨?_, ?_⟩, hpart h⟩
    · rw [eL, hs, mul_le_mul_iff_right₀ hg]; linarith [hω1 h]
    · rw [eM, hs, mul_le_mul_iff_right₀ hg]; linarith [hω1 h]
  · obtain ⟨h0, h1 | h1⟩ := h
    · rw [eL, hs, mul_le_mul_iff_right₀ hg] at h1
      rcases hτ.1 h0 with hw | ht' | ht'
      · by_contra hc
        have := mul_pos hr.1 (lt_of_le_of_ne ht.1 (Ne.symm hc))
        linarith [hω1 hw]
      · exact ht'
      · rw [ht'] at h1; linarith [hr.1]
    · rw [eU, hs] at h1; linarith
  · subst h
    refine ⟨hτ.2 (Or.inr (Or.inl rfl)), Or.inl ?_⟩
    rw [eL, hs, mul_le_mul_iff_right₀ hg]; linarith

theorem graphWall_iff_uprightWall {q : ℝ × ℝ × ℝ} (hρ : 0 < q.1)
    (hG : tentProfile q.1 q.2.1 = 0) :
    (q ∈ graphWall 0 ↔ q ∈ uprightWall 0) ∧
      (q ∈ graphWall 1 ↔ q ∈ uprightWall 1 ∧ 1 ≤ |bandAcross q.1|) ∧
        (q ∈ graphWall 2 ↔ q ∈ uprightWall 2) := by
  obtain ⟨ρ, s, τ⟩ := q
  simp only at hρ hG
  obtain ⟨eL, eM, eU⟩ := levels_of_pos hρ
  have g0 : 1 / 2 ≤ cornerGraph ρ := le_max_of_le_right (le_min (by linarith) (by norm_num))
  have g1 : cornerGraph ρ ≤ 1 := clampUnit_le_one _
  have hmid : cornerGraph ρ ≤ s → s ≤ 1 → ρ ≤ 2 / 3 → ρ ≤ 4 * s / 3 - 2 / 3 := fun h _ h' => by
    rw [cornerGraph, clampUnit_of_mem ⟨by linarith, by linarith⟩] at h; linarith
  have hmid' : ρ ≤ 4 * s / 3 - 2 / 3 → s ≤ 1 → cornerGraph ρ ≤ s ∧ ρ ≤ 2 / 3 := fun h h' => by
    refine ⟨?_, by linarith⟩
    rw [cornerGraph, clampUnit_of_mem ⟨by linarith, by linarith⟩]; linarith
  have hmid'' : s ≤ cornerGraph ρ → 4 * s / 3 - 2 / 3 ≤ ρ := fun h => by
    rcases le_total ρ (2 / 3) with h' | h'
    · rw [cornerGraph, clampUnit_of_mem ⟨by linarith, by linarith⟩] at h; linarith
    · linarith
  have hlow : 4 * s / 3 - 2 / 3 ≤ ρ → s ≤ 1 → s ≤ cornerGraph ρ := fun h h' => by
    rw [cornerGraph]
    exact le_max_of_le_right (le_min (by linarith) h')
  by_cases hX : 1 ≤ |bandAcross ρ|
  · have hn : notch (ρ - 1 / 3) = 0 := notch_eq_zero (by
      rw [bandAcross, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 20)] at hX
      linarith)
    rw [hn, mul_zero] at eL
    rw [hn, sub_zero, mul_one] at eM
    refine ⟨⟨fun ⟨h0, ⟨h1, h2⟩, h3⟩ => ?_, fun ⟨h0, ⟨h1, h2⟩, h3⟩ => ?_⟩,
      ⟨fun ⟨h0, ⟨h1, h2⟩, _⟩ => ?_, fun ⟨⟨h0, ⟨h1, h2⟩, h3⟩, _⟩ => ?_⟩, ?_⟩
    · simp only [eM, eU] at h1 h2
      refine ⟨h0, ⟨by linarith, h2⟩, hmid h1 h2 ?_⟩
      rcases h3 with h3 | h3
      · exact absurd (show ρ ≤ -(43 / 120) from h3) (by linarith)
      · exact h3.2
    · obtain ⟨h4, h5⟩ := hmid' h3 h2
      exact ⟨h0, by simp only [eM, eU]; exact ⟨h4, h2⟩, Or.inr ⟨by linarith, h5⟩⟩
    · simp only [eL, eM] at h1 h2
      exact ⟨⟨h0, ⟨h1, h2.trans g1⟩, hmid'' h2⟩, hX⟩
    · refine ⟨h0, by simp only [eL, eM]; exact ⟨h1, hlow h3 h2⟩, ?_⟩
      rcases le_abs.1 hX with h' | h' <;> simp only [bandAcross] at h'
      · exact Or.inr (show 43 / 120 ≤ ρ by linarith)
      · exact Or.inl ⟨by linarith, by linarith⟩
    · show τ = 0 ∧ (s ≤ lowerLevel ρ ∨ upperLevel ρ ≤ s) ↔ τ = 0 ∧ (s ≤ 0 ∨ 1 ≤ s)
      rw [eL, eU]
  · rw [not_le] at hX
    rw [cornerGraph_of_abs_le hX.le] at eL eM g0 g1 hmid hmid' hlow hmid''
    have hn0 : 0 < notch (ρ - 1 / 3) := by
      rw [notch_sub_of_abs_le hX.le]; exact lt_min (by linarith) (by norm_num)
    have hn1 := (notch_mem (ρ - 1 / 3)).2
    set n := notch (ρ - 1 / 3)
    have hg := bandHeight_pos ρ
    have hbh : bandHeight ρ < 1 := by
      obtain ⟨a, b⟩ := abs_lt.1 hX
      rw [bandAcross] at a b
      rw [bandHeight_of_abs_le hX.le]; linarith
    obtain ⟨hρ0, hρ1⟩ := abs_lt.1 hX
    rw [bandAcross] at hρ0 hρ1
    have hs : s ≤ 0 ∨ bandHeight ρ ≤ s := by
      by_contra hc
      rw [not_or, not_le, not_le] at hc
      have hT : |s / bandHeight ρ - 1 / 2| < 1 / 2 := by
        rw [abs_lt]
        constructor
        · linarith [div_pos hc.1 hg]
        · linarith [(div_lt_one hg).2 hc.2]
      have : 0 < tentProfile ρ s := by
        rw [tentProfile, max_eq_right (by linarith), max_eq_right (by linarith)]
        exact mul_pos (by norm_num) (mul_pos (by linarith) (by linarith))
      linarith
    have hL : 0 < bandHeight ρ * n := mul_pos hg hn0
    have hM : bandHeight ρ * (1 - n) < bandHeight ρ := by nlinarith
    have hM' : bandHeight ρ * n ≤ bandHeight ρ * (1 - n) := by nlinarith
    refine ⟨⟨fun ⟨h0, ⟨h1, h2⟩, _⟩ => ?_, fun ⟨h0, ⟨h1, h2⟩, h3⟩ => ?_⟩,
      ⟨fun ⟨h0, ⟨h1, h2⟩, _⟩ => ?_, fun ⟨_, h⟩ => ?_⟩, ?_⟩
    · simp only [eM, eU] at h1 h2
      have : bandHeight ρ ≤ s := hs.resolve_left fun h => by linarith
      exact ⟨h0, ⟨by linarith, h2⟩, hmid this h2 (by linarith)⟩
    · obtain ⟨h4, h5⟩ := hmid' h3 h2
      exact ⟨h0, by simp only [eM, eU]; exact ⟨by linarith, h2⟩, Or.inr ⟨by linarith, h5⟩⟩
    · simp only [eL, eM] at h1 h2
      rcases hs with h | h <;> linarith
    · exact absurd h (not_le.2 hX)
    · show τ = 0 ∧ (s ≤ lowerLevel ρ ∨ upperLevel ρ ≤ s) ↔ τ = 0 ∧ (s ≤ 0 ∨ 1 ≤ s)
      rw [eL, eU]
      refine and_congr_right fun _ => ⟨fun h => h.imp_left fun h' => ?_,
        fun h => h.imp_left fun h' => by linarith⟩
      exact hs.resolve_right fun h'' => by linarith

theorem firstMap_mem_graphWall_iff {p : ℝ × ℝ × ℝ} (hp : p ∈ box) (hA : p ∉ firstArc)
    (hpos : 0 < (ellipseChartFun p).1) (i : Fin 3) :
    firstMap p ∈ graphWall i ↔ p ∈ boxWall i := by
  by_cases ht : p ∈ diamondTube
  · obtain ⟨hr, hω, htm, hN, hN1⟩ := tube_coords hp ht hA
    obtain ⟨u, v, φ⟩ := p
    obtain ⟨hu, hv, hφ0, hφ1⟩ := hp
    simp only at hr hω htm hN hN1 hu hv hφ0
    obtain ⟨w0, w1, w2⟩ := tentPoint_mem_graphWall_iff hr hω htm
    have hsum : 0 < |ellipseSize u φ - 1| + v := by linarith [hr.1]
    have hsq := ellipseSize_sq u φ
    have hN0 : 3 / 4 * ellipseSize u φ ≠ 0 := by linarith
    rw [firstMap, if_pos ht]
    fin_cases i
    · refine w0.trans ?_
      rw [div_eq_one_iff_eq hN0]
      show φ = 3 / 4 * ellipseSize u φ ↔ u = 0
      constructor <;> intro h
      · nlinarith
      · rw [h, zero_pow two_ne_zero, zero_add,
          sq_eq_sq₀ (ellipseSize_nonneg _ _) (by positivity)] at hsq
        rw [h, hsq]; ring
    · refine w1.trans ?_
      rw [abs_div, abs_of_pos hsum, div_eq_one_iff_eq hsum.ne']
      show |ellipseSize u φ - 1| = |ellipseSize u φ - 1| + v ↔ v = 0
      constructor <;> intro h <;> linarith
    · refine w2.trans ?_
      rw [div_eq_zero_iff, or_iff_left hN0]
      show φ = 0 ↔ φ = 0 ∨ φ = 1
      refine ⟨Or.inl, fun h => h.resolve_right fun h1 => ?_⟩
      have := (abs_le.1 (le_ellipseSize (u := u) (φ := φ)).2).2
      linarith
  · have h : 1 / 20 ≤ |ellipseSize p.1 p.2.2 - 1| + p.2.1 := (not_le.1 ht).le
    have hpos' := (firstMap_pos_iff hp hA).2 hpos
    rw [firstMap, if_neg ht] at hpos' ⊢
    have hp' := pushed_mem hp h
    obtain ⟨-, -, hzero⟩ := pushDown_spec (tubeProfile_mem p.1 p.2.2) (tubeProfile_le hp h)
    obtain ⟨u, v, φ⟩ := p
    simp only at hp' hzero h
    set g := tubeProfile u φ with hg
    set q := ellipseChartFun (u, pushDown g v, φ) with hq
    have hw := ellipseChartFun_mem_uprightWall_iff hp'
    have hqτ : (0 : ℝ) ≤ q.2.2 := ellipseChartFun_mem hp'
    obtain ⟨hle, -, hG⟩ := pushUp_spec (tentProfile_mem q.1 q.2.1) hqτ
    have hout : outerMap (u, v, φ) = (q.1, q.2.1, pushUp (tentProfile q.1 q.2.1) q.2.2) := rfl
    rw [hout] at hpos' ⊢
    simp only at hpos'
    obtain ⟨hu, hv, hφ⟩ := hp
    have hX : v = 0 → 1 ≤ |bandAcross q.1| := fun hv0 => by
      subst hv0
      have hg0 : g = 0 := by rw [hg, tubeProfile, max_eq_left (by linarith)]
      rw [hq, hg0, pushDown_zero, ellipseChartFun_side hu hφ]
      show 1 ≤ |20 * (_ - 1 / 3)|
      rcases le_or_gt u (6 / 5) with h65 | h65
      · rw [ellipseLevelHalf, if_pos h65, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 20),
          show ellipseSize u φ - 2 / 3 - 1 / 3 = ellipseSize u φ - 1 by ring]
        linarith
      · have h1 := strictMonoOn_ellipseLevelHalf hφ (show (0 : ℝ) ≤ 6 / 5 by norm_num)
          (show (0 : ℝ) ≤ u from hu) h65
        have h2 : ellipseLevelHalf φ (6 / 5) = ellipseSize (6 / 5) φ - 2 / 3 := by
          rw [ellipseLevelHalf, if_pos le_rfl]
        have h3 := (le_abs_self (6 / 5 : ℝ)).trans (le_ellipseSize (u := 6 / 5) (φ := φ)).1
        exact le_abs.2 (Or.inl (by linarith))
    by_cases hG0 : tentProfile q.1 q.2.1 = 0
    · rw [hG0, pushUp_zero]
      obtain ⟨e0, e1, e2⟩ := graphWall_iff_uprightWall hpos' hG0
      simp only [Prod.mk.eta]
      fin_cases i
      · exact e0.trans (hw 0)
      · refine e1.trans ⟨fun ⟨h1, h2⟩ => ?_, fun hv0 => ?_⟩
        · have hv' : pushDown g v = 0 := (hw 1).1 h1
          have hvg := hzero.1 hv'
          by_contra hne
          have hgpos : 0 < g := hvg ▸ lt_of_le_of_ne hv (Ne.symm hne)
          have hN : |ellipseSize u φ - 1| < 1 / 20 := by
            by_contra hc
            rw [hg, tubeProfile, max_eq_left (by linarith [not_lt.1 hc])] at hgpos
            exact lt_irrefl _ hgpos
          obtain ⟨hN0, hN1⟩ := abs_lt.1 hN
          have huN := (abs_le.1 (le_ellipseSize (u := u) (φ := φ)).1).2
          rw [hq, hv', ellipseChartFun_side hu hφ, ellipseLevelHalf, if_pos (by linarith)] at h2
          simp only [bandAcross, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 20)] at h2
          rw [show ellipseSize u φ - 2 / 3 - 1 / 3 = ellipseSize u φ - 1 by ring] at h2
          linarith
        · refine ⟨(hw 1).2 ?_, hX hv0⟩
          show pushDown g v = 0
          have : g = 0 := le_antisymm (by
            have := tubeProfile_le (p := (u, v, φ)) ⟨hu, hv, hφ⟩ h
            rw [show v = 0 from hv0] at this; exact this) (tubeProfile_mem u φ).1
          rw [show v = 0 from hv0, this, pushDown_zero]
      · exact e2.trans (hw 2)
    · have hGpos : 0 < tentProfile q.1 q.2.1 :=
        lt_of_le_of_ne (tentProfile_mem _ _).1 (Ne.symm hG0)
      have hb : |bandAcross q.1| < 1 := by
        by_contra hc
        exact hG0 (by rw [tentProfile, max_eq_left (by linarith [not_lt.1 hc])]; ring)
      have hT : 0 < q.2.1 ∧ q.2.1 < bandHeight q.1 := by
        by_contra hc
        refine hG0 ?_
        rw [tentProfile, max_eq_left (b := 1 / 2 - _) ?_, mul_zero, mul_zero]
        rw [sub_nonpos, le_abs]
        rw [not_and_or, not_lt, not_lt] at hc
        rcases hc with hc | hc
        · exact Or.inr (by linarith [div_nonpos_of_nonpos_of_nonneg hc (bandHeight_pos q.1).le])
        · exact Or.inl (by linarith [(one_le_div (bandHeight_pos q.1)).2 hc])
      have hb' := bandHeight_of_abs_le hb.le
      obtain ⟨hb0, hb1⟩ := abs_lt.1 hb
      simp only [bandAcross] at hb0 hb1
      fin_cases i
      · refine ⟨fun h0 => absurd (h0 : _ ∧ _).1 (by linarith), fun h0 => ?_⟩
        obtain ⟨-, -, h1⟩ := (hw 0).2 h0
        linarith
      · exact ⟨fun h0 => absurd (h0 : _ ∧ _).1 (by linarith),
          fun h0 => absurd (hX h0) (not_le.2 hb)⟩
      · refine ⟨fun h0 => absurd (h0 : _ ∧ _).1 (by linarith), fun h0 => ?_⟩
        obtain ⟨-, h1⟩ := (hw 2).2 h0
        rcases h1 with h1 | h1 <;> linarith

end Canon.SeifertHandle

end
