/-
The cut standard surface without its ovals is path connected.
-/
import Canon.Lemmas.Surface.PairedCurves.Standard
import Canon.Lemmas.Surface.StandardCut

/-!
# The cut standard surface without its ovals

The ovals over the holes of the standard surface lie over the segments `x = cₖ`, `y > 0` of the
holed disc, and the holed disc cut at `x = level` stays connected without these segments.  So the
ovals do not separate the part `x ≤ level` of the surface.

## Main results

* `Surface.mem_range_ovalPoint`: the points of the surface over such a segment form the oval.
* `Surface.isPathConnected_carrier_diff_ovals`: the cut surface without the ovals.
-/

open Set Real

noncomputable section

namespace Surface

variable {g : ℕ}

/-- A point of the standard surface with abscissa `cₖ` and positive ordinate is on the oval. -/
theorem mem_range_ovalPoint (k : Fin g) {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ standard g)
    (h0 : q 0 = holeCentre g k) (h1 : 0 < q 1) : q ∈ range (ovalPoint k) := by
  have hp : 0 ≤ StandardModel.profile g (q 0) (q 1) :=
    (sq_nonneg (q 2)).trans_eq (show q 2 ^ 2 = StandardModel.profile g (q 0) (q 1) from hq)
  obtain ⟨hd, hh⟩ := StandardModel.profile_nonneg_iff.1 hp
  have hr := holeRadius_pos k
  have hlt := holeRadius_lt_ovalTop k
  have hT : ovalTop k ^ 2 = 1 - holeCentre g k ^ 2 :=
    Real.sq_sqrt (by linarith [holeCentre_sq_lt_one k])
  have hhk : 0 ≤ (q 0 - holeCentre g k) ^ 2 + q 1 ^ 2 - holeRadius g ^ 2 := hh k
  rw [h0] at hd hhk
  have hbot : holeRadius g ≤ q 1 := by
    by_contra! h
    nlinarith
  have htop : q 1 ≤ ovalTop k := by
    by_contra! h
    nlinarith
  set a := (2 * q 1 - ovalTop k - holeRadius g) / (ovalTop k - holeRadius g) with ha
  have hden : 0 < ovalTop k - holeRadius g := by linarith
  have ha1 : -1 ≤ a := by rw [ha, le_div_iff₀ hden]; linarith
  have ha2 : a ≤ 1 := by rw [ha, div_le_iff₀ hden]; linarith
  have hY : ovalY k a = q 1 := by
    have : (ovalTop k - holeRadius g) * a = 2 * q 1 - ovalTop k - holeRadius g := by
      rw [ha]
      field_simp
    unfold ovalY
    linarith
  obtain ⟨s, hs, hs2⟩ : ∃ s : ℝ, s ^ 2 = 1 ∧ |q 2| * s = q 2 := by
    rcases le_total 0 (q 2) with h | h
    · exact ⟨1, by norm_num, by rw [abs_of_nonneg h, mul_one]⟩
    · exact ⟨-1, by norm_num, by rw [abs_of_nonpos h]; ring⟩
  have hb : √(1 - a ^ 2) ^ 2 = 1 - a ^ 2 := Real.sq_sqrt (by nlinarith)
  refine ⟨⟨(⟨a, s * √(1 - a ^ 2)⟩ : ℂ), mem_sphere_zero_iff_norm.2 ?_⟩, ?_⟩
  · rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_mk]
    linear_combination (√(1 - a ^ 2)) ^ 2 * hs + hb
  have hF := ovalFactor_pos k ha1
  set v := (ovalTop k - holeRadius g) / 2 * √(1 - a ^ 2) * √(ovalFactor k a) with hv
  have hv0 : 0 ≤ v := by positivity
  have hmem := ovalPoint_mem k ⟨(⟨a, s * √(1 - a ^ 2)⟩ : ℂ), mem_sphere_zero_iff_norm.2 (by
    rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_mk]
    linear_combination (√(1 - a ^ 2)) ^ 2 * hs + hb)⟩
  have hz : ((ovalTop k - holeRadius g) / 2 * (s * √(1 - a ^ 2)) * √(ovalFactor k a)) ^ 2 =
      StandardModel.profile g (holeCentre g k) (ovalY k a) := hmem
  rw [hY, ← h0, ← (show q 2 ^ 2 = StandardModel.profile g (q 0) (q 1) from hq)] at hz
  have hvq : v = |q 2| := by
    rw [← abs_of_nonneg hv0, ← sq_eq_sq_iff_abs_eq_abs, ← hz, hv]
    linear_combination (-((ovalTop k - holeRadius g) / 2 * √(1 - a ^ 2) * √(ovalFactor k a)) ^ 2) * hs
  ext i
  fin_cases i
  · exact h0.symm
  · exact hY
  · show (ovalTop k - holeRadius g) / 2 * (s * √(1 - a ^ 2)) * √(ovalFactor k a) = q 2
    rw [← hs2, ← hvq, hv]
    ring

/-- The cut holed disc without the segments over which the ovals lie. -/
def ovalFreeDisc (g : ℕ) : Set ℂ :=
  {w | 0 ≤ 1 - w.re ^ 2 - w.im ^ 2 ∧ (∀ i, 0 ≤ StandardModel.hole g i w.re w.im) ∧
    w.re ≤ StandardCut.level g ∧ ∀ k, w.re = holeCentre g k → w.im ≤ 0}

/-- Two parameters are joined in a set that holds the image of the interval between them. -/
theorem joinedIn_of_interval {X : Type*} [TopologicalSpace X] {S : Set X} {f : ℝ → X}
    (hf : Continuous f) {a b : ℝ} (h : ∀ t ∈ uIcc a b, f t ∈ S) : JoinedIn S (f a) (f b) :=
  (((convex_uIcc a b).isPathConnected ⟨a, left_mem_uIcc⟩).image hf).joinedIn _
    (mem_image_of_mem f left_mem_uIcc) _ (mem_image_of_mem f right_mem_uIcc) |>.mono
    (image_subset_iff.2 h)

/-- The cut holed disc without the segments is path connected. -/
theorem isPathConnected_ovalFreeDisc (g : ℕ) : IsPathConnected (ovalFreeDisc g) := by
  let bot : ℝ → ℂ := fun x => Complex.equivRealProdCLM.symm (x, -√(1 - x ^ 2))
  let top : ℝ → ℂ := fun x => Complex.equivRealProdCLM.symm (x, √(1 - x ^ 2))
  let vert : ℝ → ℝ → ℂ := fun x t => Complex.equivRealProdCLM.symm (x, t)
  have hbot : Continuous bot := by fun_prop
  have htop : Continuous top := by fun_prop
  have hvert : ∀ x, Continuous (vert x) := fun x => by fun_prop
  have hsq : ∀ {x : ℝ}, -1 ≤ x → x ≤ 1 → √(1 - x ^ 2) ^ 2 = 1 - x ^ 2 := fun h h' =>
    Real.sq_sqrt (by nlinarith)
  have hl1 := StandardCut.level_lt_one g
  -- the holes are passed on the outer circle
  have hcirc : ∀ {x y : ℝ}, x ^ 2 + y ^ 2 = 1 → ∀ i, 0 ≤ StandardModel.hole g i x y :=
    fun h i => by
      by_contra! hn
      have := StandardModel.disc_pos_of_hole_nonpos hn.le
      linarith
  have hbotmem : ∀ {x : ℝ}, -1 ≤ x → x ≤ StandardCut.level g → bot x ∈ ovalFreeDisc g :=
    fun {x} h h' => by
      have hs := hsq h (h'.trans hl1.le)
      exact ⟨by simp [bot, hs], fun i =>
        hcirc (x := x) (y := -√(1 - x ^ 2)) (by rw [neg_sq, hs]; ring) i, h', fun k _ => by
        simp [bot, Real.sqrt_nonneg]⟩
  have h0 : (-1 : ℂ) = bot (-1) := by
    apply Complex.ext <;> simp [bot]
  refine ⟨bot (-1), hbotmem le_rfl (by linarith [StandardCut.level_pos g]), fun {w} hw => ?_⟩
  refine JoinedIn.symm ?_
  obtain ⟨hd, hh, hlev, hslit⟩ := hw
  obtain ⟨x, y⟩ := w
  simp only at hd hh hlev hslit
  have hx : -1 ≤ x ∧ x ≤ 1 :=
    abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg y]))
  have hdown : ∀ {x : ℝ}, -1 ≤ x → x ≤ StandardCut.level g →
      JoinedIn (ovalFreeDisc g) (bot x) (bot (-1)) := fun {x} h h' =>
    joinedIn_of_interval hbot fun t ht => by
      rw [uIcc_of_ge h] at ht
      exact hbotmem ht.1 (ht.2.trans h')
  have hye : |y| ≤ √(1 - x ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  have hy := abs_le.1 hye
  have hseg : ∀ t, -√(1 - x ^ 2) ≤ t → t ≤ √(1 - x ^ 2) → 0 ≤ 1 - x ^ 2 - t ^ 2 := fun t h h' => by
    have := hsq hx.1 hx.2
    nlinarith [sq_le_sq.2 (show |t| ≤ |√(1 - x ^ 2)| by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact abs_le.2 ⟨h, h'⟩)]
  rcases le_or_gt y 0 with hy0 | hy0
  · refine JoinedIn.trans (y := bot x) ?_ (hdown hx.1 hlev)
    refine joinedIn_of_interval (hvert x) (a := y) (b := -√(1 - x ^ 2)) fun t ht => ?_
    rw [uIcc_of_ge hy.1] at ht
    refine ⟨hseg t ht.1 (by linarith [ht.2, hy.2]), fun i => (hh i).trans ?_, hlev,
      fun k _ => ht.2.trans hy0⟩
    show _ ≤ StandardModel.hole g i x t
    unfold StandardModel.hole
    nlinarith [ht.2]
  · have hne : ∀ k, x ≠ holeCentre g k := fun k h => absurd (hslit k h) (not_le.2 hy0)
    have hup : JoinedIn (ovalFreeDisc g) (vert x y) (top x) :=
      joinedIn_of_interval (hvert x) (b := √(1 - x ^ 2)) fun t ht => by
        rw [uIcc_of_le hy.2] at ht
        refine ⟨hseg t (by linarith [ht.1, hy.1]) ht.2, fun i => (hh i).trans ?_, hlev,
          fun k h => absurd h (hne k)⟩
        show _ ≤ StandardModel.hole g i x t
        unfold StandardModel.hole
        nlinarith [ht.1]
    refine hup.trans ?_
    -- an abscissa beside all holes, joined along the outer circle
    obtain ⟨x', hx', hfar, hside⟩ : ∃ x', (-1 ≤ x' ∧ x' ≤ StandardCut.level g) ∧
        (∀ k, holeRadius g ≤ |x' - holeCentre g k|) ∧
        ∀ k, holeCentre g k ∉ uIcc x x' := by
      by_cases hnear : ∃ i, |x - holeCentre g i| < holeRadius g
      · obtain ⟨i, hi⟩ := hnear
        have hr := holeRadius_pos i
        have hlow : -1 < holeCentre g i - holeRadius g :=
          StandardModel.neg_one_lt_centre_sub_radius i
        have hhigh : holeCentre g i + holeRadius g < StandardCut.level g :=
          StandardCut.centre_add_radius_lt_level i
        obtain ⟨hi1, hi2⟩ := abs_lt.1 hi
        have hother : ∀ k, k ≠ i → ∀ t, |t - holeCentre g i| ≤ holeRadius g →
            holeRadius g < |t - holeCentre g k| := fun k hk t ht => by
          have h : 3 * holeRadius g < |holeCentre g i - holeCentre g k| :=
            StandardModel.three_radius_lt_abs_centre_sub hk.symm
          have := abs_sub_le (holeCentre g i) t (holeCentre g k)
          rw [abs_sub_comm (holeCentre g i) t] at this
          linarith
        rcases lt_or_gt_of_ne (hne i) with h | h
        · refine ⟨holeCentre g i - holeRadius g, ⟨hlow.le, by linarith⟩, fun k => ?_, fun k hk => ?_⟩
          · rcases eq_or_ne k i with rfl | hki
            · rw [abs_of_nonpos (by linarith)]; linarith
            · exact (hother k hki _ (by simp [abs_of_nonneg hr.le])).le
          · rw [uIcc_of_ge (by linarith)] at hk
            rcases eq_or_ne k i with rfl | hki
            · linarith [hk.2]
            · have := hother k hki (holeCentre g k)
                (abs_le.2 ⟨by linarith [hk.1], by linarith [hk.2]⟩)
              simp only [sub_self, abs_zero] at this
              linarith
        · refine ⟨holeCentre g i + holeRadius g, ⟨by linarith, hhigh.le⟩, fun k => ?_, fun k hk => ?_⟩
          · rcases eq_or_ne k i with rfl | hki
            · rw [abs_of_nonneg (by linarith)]; linarith
            · exact (hother k hki _ (by simp [abs_of_nonneg hr.le])).le
          · rw [uIcc_of_le (by linarith)] at hk
            rcases eq_or_ne k i with rfl | hki
            · linarith [hk.1]
            · have := hother k hki (holeCentre g k)
                (abs_le.2 ⟨by linarith [hk.1], by linarith [hk.2]⟩)
              simp only [sub_self, abs_zero] at this
              linarith
      · push Not at hnear
        exact ⟨x, ⟨hx.1, hlev⟩, hnear, fun k hk => hne k (by rw [uIcc_self] at hk; exact hk.symm)⟩
    have hx'1 : x' ≤ 1 := hx'.2.trans hl1.le
    have halong : JoinedIn (ovalFreeDisc g) (top x) (top x') :=
      joinedIn_of_interval htop fun t ht => by
        have h1 : -1 ≤ t := (le_min hx.1 hx'.1).trans ht.1
        have h2 : t ≤ StandardCut.level g := ht.2.trans (max_le hlev hx'.2)
        have hs := hsq h1 (h2.trans hl1.le)
        exact ⟨by simp [top, hs], fun i =>
          hcirc (x := t) (y := √(1 - t ^ 2)) (by rw [hs]; ring) i, h2,
          fun k h => absurd (h ▸ ht) (hside k)⟩
    refine halong.trans (JoinedIn.trans (y := bot x') ?_ (hdown hx'.1 hx'.2))
    refine joinedIn_of_interval (hvert x') (a := √(1 - x' ^ 2)) fun t ht => ?_
    rw [uIcc_of_ge (by linarith [Real.sqrt_nonneg (1 - x' ^ 2)])] at ht
    refine ⟨?_, fun i => ?_, hx'.2, fun k h => ?_⟩
    · have := hsq hx'.1 hx'1
      show 0 ≤ 1 - x' ^ 2 - t ^ 2
      nlinarith [sq_le_sq.2 (show |t| ≤ |√(1 - x' ^ 2)| by
        rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact abs_le.2 ⟨ht.1, ht.2⟩)]
    · show 0 ≤ (x' - holeCentre g i) ^ 2 + t ^ 2 - holeRadius g ^ 2
      have := pow_le_pow_left₀ (holeRadius_pos i).le (hfar i) 2
      rw [sq_abs] at this
      nlinarith
    · have h' : x' = holeCentre g k := h
      have := hfar k
      rw [h', sub_self, abs_zero] at this
      linarith [holeRadius_pos k]

/-- **The ovals do not separate the cut standard surface.** -/
theorem isPathConnected_carrier_diff_ovals (g : ℕ) :
    IsPathConnected (StandardCut.carrier g \ ⋃ k : Fin g, range (ovalPoint k)) := by
  have himg : ∀ s : ℝ, s ^ 2 = 1 →
      MapsTo (StandardModel.sheet g s) (ovalFreeDisc g)
        (StandardCut.carrier g \ ⋃ k : Fin g, range (ovalPoint k)) := by
    rintro s hs w ⟨hd, hh, hl, hslit⟩
    refine ⟨⟨StandardModel.sheet_mem_carrier hs
      (StandardModel.profile_nonneg_iff.2 ⟨hd, hh⟩), hl⟩, ?_⟩
    simp only [mem_iUnion, mem_range, not_exists]
    intro k z h
    have h0 : holeCentre g k = w.re := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) h
    have h1 : ovalY k (z : ℂ).re = w.im :=
      congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 1) h
    have := hslit k h0.symm
    have hz : -1 ≤ (z : ℂ).re := by
      nlinarith [circle_re_sq_add_im_sq z, sq_nonneg (z : ℂ).im]
    have hy : holeRadius g ≤ ovalY k (z : ℂ).re := by
      unfold ovalY
      nlinarith [mul_nonneg (sub_nonneg.2 (holeRadius_lt_ovalTop k).le)
        (show (0 : ℝ) ≤ 1 + (z : ℂ).re by linarith)]
    linarith [holeRadius_pos k]
  have hp : (-1 : ℂ) ∈ ovalFreeDisc g := by
    refine ⟨by simp, fun i => ?_, by simp; linarith [StandardCut.level_pos g], by simp⟩
    by_contra! hn
    have := StandardModel.disc_pos_of_hole_nonpos hn.le
    simp at this
  have heq : StandardCut.carrier g \ ⋃ k : Fin g, range (ovalPoint k) =
      StandardModel.sheet g 1 '' ovalFreeDisc g ∪ StandardModel.sheet g (-1) '' ovalFreeDisc g := by
    refine Subset.antisymm ?_ (union_subset (himg 1 (by norm_num)).image_subset
      (himg (-1) (by norm_num)).image_subset)
    rintro q ⟨⟨hq, hl⟩, hn⟩
    have hqp : q 2 ^ 2 = StandardModel.profile g (q 0) (q 1) := hq
    obtain ⟨hd, hh⟩ := StandardModel.profile_nonneg_iff.1 ((sq_nonneg (q 2)).trans_eq hqp)
    have hw : (⟨q 0, q 1⟩ : ℂ) ∈ ovalFreeDisc g := ⟨hd, hh, hl, fun k hk => by
      by_contra! hpos
      exact hn (mem_iUnion.2 ⟨k, mem_range_ovalPoint k hq hk hpos⟩)⟩
    have hext : ∀ s : ℝ, s * √(StandardModel.profile g (q 0) (q 1)) = q 2 →
        StandardModel.sheet g s ⟨q 0, q 1⟩ = q := fun s h => by
      ext i
      fin_cases i
      · rfl
      · rfl
      · exact h
    rw [← hqp, Real.sqrt_sq_eq_abs] at hext
    rcases le_total 0 (q 2) with h | h
    · exact Or.inl ⟨_, hw, hext 1 (by rw [abs_of_nonneg h, one_mul])⟩
    · exact Or.inr ⟨_, hw, hext (-1) (by rw [abs_of_nonpos h]; ring)⟩
  rw [heq]
  refine ((isPathConnected_ovalFreeDisc g).image (StandardModel.continuous_sheet g 1)).union
    ((isPathConnected_ovalFreeDisc g).image (StandardModel.continuous_sheet g (-1)))
    ⟨StandardModel.sheet g 1 (-1), mem_image_of_mem _ hp, -1, hp, ?_⟩
  have hz : StandardModel.profile g (-1) 0 = 0 :=
    StandardModel.profile_eq_zero_iff.2 (Or.inl (by norm_num))
  ext i
  fin_cases i <;> simp [StandardModel.sheet, hz]

end Surface
