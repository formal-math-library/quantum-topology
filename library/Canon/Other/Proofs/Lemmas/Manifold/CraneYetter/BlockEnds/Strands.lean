import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockEnds.Star
import Canon.Other.Proofs.Lemmas.Topology.Plane.RadialHomeomorph

/-!
# The strands below the cone of a finger

Below the cone the tubes of the legs are bundles of lines in levels, with cross sections that are
linear images of discs. Inside the discs of the strands they are slid to the places of the strands,
their radius is set and their cross sections are turned, keeping the circles round the places.

## Main definitions

* `Canon.CraneYetter.endFlare`: the radius of an upright strand after the waypoint at its end.

## Main results

* `Canon.CraneYetter.exists_strandsHomeomorph`: the strands;
* `Canon.CraneYetter.exists_fingerEnd`: **the end of an upward finger**.
-/

open Set Metric Real
open scoped Topology

noncomputable section

namespace Canon.CraneYetter

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The radius of a strand at a level: `1` down to the level `3`, from `4` on that of a tube of
radius `c` of the waypoint. -/
def endFlare (c l : ℝ) : ℝ := 1 + (2 * c - 1) * max 0 (min 1 (l - 3))

/-- Next to the cones the strands have their full width. -/
theorem endFlare_of_le {c l : ℝ} (h : l ≤ 3) : endFlare c l = 1 := by
  rw [endFlare, max_eq_left ((min_le_right _ _).trans (by linarith)), mul_zero, add_zero]

/-- Away from the cones the strands have twice the slope of the tubes as their width. -/
theorem endFlare_of_ge {c l : ℝ} (h : 4 ≤ l) : endFlare c l = 2 * c := by
  rw [endFlare, min_eq_left (by linarith), max_eq_right zero_le_one]
  ring

/-- The width of a strand is positive and at most one. -/
theorem endFlare_mem {c : ℝ} (hc : c ∈ Ioc (0 : ℝ) (1 / 2)) (l : ℝ) :
    endFlare c l ∈ Ioc (0 : ℝ) 1 := by
  have h0 : 0 ≤ max 0 (min 1 (l - 3)) := le_max_left _ _
  have h1 : max 0 (min 1 (l - 3)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
  constructor <;> simp only [endFlare] <;> nlinarith [hc.1, hc.2]

/-- The width of a strand is continuous. -/
theorem continuous_endFlare (c : ℝ) : Continuous (endFlare c) := by
  unfold endFlare
  fun_prop

/-- The images of `1` and `i` under a cross section. -/
private def sectionColumn (m : Fin 4) (q : ℝ) : ℂ × ℂ :=
  (sectionMap m q 1, sectionMap m q Complex.I)

private def columnCross (p : ℂ × ℂ) : ℝ := p.1.re * p.2.im - p.1.im * p.2.re

/-- The inverse of a cross section. -/
private def sectionInverse (m : Fin 4) (q : ℝ) (η : ℂ) : ℂ :=
  let p := sectionColumn m q
  ⟨(η.re * p.2.im - η.im * p.2.re) / columnCross p,
    (p.1.re * η.im - p.1.im * η.re) / columnCross p⟩

private theorem sectionMap_eq (m : Fin 4) (q : ℝ) (v : ℂ) :
    sectionMap m q v = v.re • (sectionColumn m q).1 + v.im • (sectionColumn m q).2 := by
  by_cases hm : m < 2 <;>
    refine Complex.ext ?_ ?_ <;>
    simp [sectionColumn, sectionMap, meetMap, strandMap, hm] <;> ring

/-- The cross sections stay regular. -/
private theorem columnCross_ne_zero (m : Fin 4) {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    columnCross (sectionColumn m q) ≠ 0 := by
  obtain ⟨h0, h1⟩ := hq
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hl : 17 / 10 ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  have hu : √3 ≤ 7 / 4 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have a := mul_nonneg h0 (sub_nonneg.2 h1)
  fin_cases m <;>
    simp [columnCross, sectionColumn, sectionMap, meetMap, meetColumns, strandMap, tubeRadius]
  all_goals
    have p2 := mul_le_mul_of_nonneg_right hl (sq_nonneg (1 - q))
    have pq := mul_le_mul_of_nonneg_right hl a
    have pq' := mul_le_mul_of_nonneg_right hu a
    have d := sq_nonneg (1 - q - q)
    have d1 := sq_nonneg (1 - q)
  · exact ne_of_gt (by nlinarith)
  · exact ne_of_gt (by nlinarith)
  · exact ⟨ne_of_gt (by linarith), ne_of_gt (by nlinarith)⟩
  · exact ne_of_lt (by nlinarith)

private theorem sectionMap_inverse (m : Fin 4) {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (η : ℂ) :
    sectionMap m q (sectionInverse m q η) = η := by
  have h := columnCross_ne_zero m hq
  refine Complex.ext ?_ ?_ <;>
    simp only [sectionMap_eq, sectionInverse, columnCross, Complex.add_re, Complex.add_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul] at h ⊢ <;>
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff h] <;> ring

private theorem inverse_sectionMap (m : Fin 4) {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (v : ℂ) :
    sectionInverse m q (sectionMap m q v) = v := by
  have h := columnCross_ne_zero m hq
  refine Complex.ext ?_ ?_ <;>
    simp only [sectionMap_eq, sectionInverse, columnCross, Complex.add_re, Complex.add_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul] at h ⊢ <;>
    rw [div_eq_iff h] <;> ring

private theorem sectionMap_smul (m : Fin 4) (q r : ℝ) (v : ℂ) :
    sectionMap m q (r • v) = r • sectionMap m q v := by
  simp only [sectionMap_eq, Complex.smul_re, Complex.smul_im, smul_eq_mul, smul_add, smul_smul]

private theorem sectionInverse_smul (m : Fin 4) (q r : ℝ) (η : ℂ) :
    sectionInverse m q (r • η) = r • sectionInverse m q η := by
  refine Complex.ext ?_ ?_ <;> simp [sectionInverse] <;> ring

private theorem continuous_sectionInverse (m : Fin 4) {X : Type*} [TopologicalSpace X] {q : X → ℝ}
    {η : X → ℂ} (hq : Continuous q) (hη : Continuous η) (hmem : ∀ x, q x ∈ Icc (0 : ℝ) 1) :
    Continuous fun x => sectionInverse m (q x) (η x) := by
  have hcol : ∀ v : ℂ, Continuous fun x => sectionMap m (q x) v := fun v => by
    unfold sectionMap; fun_prop
  have h1 := hcol 1
  have h2 := hcol Complex.I
  have e : (fun x => sectionInverse m (q x) (η x)) = fun x => Complex.equivRealProdCLM.symm
      (((η x).re * (sectionMap m (q x) Complex.I).im - (η x).im *
          (sectionMap m (q x) Complex.I).re) /
          columnCross (sectionColumn m (q x)),
        ((sectionMap m (q x) 1).re * (η x).im - (sectionMap m (q x) 1).im * (η x).re) /
          columnCross (sectionColumn m (q x))) := rfl
  rw [e]
  have hD : Continuous fun x => columnCross (sectionColumn m (q x)) := by
    simp only [columnCross, sectionColumn]; fun_prop
  exact Complex.equivRealProdCLM.symm.continuous.comp
    ((Continuous.div (by fun_prop) hD fun x => columnCross_ne_zero m (hmem x)).prodMk
      (Continuous.div (by fun_prop) hD fun x => columnCross_ne_zero m (hmem x)))

/-- The share in which the strands are changed at a level. -/
private def strandShare (l : ℝ) : ℝ := max 0 (min 1 ((l - 3 / 4) * (16 / 3)))

/-- The share at a distance from the place of a strand, `1` within `a` of it. -/
private def discShare (a r : ℝ) : ℝ :=
  max 0 (min 1 ((7 / 5 * tubeRadius - r) / (7 / 5 * tubeRadius - a)))

private theorem share_mem (x : ℝ) : max 0 (min 1 x) ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem strandShare_of_ge {l : ℝ} (h : 15 / 16 ≤ l) : strandShare l = 1 := by
  rw [strandShare, min_eq_left (by linarith), max_eq_right zero_le_one]

private theorem strandShare_of_le {l : ℝ} (h : l ≤ 3 / 4) : strandShare l = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))

private theorem discShare_of_le {a r : ℝ} (ha : a < 7 / 5 * tubeRadius) (h : r ≤ a) :
    discShare a r = 1 := by
  rw [discShare, min_eq_left ((one_le_div (by linarith)).2 (by linarith)), max_eq_right zero_le_one]

private theorem discShare_of_ge {a r : ℝ} (ha : a < 7 / 5 * tubeRadius)
    (h : 7 / 5 * tubeRadius ≤ r) : discShare a r = 0 :=
  max_eq_left ((min_le_right _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))

variable {c : ℝ}

/-- The sliding of a tube to the place of its strand. -/
private theorem exists_strandSlide (m : Fin 4) : ∃ T : ℝ × ℂ ≃ₜ ℝ × ℂ, (∀ p, (T p).1 = p.1) ∧
    (∀ l η, 15 / 16 ≤ l → ‖η‖ ≤ tubeRadius / 2 →
      T (l, η) = (l, η - (legReach l - 1) • sideAim m)) ∧
    ∀ p : ℝ × ℂ, 7 / 5 * tubeRadius ≤ ‖p.2‖ ∨ p.1 ≤ 3 / 4 ∨ 4 ≤ p.1 → T p = p := by
  set b : ℝ → ℂ := fun l =>
    (strandShare l * (legReach (max l (15 / 16)) - 1)) • sideAim m with hb
  have hbn : ∀ l, ‖b l‖ ≤ 1 / 640 := fun l => by
    have h := legReach_mem (le_max_right l (15 / 16))
    have hs := share_mem ((l - 3 / 4) * (16 / 3))
    rw [hb, norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (show 0 ≤ strandShare l from hs.1)]
    calc strandShare l * |legReach (max l (15 / 16)) - 1| * ‖sideAim m‖
        ≤ 1 * (1 / 16) * (1 / 40) := mul_le_mul (mul_le_mul hs.2
          (abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩) (abs_nonneg _) zero_le_one)
          (norm_sideAim_le m) (norm_nonneg _) (by norm_num)
      _ = _ := by norm_num
  set t : ℝ × ℂ → ℝ × ℂ := fun p => (p.1, p.2 - discShare (tubeRadius / 2) ‖p.2‖ • b p.1) with ht
  have hlip : ∀ x y : ℝ, |discShare (tubeRadius / 2) x - discShare (tubeRadius / 2) y| ≤
      2500 / 9 * |x - y| := fun x y => by
    refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero]
    refine max_le (by positivity) ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
    rw [sub_self, abs_zero, ← sub_div, sub_sub_sub_cancel_left, abs_div, abs_sub_comm]
    refine max_le (by positivity) (le_of_eq ?_)
    rw [show 7 / 5 * tubeRadius - tubeRadius / 2 = 9 / 2500 by norm_num [tubeRadius],
      abs_of_pos (by norm_num : (0 : ℝ) < 9 / 2500)]
    ring
  have hinj : Function.Injective t := fun ⟨l, x⟩ ⟨l', y⟩ he => by
    simp only [ht, Prod.mk.injEq] at he
    obtain ⟨rfl, he⟩ := he
    refine Prod.ext rfl ?_
    have h : ‖x - y‖ ≤ 2500 / 9 * ‖x - y‖ * (1 / 640) := by
      calc ‖x - y‖ = |discShare (tubeRadius / 2) ‖x‖ - discShare (tubeRadius / 2) ‖y‖| * ‖b l‖ := by
            rw [← Real.norm_eq_abs, ← norm_smul, sub_smul]
            congr 1
            linear_combination he
        _ ≤ _ := mul_le_mul ((hlip _ _).trans (mul_le_mul_of_nonneg_left
            (abs_norm_sub_norm_le x y) (by norm_num))) (hbn l) (norm_nonneg _) (by positivity)
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith [norm_nonneg (x - y)]))
  have hc : Continuous t := by
    have : Continuous legReach := by
      unfold legReach
      exact continuous_id.sub
        ((contDiff_turnPrimitive.continuous.comp (by fun_prop)).div_const 16)
    rw [ht, hb]
    unfold strandShare discShare
    fun_prop
  obtain ⟨T, hT⟩ := exists_homeomorph_of_bounded_displacement hc hinj (C := 1) fun p => by
    simp only [ht, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero,
      sub_sub_cancel_left, norm_neg]
    refine max_le zero_le_one ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ discShare _ _ from (share_mem _).1)]
    refine (mul_le_mul (share_mem _).2 (hbn _) (norm_nonneg _) zero_le_one).trans ?_
    norm_num
  refine ⟨T, fun p => by rw [hT], fun l η hl hη => ?_, fun p hp => ?_⟩
  · rw [hT, ht]
    simp only [hb, strandShare_of_ge hl, max_eq_left hl,
      discShare_of_le (by norm_num [tubeRadius]) hη, one_smul, one_mul]
  · rcases hp with hp | hp | hp
    · simp [hT, ht, discShare_of_ge (a := tubeRadius / 2) (by norm_num [tubeRadius]) hp]
    · simp [hT, ht, hb, strandShare_of_le hp]
    · simp [hT, ht, hb, max_eq_left (show 15 / 16 ≤ p.1 by linarith),
        legReach_of_ge (show 17 / 16 ≤ p.1 by linarith)]

/-- The setting of the radius of a tube. -/
private theorem exists_strandWiden (hc : c ∈ Ioc (0 : ℝ) (1 / 10000)) (m : Fin 4) :
    ∃ W : ℝ × ℂ ≃ₜ ℝ × ℂ, (∀ p, (W p).1 = p.1) ∧
    (∀ l e, 15 / 16 ≤ l → ‖e‖ ≤ 1 →
      let η := sectionMap m (legQuarterTurn l) (legRadius c m l e • e)
      W (l, η) = (l, (tubeRadius * endFlare c l * ‖e‖ / ‖η‖) • η)) ∧
    ∀ p : ℝ × ℂ, 7 / 5 * tubeRadius ≤ ‖p.2‖ ∨ p.1 ≤ 3 / 4 ∨ 4 ≤ p.1 → W p = p := by
  have hR : ∀ l, endFlare c l ∈ Ioc (0 : ℝ) 1 := endFlare_mem ⟨hc.1, hc.2.trans (by norm_num)⟩
  set lv : ℝ → ℝ := fun l => max l (15 / 16) with hlv
  have hq : ∀ l, legQuarterTurn (lv l) ∈ Icc (0 : ℝ) 1 := fun l => legQuarterTurn_mem _
  set v : ℝ × ℂ → ℂ := fun p => sectionInverse m (legQuarterTurn (lv p.1)) p.2 with hv
  set γ : ℝ × ℂ → ℝ := fun p =>
    (‖v p‖ - c * (1 - legQuarterTurn (lv p.1)) * levelTilt m (v p)) / (c * min (lv p.1) 1) with hγ
  set g' : ℝ × ℂ → ℝ := fun p => ‖p.2‖ / (tubeRadius * endFlare c p.1) with hg'
  set g : ℝ × ℂ → ℝ := fun p => (1 - strandShare p.1) * g' p + strandShare p.1 * γ p with hg
  have hden : ∀ l, 0 < tubeRadius * endFlare c l := fun l => by
    have := (hR l).1; norm_num [tubeRadius]; positivity
  have hm0 : ∀ l, 0 < c * min (lv l) 1 := fun l =>
    mul_pos hc.1 (lt_min (lt_of_lt_of_le (by norm_num) (le_max_right _ _)) zero_lt_one)
  have hvc : Continuous v := continuous_sectionInverse m
    (smoothTransition.continuous.comp (by rw [hlv]; fun_prop)) continuous_snd fun p => hq p.1
  have hγc : Continuous γ := by
    have hqc : Continuous fun p : ℝ × ℂ => legQuarterTurn (lv p.1) :=
      smoothTransition.continuous.comp (by rw [hlv]; fun_prop)
    have hT : Continuous fun p : ℝ × ℂ => levelTilt m (v p) := by
      simp only [levelTilt_eq]; fun_prop
    rw [hγ]
    exact Continuous.div (by fun_prop) (by rw [hlv]; fun_prop) fun p => (hm0 p.1).ne'
  have hg'c : Continuous g' := by
    have := continuous_endFlare c
    rw [hg']
    exact Continuous.div (by fun_prop) (by fun_prop) fun p => (hden p.1).ne'
  have hgc : Continuous g := by
    have : Continuous strandShare := by unfold strandShare; fun_prop
    rw [hg]; fun_prop
  have hg's : ∀ l x (r : ℝ), 0 ≤ r → g' (l, r • x) = r * g' (l, x) := fun l x r hr => by
    simp only [hg', norm_smul, Real.norm_of_nonneg hr, mul_div_assoc]
  have hγs : ∀ l x (r : ℝ), 0 ≤ r → γ (l, r • x) = r * γ (l, x) := fun l x r hr => by
    simp only [hγ, hv, sectionInverse_smul, levelTilt_smul, norm_smul, Real.norm_of_nonneg hr]
    ring
  have hpos : ∀ l x, x ≠ 0 → 0 < ‖x‖ / (7 / 5 * tubeRadius) ∧
      ‖x‖ / (7 / 5 * tubeRadius) < g (l, x) ∧ ‖x‖ / (7 / 5 * tubeRadius) < g' (l, x) := by
    intro l x hx
    have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
    have h1 : ‖x‖ / (7 / 5 * tubeRadius) < g' (l, x) := by
      simp only [hg']
      exact div_lt_div_of_pos_left hn (hden l) (by
        have := (hR l).2; norm_num [tubeRadius]; linarith)
    have h2 : ‖x‖ / (7 / 5 * tubeRadius) < γ (l, x) := by
      have hA := norm_sectionMap_le m (hq l) (v (l, x))
      rw [hv, sectionMap_inverse m (hq l)] at hA
      simp only at hA
      set w := sectionInverse m (legQuarterTurn (lv l)) x
      have hT : c * (1 - legQuarterTurn (lv l)) * levelTilt m w ≤ 1 / 4 * ‖w‖ := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos hc.1, abs_of_nonneg (sub_nonneg.2 (hq l).2)]
        calc c * (1 - legQuarterTurn (lv l)) * |levelTilt m w| ≤ 1 / 10000 * 1 * (3 * ‖w‖) :=
              mul_le_mul (mul_le_mul hc.2 (by linarith [(hq l).1]) (sub_nonneg.2 (hq l).2)
                (by norm_num)) (abs_levelTilt_le m w) (abs_nonneg _) (by norm_num)
          _ ≤ _ := by linarith [norm_nonneg w]
      simp only [hγ, hv]
      rw [lt_div_iff₀ (hm0 l), div_mul_eq_mul_div, div_lt_iff₀ (by norm_num [tubeRadius])]
      have hcm : c * min (lv l) 1 ≤ 1 / 10000 :=
        (mul_le_of_le_one_right hc.1.le (min_le_right _ _)).trans hc.2
      calc ‖x‖ * (c * min (lv l) 1) ≤ ‖x‖ * (1 / 10000) :=
            mul_le_mul_of_nonneg_left hcm hn.le
        _ < (3 / 4 * (10 * ‖x‖)) * (7 / 5 * tubeRadius) := by norm_num [tubeRadius]; linarith
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by norm_num [tubeRadius])
    refine ⟨by norm_num [tubeRadius]; positivity, ?_, h1⟩
    have hs := share_mem ((l - 3 / 4) * (16 / 3))
    simp only [hg]
    rcases eq_or_lt_of_le hs.1 with h | h
    · rw [show strandShare l = 0 from h.symm]; linarith
    · have := mul_lt_mul_of_pos_left h2 (show 0 < strandShare l from h)
      have := mul_le_mul_of_nonneg_left h1.le (show 0 ≤ 1 - strandShare l from sub_nonneg.2 hs.2)
      linarith
  obtain ⟨W, hray, hin, -, hfix, -⟩ := exists_rayRescale (g := g) (g' := g')
    (N := fun p => ‖p.2‖ / (7 / 5 * tubeRadius)) hgc hg'c (by fun_prop)
    (fun l x r hr => by simp only [hg, hg's l x r hr, hγs l x r hr]; ring) hg's
    (fun l x r hr => by simp only [norm_smul, Real.norm_of_nonneg hr, mul_div_assoc]) hpos
  have h1 : ∀ p, (W p).1 = p.1 := fun p => by
    obtain ⟨r, -, h⟩ := hray p
    rw [h]
  refine ⟨W, h1, fun l e hl he => ?_, fun p hp => ?_⟩
  · intro η
    have hlvl : lv l = l := max_eq_left hl
    have hval : g (l, η) = ‖e‖ := by
      simp only [hg, strandShare_of_ge hl, hγ, hv, hlvl, η,
          inverse_sectionMap m (legQuarterTurn_mem l)]
      rw [sub_self, zero_mul, zero_add, one_mul, levelTilt_smul, norm_smul,
        Real.norm_of_nonneg (norm_legRadius_smul hc he (by linarith)).1]
      rcases eq_or_ne e 0 with rfl | he0
      · simp [show levelTilt m 0 = 0 by simp [levelTilt_eq]]
      have hL : legLevel l = 1 := smoothTransition.one_of_one_le (by linarith)
      have hk : 1 - legQuarterTurn l ∈ Icc (0 : ℝ) 1 :=
        ⟨sub_nonneg.2 (legQuarterTurn_mem l).2, by linarith [(legQuarterTurn_mem l).1]⟩
      have hd := (radius_denom (m := m) hc hk he0).2
      have hρ : legRadius c m l e * (‖e‖ - c * (1 - legQuarterTurn l) * levelTilt m e) =
          c * min l 1 * ‖e‖ := by
        simp only [legRadius, hL, sub_self, zero_mul, sub_zero, mul_one]
        exact div_mul_cancel₀ _ hd.ne'
      rw [div_eq_iff (by have := hm0 l; rw [hlvl] at this; exact this.ne')]
      linear_combination hρ
    have hkey := hin (l, η) (by rw [hval]; exact he)
    obtain ⟨r, hr, hW⟩ := hray (l, η)
    rw [hW, hval] at hkey
    rw [hW]
    rcases eq_or_ne η 0 with h0 | h0
    · simp [h0]
    refine Prod.ext rfl (congrArg (· • η) ?_)
    simp only [hg', norm_smul, Real.norm_of_nonneg hr.le, div_eq_iff (hden l).ne'] at hkey
    rw [eq_div_iff (norm_ne_zero_iff.2 h0), hkey]
    ring
  · refine hfix p ?_
    rcases hp with hp | hp | hp
    · exact .inl ((one_le_div (by norm_num [tubeRadius])).2 hp)
    · exact .inr (by simp [hg, strandShare_of_le hp])
    · refine .inr ?_
      have hq1 : legQuarterTurn (lv p.1) = 1 :=
        smoothTransition.one_of_one_le (by linarith [le_max_left p.1 (15 / 16)])
      have hn : ‖p.2‖ = 2 * tubeRadius * ‖v p‖ := by
        rw [← norm_strandMap m]
        conv_lhs => rw [← sectionMap_inverse m (hq p.1) p.2]
        simp [sectionMap, hq1, hv]
      simp only [hg, strandShare_of_ge (show 15 / 16 ≤ p.1 by linarith), hγ, hg', hq1,
        endFlare_of_ge hp, hn,
            min_eq_right (show 1 ≤ lv p.1 by linarith [le_max_left p.1 (15 / 16)])]
      have := hc.1
      norm_num [tubeRadius]
      field_simp
      ring

/-- The turn of the cross sections of a tube round the place of its strand. -/
private theorem exists_strandTurn (m : Fin 4) : ∃ P : ℝ × ℂ ≃ₜ ℝ × ℂ, (∀ p, (P p).1 = p.1) ∧
    (∀ l (v : ℂ) (r : ℝ), 15 / 16 ≤ l → 0 ≤ r →
        r * ‖sectionMap m (legQuarterTurn l) v‖ ≤ tubeRadius →
      P (l, r • sectionMap m (legQuarterTurn l) v) =
        (l, (r * ‖sectionMap m (legQuarterTurn l) v‖ / (2 * tubeRadius * ‖v‖)) • strandMap m v)) ∧
    ∀ p : ℝ × ℂ, 7 / 5 * tubeRadius ≤ ‖p.2‖ ∨ p.1 ≤ 3 / 4 ∨ 4 ≤ p.1 → P p = p := by
  set q : ℝ × ℂ → ℝ := fun p => legQuarterTurn (max p.1 (15 / 16)) with hq
  set q' : ℝ × ℂ → ℝ := fun p =>
    q p + strandShare p.1 * discShare tubeRadius ‖p.2‖ * (1 - q p) with hq'
  have hqm : ∀ p, q p ∈ Icc (0 : ℝ) 1 := fun p => legQuarterTurn_mem _
  have hs : ∀ p : ℝ × ℂ, strandShare p.1 * discShare tubeRadius ‖p.2‖ ∈ Icc (0 : ℝ) 1 := fun p =>
    ⟨mul_nonneg (share_mem _).1 (share_mem _).1,
      mul_le_one₀ (share_mem _).2 (share_mem _).1 (share_mem _).2⟩
  have hq'm : ∀ p, q' p ∈ Icc (0 : ℝ) 1 := fun p => by
    obtain ⟨h0, h1⟩ := hqm p
    obtain ⟨s0, s1⟩ := hs p
    exact ⟨add_nonneg h0 (mul_nonneg s0 (sub_nonneg.2 h1)), by
      have := mul_le_of_le_one_left (sub_nonneg.2 h1) s1
      simp only [hq'] at *; linarith⟩
  set B : ℝ × ℂ → ℂ := fun p => sectionMap m (q' p) (sectionInverse m (q p) p.2) with hB
  set f : ℝ × ℂ → ℝ × ℂ := fun p => (p.1, (‖p.2‖ / ‖B p‖) • B p) with hf
  have hB0 : ∀ p : ℝ × ℂ, p.2 ≠ 0 → B p ≠ 0 := fun p hp h => hp <| by
    have h' := inverse_sectionMap m (hq'm p) (sectionInverse m (q p) p.2)
    rw [show sectionMap m (q' p) (sectionInverse m (q p) p.2) = 0 from h] at h'
    rw [← sectionMap_inverse m (hqm p) p.2, ← h']
    simp [sectionInverse, sectionMap, meetMap, strandMap, Complex.ext_iff]
  have hnorm : ∀ p, ‖(f p).2‖ = ‖p.2‖ := fun p => by
    rcases eq_or_ne p.2 0 with h | h
    · simp [hf, h]
    · simp [hf, hB0 p h]
  have hqc : Continuous q := smoothTransition.continuous.comp (by fun_prop)
  have hBc : Continuous B := by
    have h1 := continuous_sectionInverse m hqc continuous_snd hqm
    have : Continuous q' := by
      rw [hq']; unfold strandShare discShare; fun_prop
    rw [hB]
    simp only [sectionMap, meetMap, strandMap]
    have hre : ∀ s : ℝ, Continuous fun p : ℝ × ℂ =>
        (⟨s * (2 * tubeRadius * (sectionInverse m (q p) p.2).im),
          2 * tubeRadius * (sectionInverse m (q p) p.2).re⟩ : ℂ) := fun s =>
      Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop : Continuous fun p : ℝ × ℂ =>
        (s * (2 * tubeRadius * (sectionInverse m (q p) p.2).im),
          2 * tubeRadius * (sectionInverse m (q p) p.2).re))
    have := hre (if m < 2 then -1 else 1)
    fun_prop
  have hfc : Continuous f := by
    refine continuous_fst.prodMk (continuous_iff_continuousAt.2 fun p => ?_)
    by_cases hp : p.2 = 0
    · refine Filter.Tendsto.congr' (f₁ := fun x => (f x).2)
          (Filter.Eventually.of_forall fun x => rfl) ?_
      beta_reduce
      rw [show (‖p.2‖ / ‖B p‖) • B p = 0 by simp [hp]]
      refine squeeze_zero_norm (fun x => (hnorm x).le) ?_
      simpa [hp] using (continuous_snd.norm).tendsto p
    · exact ((continuous_snd.norm.continuousAt).div hBc.norm.continuousAt
        (norm_ne_zero_iff.2 (hB0 p hp))).smul hBc.continuousAt
  have hinj : Function.Injective f := fun ⟨l, x⟩ ⟨l', y⟩ he => by
    obtain rfl : l = l' := congrArg Prod.fst he
    have hn : ‖x‖ = ‖y‖ := by rw [← hnorm (l, x), ← hnorm (l, y), he]
    refine Prod.ext rfl ?_
    rcases eq_or_ne x 0 with rfl | hx
    · exact (norm_eq_zero.1 (by rw [← hn, norm_zero])).symm
    have hy : y ≠ 0 := fun h => hx (norm_eq_zero.1 (by rw [hn, h, norm_zero]))
    have hqq : q (l, x) = q (l, y) ∧ q' (l, x) = q' (l, y) := by simp [hq, hq', hn]
    have e : (‖x‖ / ‖B (l, x)‖) • B (l, x) = (‖y‖ / ‖B (l, y)‖) • B (l, y) := congrArg Prod.snd he
    simp only [hB, ← hqq.1, ← hqq.2, ← sectionMap_smul, ← sectionInverse_smul] at e
    have e1 := congrArg (sectionInverse m (q' (l, x))) e
    rw [inverse_sectionMap m (hq'm _), inverse_sectionMap m (hq'm _)] at e1
    have e2 := congrArg (sectionMap m (q (l, x))) e1
    rw [sectionMap_inverse m (hqm _), sectionMap_inverse m (hqm _)] at e2
    set a := ‖x‖ / ‖sectionMap m (q' (l, x)) (sectionInverse m (q (l, x)) x)‖
    set b := ‖y‖ / ‖sectionMap m (q' (l, x)) (sectionInverse m (q (l, x)) y)‖
    have ha : 0 < a := div_pos (norm_pos_iff.2 hx) (norm_pos_iff.2 (hB0 (l, x) hx))
    have hb : 0 < b := div_pos (norm_pos_iff.2 hy) (norm_pos_iff.2 (by
      have := hB0 (l, y) hy
      simpa [hB, hqq.1, hqq.2] using this))
    have h := congrArg norm e2
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le, hn] at h
    rw [mul_right_cancel₀ (norm_ne_zero_iff.2 hy) h] at e2
    exact smul_right_injective ℂ hb.ne' e2
  have hfix : ∀ p : ℝ × ℂ, strandShare p.1 * discShare tubeRadius ‖p.2‖ * (1 - q p) = 0 →
      f p = p := fun p h => by
    have hBp : B p = p.2 := by
      simp only [hB, hq']
      rw [h, add_zero, sectionMap_inverse m (hqm p)]
    rcases eq_or_ne p.2 0 with h0 | h0
    · exact Prod.ext rfl (by simp [hf, h0])
    · exact Prod.ext rfl (by simp [hf, hBp, h0])
  have hout : ∀ p : ℝ × ℂ, 7 / 5 * tubeRadius ≤ ‖p.2‖ → f p = p := fun p hp => hfix p (by
    rw [discShare_of_ge (by norm_num [tubeRadius]) hp, mul_zero, zero_mul])
  obtain ⟨P, hP⟩ := exists_homeomorph_of_bounded_displacement hfc hinj
    (C := 14 / 5 * tubeRadius) fun p => by
      rcases le_or_gt (7 / 5 * tubeRadius) ‖p.2‖ with h | h
      · rw [hout p h, sub_self, norm_zero]; norm_num [tubeRadius]
      · have h1 := norm_sub_le (f p).2 p.2
        rw [hnorm] at h1
        simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, hf, sub_self, norm_zero] at h1 ⊢
        exact max_le (by norm_num [tubeRadius]) (h1.trans (by linarith))
  refine ⟨P, fun p => by rw [hP], fun l v r hl hr hle => ?_, fun p hp => ?_⟩
  · set Q := legQuarterTurn l
    have hQ := legQuarterTurn_mem l
    have hη : ‖r • sectionMap m Q v‖ = r * ‖sectionMap m Q v‖ := by
      rw [norm_smul, Real.norm_of_nonneg hr]
    have e1 : q (l, r • sectionMap m Q v) = Q := by simp [hq, max_eq_left hl, Q]
    have e2 : q' (l, r • sectionMap m Q v) = 1 := by
      simp only [hq', e1, strandShare_of_ge hl]
      rw [discShare_of_le (by norm_num [tubeRadius]) (by rw [hη]; exact hle)]
      ring
    have e3 : B (l, r • sectionMap m Q v) = r • strandMap m v := by
      simp only [hB, e1, e2]
      rw [← sectionMap_smul, inverse_sectionMap m hQ, sectionMap_smul]
      simp [sectionMap]
    rw [hP, hf]
    refine Prod.ext rfl ?_
    simp only [e3, hη, norm_smul, Real.norm_of_nonneg hr, norm_strandMap, smul_smul]
    rcases eq_or_ne r 0 with rfl | hr0
    · simp
    congr 1
    rw [div_mul_eq_mul_div, mul_comm r (2 * tubeRadius * ‖v‖), mul_div_mul_right _ _ hr0]
  · rw [hP]
    rcases hp with hp | hp | hp
    · exact hout p hp
    · exact hfix p (by rw [strandShare_of_le hp, zero_mul, zero_mul])
    · exact hfix p (by
        rw [show q p = 1 from smoothTransition.one_of_one_le
          (by linarith [le_max_left p.1 (15 / 16)]), sub_self, mul_zero])

/-- The disc of a strand. -/
private def strandDisc (m : Fin 4) : Set (ℝ × ℂ) := {q | ‖q.2 - sideAim m‖ < 7 / 5 * tubeRadius}

private theorem disjoint_strandDisc : Pairwise fun i j : Fin 4 => Disjoint (strandDisc i)
    (strandDisc j) := by
  intro i j hij
  refine disjoint_left.2 fun q hi hj => ?_
  have h : ‖sideAim i - sideAim j‖ < 14 / 5 * tubeRadius := by
    have h1 := norm_sub_le (q.2 - sideAim j) (q.2 - sideAim i)
    rw [sub_sub_sub_cancel_left] at h1
    simp only [strandDisc, mem_ofPred_eq] at hi hj
    linarith
  rw [← abs_norm, ← abs_of_pos (show (0 : ℝ) < 14 / 5 * tubeRadius by norm_num [tubeRadius]),
    ← sq_lt_sq, Complex.sq_norm, Complex.normSq_apply] at h
  revert h hij
  fin_cases i <;> fin_cases j <;> norm_num [sideAim, legAim, strandPlace, tubeRadius]

/-- **The strands.** Inside the discs of the strands, between the levels `3/4` and `4`, the lines
along the tubes are carried to the lines of upright strands; the cone is kept. -/
theorem exists_strandsHomeomorph (hc : c ∈ Ioc (0 : ℝ) (1 / 10000)) :
    ∃ S : ℝ × ℂ ≃ₜ ℝ × ℂ,
      (∀ q, (S q ∈ endCone ↔ q ∈ endCone) ∧ (S q ∈ endConeRim ↔ q ∈ endConeRim)) ∧
      (∀ m e l, ‖e‖ ≤ 1 → 15 / 16 ≤ l →
        depthPoint (S (l, levelCurve c m e l)) = legStrand m (l, (endFlare c l / 2) • e)) ∧
      ∀ q : ℝ × ℂ, q.1 ≤ 3 / 4 ∨ 4 ≤ q.1 ∨ 1 / 10 ≤ ‖q.2‖ → S q = q := by
  choose T hT1 hT hT' using exists_strandSlide
  choose W hW1 hW hW' using exists_strandWiden hc
  choose P hP1 hP hP' using exists_strandTurn
  let sh : Fin 4 → ℝ × ℂ ≃ₜ ℝ × ℂ := fun m =>
    (Homeomorph.refl ℝ).prodCongr (Homeomorph.subRight (sideAim m))
  let F : Fin 4 → ℝ × ℂ ≃ₜ ℝ × ℂ := fun m =>
    (sh m).trans (((T m).trans ((W m).trans (P m))).trans (sh m).symm)
  have happ : ∀ m q, F m q =
      ((P m (W m (T m (q.1, q.2 - sideAim m)))).1,
        (P m (W m (T m (q.1, q.2 - sideAim m)))).2 + sideAim m) := fun m q => rfl
  have hfixF : ∀ m q, (7 / 5 * tubeRadius ≤ ‖q.2 - sideAim m‖ ∨ q.1 ≤ 3 / 4 ∨ 4 ≤ q.1) →
      F m q = q := fun m q h => by
    rw [happ, hT' m (q.1, _) h, hW' m (q.1, _) h, hP' m (q.1, _) h, sub_add_cancel]
  obtain ⟨S, hS, hS'⟩ := exists_homeomorph_of_disjoint_supports F strandDisc disjoint_strandDisc
    fun m q hq => hfixF m q (.inl (not_lt.1 hq))
  -- where a point moves
  have hmove : ∀ q, S q ≠ q → ∃ m, q ∈ strandDisc m ∧ S q ∈ strandDisc m ∧ (S q).1 = q.1 ∧
      3 / 4 < q.1 := by
    intro q hq
    by_cases h : ∀ m, q ∉ strandDisc m
    · exact absurd (hS' q h) hq
    push Not at h
    obtain ⟨m, hm⟩ := h
    have e := hS m q hm
    rw [e] at hq ⊢
    refine ⟨m, hm, ?_, by rw [happ, hP1, hW1, hT1], ?_⟩
    · by_contra hout
      exact hq ((F m).injective (hfixF m _ (.inl (not_lt.1 hout))))
    · exact not_le.1 fun h => hq (hfixF m q (.inr (.inl h)))
  have hin : ∀ m (q : ℝ × ℂ), q ∈ strandDisc m → 3 / 4 < q.1 →
      (q ∈ endCone ↔ q.1 < 15 / 16) ∧ (q ∈ endConeRim ↔ q.1 = 15 / 16) := by
    intro m q hq hl
    have h1 := norm_le_norm_add_norm_sub' (q.2 - endAxis) (sideAim m - endAxis)
    rw [sub_sub_sub_cancel_right] at h1
    have h2 : ‖sideAim m - endAxis‖ ≤ 1 / 40 := by
      rw [← abs_norm, ← abs_of_pos (by norm_num : (0 : ℝ) < 1 / 40), ← sq_le_sq, Complex.sq_norm,
        Complex.normSq_apply]
      fin_cases m <;> norm_num [sideAim, legAim, strandPlace, endAxis]
    simp only [strandDisc, mem_ofPred_eq, tubeRadius] at hq
    have h3 : ‖q.2 - endAxis‖ < 9 / 400 + 2 / 125 * q.1 := by linarith
    simp only [endCone, endConeRim, mem_ofPred_eq, h3, and_true, h3.le, h3.ne, or_false]
    exact ⟨trivial, fun h => h.2.2, fun h => ⟨h.le, trivial, h⟩⟩
  refine ⟨S, fun q => ?_, fun m e l he hl => ?_, fun q hq => ?_⟩
  · by_cases h : S q = q
    · rw [h]; exact ⟨Iff.rfl, Iff.rfl⟩
    obtain ⟨m, hq, hSq, e1, hl⟩ := hmove q h
    obtain ⟨a1, a2⟩ := hin m q hq hl
    obtain ⟨b1, b2⟩ := hin m (S q) hSq (e1 ▸ hl)
    rw [a1, a2, b1, b2, e1]
    exact ⟨Iff.rfl, Iff.rfl⟩
  · set η := sectionMap m (legQuarterTurn l) (legRadius c m l e • e) with hη
    obtain ⟨hr, hv⟩ := norm_legRadius_smul (m := m) hc he (show 0 ≤ l by linarith)
    have hηn : ‖η‖ ≤ 1 / 50000 := by
      refine (norm_sectionMap_le m (legQuarterTurn_mem l) _).trans ?_
      nlinarith [min_le_right l 1, hc.1, hc.2, mul_le_mul_of_nonneg_left (min_le_right l 1) hc.1.le]
    have hb : ‖(legReach l - 1) • sideAim m + η‖ ≤ tubeRadius / 2 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs]
      have h := legReach_mem hl
      have h1 := mul_le_mul (show |legReach l - 1| ≤ 1 / 16 from
        abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩) (norm_sideAim_le m) (norm_nonneg _)
        (by norm_num)
      simp only [tubeRadius]
      linarith
    have hrel : levelCurve c m e l - sideAim m = (legReach l - 1) • sideAim m + η := by
      rw [levelCurve, ← hη, sub_smul, one_smul]; abel
    have hq : (l, levelCurve c m e l) ∈ strandDisc m := by
      show ‖levelCurve c m e l - sideAim m‖ < _
      rw [hrel]
      exact hb.trans_lt (by norm_num [tubeRadius])
    rw [hS m _ hq, happ]
    simp only [hrel]
    rw [hT m l _ hl hb, add_sub_cancel_left, hη, hW m l e hl he, ← hη]
    set R := endFlare c l
    have hR := endFlare_mem (c := c) ⟨hc.1, hc.2.trans (by norm_num)⟩ l
    have hcoef : 0 ≤ tubeRadius * R * ‖e‖ / ‖η‖ := by
      have := hR.1.le; norm_num [tubeRadius]; positivity
    have hle : tubeRadius * R * ‖e‖ / ‖η‖ * ‖η‖ ≤ tubeRadius := by
      rcases eq_or_ne ‖η‖ 0 with h0 | h0
      · rw [h0, mul_zero]; norm_num [tubeRadius]
      rw [div_mul_cancel₀ _ h0, mul_assoc]
      exact mul_le_of_le_one_right (by norm_num [tubeRadius])
        (mul_le_one₀ hR.2 (norm_nonneg _) he)
    rw [hη, hP m l _ _ hl hcoef hle, ← hη]
    have key : (tubeRadius * R * ‖e‖ / ‖η‖ * ‖η‖ / (2 * tubeRadius * ‖legRadius c m l e • e‖)) •
        strandMap m (legRadius c m l e • e) = strandMap m ((R / 2) • e) := by
      have hlin : ∀ (s : ℝ) (w : ℂ), strandMap m (s • w) = s • strandMap m w := fun s w => by
        refine Complex.ext ?_ ?_ <;> simp [strandMap] <;> ring
      rw [hlin, hlin, smul_smul]
      rcases eq_or_ne e 0 with rfl | he0
      · simp [strandMap, Complex.ext_iff]
      congr 1
      have hen := norm_ne_zero_iff.2 he0
      have hr0 : legRadius c m l e ≠ 0 := by
        have hk := radiusShare_mem (t := l) he
        have := (radius_denom (m := m) hc hk he0).2
        have : 0 < min l 1 := lt_min (by linarith) one_pos
        rw [legRadius]
        have := hc.1
        positivity
      have hη0 : ‖η‖ ≠ 0 := by
        rw [norm_ne_zero_iff, hη]
        intro h0
        have := inverse_sectionMap m (legQuarterTurn_mem l) (legRadius c m l e • e)
        rw [h0] at this
        exact (smul_ne_zero hr0 he0) (this.symm.trans
          (by simp [sectionInverse, Complex.ext_iff]))
      rw [div_mul_cancel₀ _ hη0, norm_smul, Real.norm_of_nonneg hr]
      have : tubeRadius ≠ 0 := by norm_num [tubeRadius]
      field_simp
    rw [key, depthPoint_apply]
    ext i
    fin_cases i <;> simp [legStrand, strandMap, sideAim] <;> ring
  · by_contra h
    obtain ⟨m, hm, -, -, hl⟩ := hmove q h
    rcases hq with hq | hq | hq
    · linarith
    · exact h (by rw [hS m q hm, hfixF m q (.inr (.inr hq))])
    · simp only [strandDisc, mem_ofPred_eq] at hm
      have h1 := norm_le_norm_add_norm_sub' q.2 (sideAim m)
      have := norm_sideAim_le m
      norm_num [tubeRadius] at hm
      linarith

/-- **The end of an upward finger.** A homeomorphism supported in a box carries the node region to
the cone and the lines along the tubes of the legs to lines of the upright strands below it. -/
theorem exists_fingerEnd : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Ioc (0 : ℝ) δ₀,
    ∀ c ∈ Ioc (0 : ℝ) (1 / 10000), ∃ Ω : E ≃ₜ E,
      (∀ x, nodeScale x < δ ↔ depthPoint.symm (Ω (endLinear x)) ∈ endCone) ∧
      (∀ x, nodeScale x = δ ↔ depthPoint.symm (Ω (endLinear x)) ∈ endConeRim) ∧
      (∀ m e, ‖e‖ ≤ 1 → (fun t => Ω (legChart m (t, legRadius c m t e • e))) '' Icc δ 20 =
        (fun l => legStrand m (l, (endFlare c l / 2) • e)) '' Icc (15 / 16) 20) ∧
      ∀ q : ℝ × ℂ, 13 ≤ |q.1| ∨ 1 / 10 ≤ ‖q.2‖ → Ω (depthPoint q) = depthPoint q := by
  obtain ⟨δ₀, hδ₀, hΨ⟩ := exists_starHomeomorph
  refine ⟨δ₀, hδ₀, fun δ hδ c hc => ?_⟩
  obtain ⟨Ψ, hnode, hsphere, hcurve, hfix⟩ := hΨ δ hδ c hc
  obtain ⟨S, hS, hstrand, hSfix⟩ := exists_strandsHomeomorph hc
  refine ⟨depthPoint.symm.trans ((Ψ.trans S).trans depthPoint), fun x => ?_, fun x => ?_,
    fun m e he => ?_, fun q hq => ?_⟩
  · simp only [Homeomorph.trans_apply, Homeomorph.symm_apply_apply, (hS _).1, hnode]
  · simp only [Homeomorph.trans_apply, Homeomorph.symm_apply_apply, (hS _).2, hsphere]
  · calc _ = (depthPoint ∘ S) '' ((fun t => Ψ (depthPoint.symm
          (legChart m (t, legRadius c m t e • e)))) '' Icc δ 20) := by rw [image_image]; rfl
      _ = _ := by
        rw [hcurve m e he, image_image]
        exact image_congr fun l hl => hstrand m e l he hl.1
  · simp only [Homeomorph.trans_apply, Homeomorph.symm_apply_apply, hfix q hq]
    rw [hSfix q]
    rcases hq with hq | hq
    · rcases le_abs.1 hq with hq | hq
      · exact .inr (.inl (by linarith))
      · exact .inl (by linarith)
    · exact .inr (.inr hq)

end Canon.CraneYetter

end
