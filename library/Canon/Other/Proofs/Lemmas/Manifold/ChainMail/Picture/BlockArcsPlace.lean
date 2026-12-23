import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.BlockArcsRegular

/-!
# Where the arcs of a block lie

An arc leaves the centre of its block only at its ends, along the two legs that it joins, and its
shadow does not cross itself: between the straight parts its direction in the picture turns
strictly, or it goes straight across.

## Main results

* `Canon.ChainMail.coreArc_mem_coreRegion`: the middle of an arc is in the core of the block;
* `Canon.ChainMail.coreArc_shadow_injective`: the shadow of an arc is injective.
-/

open Set Real Filter
open scoped ContDiff Topology

noncomputable section

namespace Canon.ChainMail

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

lemma strictAntiOn_arcFall : StrictAntiOn arcFall (Iic (33 / 50)) := by
  refine strictAntiOn_of_deriv_neg (convex_Iic _) contDiff_arcFall.continuous.continuousOn ?_
  intro τ hτ
  rw [interior_Iic, mem_Iio] at hτ
  obtain ⟨A, -, hA, hA'⟩ := exists_hasDerivAt_arcFall hτ.le
  rw [hA.deriv]
  exact hA' hτ

/-- Near an axis of a leg the distance from it is at most an eighth of the height. -/
lemma eight_mul_le_blockGauge {x : E3} {a : Fin 3} (ha : a = 0 ∨ a = 1) {ρ : ℝ} (hρ : 0 < ρ)
    (h : ρ ^ 2 + x a ^ 2 = ‖x‖ ^ 2) (hnear : 8 * ρ ≤ ‖x‖) : 8 * ρ ≤ blockGauge x := by
  have hn : 0 < ‖x‖ := by linarith
  have hn2 : 0 < ‖x‖ ^ 2 := by positivity
  have hx : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have hb : legBulge (ρ ^ 2 / ‖x‖ ^ 2) ≤ ‖x‖ / (8 * ρ) - 1 := by
    rw [legBulge, ← div_pow, sqrt_sq (by positivity)]
    refine (mul_le_of_le_one_left ?_ (sub_le_self _ (smoothTransition.nonneg _))).trans
      (le_of_eq ?_)
    · rw [sub_nonneg, le_div_iff₀ (by positivity)]
      field_simp
      linarith
    · field_simp
  have hlarge : ∀ v, x a ^ 2 ≤ v → legBulge (v / ‖x‖ ^ 2) = 0 := fun v hv =>
    legBulge_of_large (by rw [le_div_iff₀ hn2]; nlinarith)
  have hQ : blockShape x ≤ ‖x‖ / (8 * ρ) := by
    rcases ha with rfl | rfl
    · rw [blockShape, show x 1 ^ 2 + x 2 ^ 2 = ρ ^ 2 by linarith,
        hlarge (x 0 ^ 2 + x 2 ^ 2) (by nlinarith [sq_nonneg (x 2)])]
      linarith
    · rw [blockShape, show x 0 ^ 2 + x 2 ^ 2 = ρ ^ 2 by linarith,
        hlarge (x 1 ^ 2 + x 2 ^ 2) (by nlinarith [sq_nonneg (x 2)])]
      linarith
  have hQ0 : 0 < blockShape x := by
    refine zero_lt_one.trans_le (one_le_blockShape ?_ ?_)
    all_goals rcases ha with rfl | rfl <;>
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  rw [blockGauge, le_div_iff₀ hQ0]
  rw [le_div_iff₀ (by positivity)] at hQ
  linarith

/-- Between the straight parts an arc between neighbouring legs runs on the equator, its shadow
turning from the one leg to the other; an arc between opposite legs runs across. -/
lemma coreArc_middle (positive : Bool) (n : Fin 6) {τ : ℝ} (h : τ ∈ Icc (17 / 50 : ℝ) (33 / 50)) :
    let P := coreArc positive n τ
    let e := blockArcEnds n
    ∃ c > 0, (n = 1 ∨ n = 5) ∧ (axisCoord e.1.1 P).1 = c * (32 - 64 * τ) ∧
        (axisCoord e.1.1 P).2.1 = 0 ∧ P 2 ^ 2 = c ^ 2 ∨
      n ≠ 1 ∧ n ≠ 5 ∧ P 2 = 0 ∧ (axisCoord e.1.1 P).1 = c * (arcFall τ + 1) ∧
        (axisCoord e.2.1 P).1 = c * (arcFall (1 - τ) + 1) := by
  have hz : middleDir 0 0 = (1, 0) ∧ middleDir 1 0 = (1, 0) ∧ middleDir 2 0 = (1, 0) :=
    ⟨middleDir_zero (by decide), middleDir_zero (by decide), middleDir_zero (by decide)⟩
  have h1 : turnShare (2 - 4 * τ) = 0 := turnShare_eq_zero (by linarith [h.1])
  have h2 : turnShare (4 * τ - 2) = 0 := turnShare_eq_zero (by linarith [h.2])
  have h1' : turnShare (2 - 4 * (1 - τ)) = 0 := turnShare_eq_zero (by linarith [h.2])
  have h2' : turnShare (4 * (1 - τ) - 2) = 0 := turnShare_eq_zero (by linarith [h.1])
  have pos : ∀ m t, 0 < (2 * blockGauge (arcVector m t))⁻¹ := fun m t =>
    inv_pos.2 (by linarith [blockGauge_arcVector_pos m t])
  intro P e
  refine ⟨(2 * blockGauge (arcVector (if positive then n else mirrorArc n)
    (if !positive && mirrorReverse n then 1 - τ else τ)))⁻¹, pos _ _, ?_⟩
  cases positive <;> fin_cases n <;>
    simp [P, e, coreArc, mirrorArc, mirrorReverse, surfacePoint, mirrorPoint, arcVector, sideCoord,
      axisCoord, axisDirection, blockArcEnds, h1, h2, h1', h2', hz.1, hz.2.1, hz.2.2,
      middleDir_three_zero] <;>
    first | ring1 | (left; ring1) | (constructor <;> ring1)

/-- The coordinates along the four legs of a point in one of them. -/
lemma axisCoord_axisPoint_sq (k k' : Fin 4) (s u v : ℝ) :
    (axisCoord k' (axisPoint k s u v)).1 = s ∧ k' = k ∨
    (axisCoord k' (axisPoint k s u v)).1 = -s ∨
      (axisCoord k' (axisPoint k s u v)).1 ^ 2 = u ^ 2 := by
  fin_cases k <;> fin_cases k' <;> simp [axisCoord, axisPoint, axisDirection]

lemma abs_le_of_planeLength {p : ℝ × ℝ} {r : ℝ} (h : planeLength p = r) : |p.1| ≤ r ∧ |p.2| ≤ r :=
  ⟨(abs_fst_le_planeLength p).trans h.le, (abs_snd_le_planeLength p).trans h.le⟩

/-- The middle of an arc is in the core of its block. -/
theorem coreArc_mem_coreRegion (positive : Bool) (n : Fin 6) {τ : ℝ}
    (h : τ ∈ Icc (1 / 4 : ℝ) (3 / 4)) : coreArc positive n τ ∈ coreRegion := by
  have straight : ∀ (k : Fin 4) (s : ℝ) (p : ℝ × ℝ), planeLength p = 1 / 16 → 0 ≤ s → s ≤ 1 →
      axisPoint k s p.1 p.2 ∈ coreRegion := fun k s p hp h0 h1 k' => by
    left
    rcases axisCoord_axisPoint_sq k k' s p.1 p.2 with ⟨e, -⟩ | e | e
    · linarith
    · linarith
    · have := (abs_le_of_planeLength hp).1
      nlinarith [abs_nonneg p.1, sq_abs p.1]
  rcases le_or_gt τ (17 / 50) with h1 | h1
  · obtain ⟨p, hp, e⟩ := coreArc_near_start positive n h1
    exact e ▸ straight _ _ p hp (by linarith) (by linarith [h.1])
  rcases le_or_gt (33 / 50 : ℝ) τ with h2 | h2
  · obtain ⟨p, hp, e⟩ := coreArc_near_finish positive n h2
    exact e ▸ straight _ _ p hp (by linarith) (by linarith [h.2])
  obtain ⟨c, hc, hcase⟩ := coreArc_middle positive n (τ := τ) ⟨h1.le, h2.le⟩
  intro k
  by_contra! hk
  obtain ⟨ha, hu, hv⟩ := hk
  set P := coreArc positive n τ with hP
  have hnorm : ‖P‖ ^ 2 = (axisCoord k P).1 ^ 2 + (axisCoord k P).2.1 ^ 2 + P 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    fin_cases k <;> simp [axisCoord, axisDirection] <;> ring
  -- beyond one in a leg the distance from the axis would be at most a sixteenth
  have hcyl : (axisCoord k P).2.1 = 0 ∨ P 2 = 0 →
      256 * ((axisCoord k P).2.1 ^ 2 + P 2 ^ 2) ≤ 1 := fun hzero => by
    set ρ := √((axisCoord k P).2.1 ^ 2 + P 2 ^ 2) with hρ
    have hsq : ρ ^ 2 = (axisCoord k P).2.1 ^ 2 + P 2 ^ 2 := sq_sqrt (by positivity)
    rcases (sqrt_nonneg ((axisCoord k P).2.1 ^ 2 + P 2 ^ 2)).lt_or_eq with h0 | h0
    swap; · rw [← hsq, hρ, ← h0]; norm_num
    have hρ8 : ρ ≤ 1 / 8 := by
      rw [hρ, sqrt_le_left (by norm_num)]
      rcases hzero with e | e <;> rw [e]
      · have hv' : |P 2| < 1 / 8 := hv
        nlinarith [sq_abs (P 2), abs_nonneg (P 2)]
      · nlinarith [sq_abs (axisCoord k P).2.1, abs_nonneg (axisCoord k P).2.1]
    have := eight_mul_le_blockGauge (x := P) (a := ![1, 0, 1, 0] k)
      (by fin_cases k <;> simp) h0
      (by rw [hnorm, hsq]; fin_cases k <;> simp [axisCoord, axisDirection] <;> ring)
      (by nlinarith [norm_nonneg P])
    rw [blockGauge_coreArc] at this
    nlinarith
  rcases hcase with ⟨hn, hA, hT, hZ⟩ | ⟨hn1, hn5, hZ, hA, hB⟩
  · have hcases : (axisCoord k P).1 ^ 2 = (c * (32 - 64 * τ)) ^ 2 ∧ (axisCoord k P).2.1 = 0 ∨
        (axisCoord k P).1 = 0 := by
      rw [← hA]
      rcases hn with rfl | rfl <;> fin_cases k <;>
        simp [axisCoord, axisDirection, blockArcEnds] at hT ⊢ <;> simp [hT]
    rcases hcases with ⟨e, e'⟩ | e
    · have := hcyl (.inl e')
      rw [e', hZ] at this
      nlinarith [mul_nonneg (mul_nonneg hc.le hc.le) (mul_nonneg (sub_nonneg.2 h1.le)
        (sub_nonneg.2 h2.le))]
    · linarith
  · have := arcFall_nonneg τ
    have := arcFall_nonneg (1 - τ)
    have f1 := strictAntiOn_arcFall (a := 17 / 50) (by norm_num) h2.le h1
    have f2 := strictAntiOn_arcFall (a := 17 / 50) (b := 1 - τ) (by norm_num)
      (mem_Iic.2 (by linarith)) (by linarith)
    rw [arcFall_eq_line le_rfl] at f1 f2
    have hcases : (axisCoord k P).1 ^ 2 = (c * (arcFall τ + 1)) ^ 2 ∧
        (axisCoord k P).2.1 ^ 2 = (c * (arcFall (1 - τ) + 1)) ^ 2 ∨
        (axisCoord k P).1 ^ 2 = (c * (arcFall (1 - τ) + 1)) ^ 2 ∧
        (axisCoord k P).2.1 ^ 2 = (c * (arcFall τ + 1)) ^ 2 := by
      rw [← hA, ← hB]
      fin_cases n <;> simp at hn1 hn5 <;> fin_cases k <;>
        simp [axisCoord, axisDirection, blockArcEnds]
    have hb : 256 * (axisCoord k P).2.1 ^ 2 ≤ 1 := by
      have := hcyl (.inr hZ)
      nlinarith [sq_nonneg (P 2)]
    have hbound : ∀ L R : ℝ, 0 ≤ L → L ≤ 256 / 25 → 1 ≤ R → 256 * (c * R) ^ 2 ≤ 1 →
        (c * L) ^ 2 ≤ 1 := fun L R hL hL' hR hR' => by
      have h16 : c * 16 ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left hR hc.le]
      exact pow_le_one₀ (mul_nonneg hc.le hL) (by nlinarith [mul_le_mul h16 hL' hL zero_le_one])
    have ha2 : 1 < (axisCoord k P).1 ^ 2 := by nlinarith
    rcases hcases with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e'] at hb <;> rw [e] at ha2
    · exact ha2.not_ge (hbound _ _ (by linarith) (by linarith) (by linarith) hb)
    · exact ha2.not_ge (hbound _ _ (by linarith) (by linarith) (by linarith) hb)

/-- The shadow of an arc is injective. -/
theorem coreArc_shadow_injective (positive : Bool) (n : Fin 6) :
    Function.Injective fun τ => (coreArc positive n τ 0, coreArc positive n τ 1) := by
  set e := blockArcEnds n with he
  set f := fun τ => (axisCoord e.1.1 (coreArc positive n τ)).1 with hf
  set g := fun τ => (axisCoord e.2.1 (coreArc positive n τ)).1 with hg
  suffices key : ∀ a b, a < b → f a = f b → g a = g b → False by
    intro a b h
    obtain ⟨h0, h1⟩ := Prod.mk.inj h
    have ef : f a = f b := by simp only [hf, axisCoord, h0, h1]
    have eg : g a = g b := by simp only [hg, axisCoord, h0, h1]
    rcases lt_trichotomy a b with hab | hab | hab
    · exact (key a b hab ef eg).elim
    · exact hab
    · exact (key b a hab ef.symm eg.symm).elim
  intro a b hab ef eg
  by_cases hn : n = 1 ∨ n = 5
  · -- between opposite legs the coordinate along them is injective
    have hd : ∀ t, deriv f t ≠ 0 := fun t => by
      have hder : HasDerivAt f (deriv (coreArc positive n) t 0 * (axisDirection e.1.1).1 +
          deriv (coreArc positive n) t 1 * (axisDirection e.1.1).2) t := by
        have hk : ∀ k, HasDerivAt (fun s => coreArc positive n s k)
            (deriv (coreArc positive n) t k) t := fun k =>
          (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t
            ((contDiff_coreArc positive n).differentiable (by simp) t).hasDerivAt
        exact ((hk 0).mul_const _).fun_add ((hk 1).mul_const _)
      have straight : ∀ d : ℝ, (∀ᶠ s in 𝓝 t, f s = 2 - 4 * s) → d = deriv f t → d ≠ 0 := by
        rintro d hs rfl
        have : deriv f t = -4 := HasDerivAt.deriv <| HasDerivAt.congr_of_eventuallyEq
          (by simpa using ((hasDerivAt_id t).const_mul (4 : ℝ)).const_sub 2) hs
        linarith
      have hopp : ∀ p : ℝ × ℝ, ∀ s, (axisCoord e.1.1 (axisPoint e.2.1 s p.1 p.2)).1 = -s := by
        intro p s
        rcases hn with rfl | rfl <;> simp [he, blockArcEnds, axisCoord, axisPoint, axisDirection]
      rcases lt_or_ge t (17 / 50) with ht | ht
      · refine straight _ ?_ rfl
        filter_upwards [eventually_lt_nhds ht] with s hs
        obtain ⟨p, -, q⟩ := coreArc_near_start positive n hs.le
        simp only [hf, q, ← he, axisCoord_axisPoint]
      rcases lt_or_ge (33 / 50 : ℝ) t with ht' | ht'
      · refine straight _ ?_ rfl
        filter_upwards [eventually_gt_nhds ht'] with s hs
        obtain ⟨p, -, q⟩ := coreArc_near_finish positive n hs.le
        simp only [hf, q, ← he, hopp]
        ring
      rw [hder.deriv]
      have hne := coreArc_shadow_ne_zero positive n t
      have hzero : (if n = 1 then deriv (coreArc positive n) t 0
          else deriv (coreArc positive n) t 1) = 0 := by
        have hk : ∀ k, HasDerivAt (fun s => coreArc positive n s k)
            (deriv (coreArc positive n) t k) t := fun k =>
          (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t
            ((contDiff_coreArc positive n).differentiable (by simp) t).hasDerivAt
        split_ifs with h1
        · refine (hk 0).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
            (.of_forall fun s => ?_))
          subst h1
          cases positive <;> simp [coreArc, mirrorArc, mirrorReverse, mirrorPoint, surfacePoint,
            arcVector]
        · refine (hk 1).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_)
          obtain rfl : n = 5 := hn.resolve_left h1
          filter_upwards [eventually_gt_nhds (show (13 / 40 : ℝ) < t by linarith),
            eventually_lt_nhds (show t < 27 / 40 by linarith)] with s hs hs'
          cases positive <;>
            simp [coreArc, mirrorArc, mirrorReverse, mirrorPoint, surfacePoint, arcVector,
              turnShare_eq_zero (show 2 - 4 * s ≤ 71 / 100 by linarith),
              turnShare_eq_zero (show 4 * s - 2 ≤ 71 / 100 by linarith),
              turnShare_eq_zero (show 2 - 4 * (1 - s) ≤ 71 / 100 by linarith),
              turnShare_eq_zero (show 4 * (1 - s) - 2 ≤ 71 / 100 by linarith),
              middleDir_three_zero]
      rcases hn with rfl | rfl <;> simp at hzero <;>
        simp [hzero] at hne <;> simp [he, blockArcEnds, axisDirection, hzero, hne]
    obtain ⟨c, -, hc⟩ := exists_deriv_eq_zero hab
      (Continuous.continuousOn (by
        simp only [hf, axisCoord]
        have := (contDiff_coreArc positive n).continuous
        fun_prop)) ef
    exact hd c hc
  simp only [not_or] at hn
  have hs : ∀ t ≤ (17 / 50 : ℝ), f t = 2 - 4 * t ∧ |g t| ≤ 1 / 16 := fun t ht => by
    obtain ⟨p, hp, q⟩ := coreArc_near_start positive n ht
    refine ⟨by simp only [hf, q, ← he, axisCoord_axisPoint], ?_⟩
    have := (abs_le_of_planeLength hp).1
    simp only [hg, q]
    fin_cases n <;> simp at hn <;>
      simpa [he, blockArcEnds, axisCoord, axisPoint, axisDirection] using this
  have hE : ∀ t ≥ (33 / 50 : ℝ), g t = 4 * t - 2 ∧ |f t| ≤ 1 / 16 := fun t ht => by
    obtain ⟨p, hp, q⟩ := coreArc_near_finish positive n ht
    refine ⟨by simp only [hg, q, ← he, axisCoord_axisPoint], ?_⟩
    have := (abs_le_of_planeLength hp).1
    simp only [hf, q]
    fin_cases n <;> simp at hn <;>
      simpa [he, blockArcEnds, axisCoord, axisPoint, axisDirection] using this
  have hm : ∀ t, 17 / 50 < t → t < 33 / 50 → ∃ c > 0, f t = c * (arcFall t + 1) ∧
      g t = c * (arcFall (1 - t) + 1) ∧ f t < 256 / 25 * g t ∧ g t < 256 / 25 * f t := by
    intro t h1 h2
    obtain ⟨c, hc, hcase⟩ := coreArc_middle positive n (τ := t) ⟨h1.le, h2.le⟩
    rcases hcase with ⟨h, -⟩ | ⟨-, -, -, hA, hB⟩
    · exact absurd h (not_or.2 hn)
    have f1 := strictAntiOn_arcFall (a := 17 / 50) (by norm_num) h2.le h1
    have f2 := strictAntiOn_arcFall (a := 17 / 50) (b := 1 - t) (by norm_num)
      (mem_Iic.2 (by linarith)) (by linarith)
    rw [arcFall_eq_line le_rfl] at f1 f2
    have := arcFall_nonneg t
    have := arcFall_nonneg (1 - t)
    refine ⟨c, hc, hA, hB, ?_, ?_⟩ <;> simp only [hf, hg] <;> rw [hA, hB] <;> nlinarith
  rcases le_or_gt a (17 / 50) with ha | ha
  · obtain ⟨a1, a2⟩ := hs a ha
    rw [ef] at a1
    rw [eg] at a2
    obtain ⟨-, a3⟩ := abs_le.1 a2
    rcases le_or_gt b (17 / 50) with hb | hb
    · linarith [(hs b hb).1]
    rcases le_or_gt (33 / 50 : ℝ) b with hb' | hb'
    · linarith [(hE b hb').1]
    · obtain ⟨c, hc, -, -, h3, -⟩ := hm b hb hb'
      linarith
  rcases le_or_gt (33 / 50 : ℝ) b with hb | hb
  · obtain ⟨b1, b2⟩ := hE b hb
    rw [← eg] at b1
    rw [← ef] at b2
    obtain ⟨-, b3⟩ := abs_le.1 b2
    rcases le_or_gt (33 / 50 : ℝ) a with ha' | ha'
    · linarith [(hE a ha').1]
    · obtain ⟨c, hc, -, -, -, h4⟩ := hm a ha ha'
      linarith
  obtain ⟨c, hc, fa, ga, -, -⟩ := hm a ha (hab.trans hb)
  obtain ⟨d, hd, fb, gb, -, -⟩ := hm b (ha.trans hab) hb
  have f1 := strictAntiOn_arcFall (a := a) (mem_Iic.2 (by linarith)) hb.le hab
  have f2 := strictAntiOn_arcFall (a := 1 - b) (b := 1 - a) (mem_Iic.2 (by linarith))
    (mem_Iic.2 (by linarith)) (by linarith)
  have := arcFall_nonneg b
  have := arcFall_nonneg (1 - a)
  have e1 : c * (arcFall a + 1) = d * (arcFall b + 1) := fa ▸ fb ▸ ef
  have e2 : c * (arcFall (1 - a) + 1) = d * (arcFall (1 - b) + 1) := ga ▸ gb ▸ eg
  have e3 : (arcFall a + 1) * (arcFall (1 - b) + 1) =
      (arcFall b + 1) * (arcFall (1 - a) + 1) := by
    refine mul_left_cancel₀ (mul_pos hc hd).ne' ?_
    linear_combination d * (arcFall (1 - b) + 1) * e1 - d * (arcFall b + 1) * e2
  nlinarith

end Canon.ChainMail

end
