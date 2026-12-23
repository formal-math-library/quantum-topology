import Canon.Other.Proofs.Lemmas.Knot.SeifertAlgorithm.Model
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# The band as a square

The piece of the band between its edges is the image of the square `[-1, 1] × [-1, 1]`: the first
coordinate is the slope `q / p`, the second is `p` as a fraction of its extreme value for that
slope. The two sides where the second coordinate is `± 1` are the segments of the smoothing.
-/

noncomputable section

open Set Real

namespace Canon.SeifertBand

/-- The band between the edges: the zero set below height `0` with slope at most `1` in absolute
value, with the two segments of the smoothing at height `0`. -/
def piece : Set (ℝ × ℝ × ℝ) :=
  {v | v.2.2 < 0 ∧ bandEqn v.1 v.2.1 v.2.2 = 0 ∧ |slope v.1 v.2.1 v.2.2| ≤ 1} ∪
    {v | v.2.2 = 0 ∧ |v.1| = width v.2.1 ∧ |v.2.1| ≤ 1}

/-- The bend times `1 + m / 2` at the point with coordinate `p` and slope `m`. -/
def excess (m p : ℝ) : ℝ := gap (m * p) - (1 - m ^ 2) * p ^ 2

lemma excess_zero (m : ℝ) : excess m 0 = gap 0 := by simp [excess]

lemma excess_neg (m p : ℝ) : excess m (-p) = excess m p := by simp [excess, gap_neg]

lemma one_add_half_pos {m : ℝ} (hm : |m| ≤ 1) : 0 < 1 + m / 2 := by linarith [abs_le.1 hm]

lemma excess_le_excess {m p p' : ℝ} (hm : |m| ≤ 1) (h : p ^ 2 ≤ p' ^ 2) :
    excess m p' ≤ excess m p := by
  have h₁ : m ^ 2 ≤ 1 := by nlinarith [sq_abs m, abs_nonneg m]
  have := gap_antitone (a := m * p) (b := m * p')
    (by rw [mul_pow, mul_pow]; exact mul_le_mul_of_nonneg_left h (sq_nonneg m))
  unfold excess
  nlinarith

/-- The extreme value of `p` at the slope `m`. -/
lemma existsUnique_extent {m : ℝ} (hm : |m| ≤ 1) :
    ∃! p, 0 ≤ p ∧ |m * p| ≤ 1 ∧ excess m p = 0 := by
  have h₁ : m ^ 2 ≤ 1 := by nlinarith [sq_abs m, abs_nonneg m]
  refine existsUnique_of_exists_of_unique ?_ ?_
  · rcases h₁.eq_or_lt with h | h
    · refine ⟨1, zero_le_one, by rwa [mul_one], ?_⟩
      rw [excess, h, sub_self, zero_mul, sub_zero, mul_one, gap_eq_zero h.ge]
    · set b := 1 / (1 - m ^ 2) + 1 with hb
      have hd : 0 < 1 - m ^ 2 := by linarith
      have hbm : 1 ≤ (1 - m ^ 2) * b := by
        rw [hb, mul_add, mul_one_div_cancel hd.ne']; linarith
      have hb1 : 1 ≤ b := le_add_of_nonneg_left (by positivity)
      have hneg : excess m b ≤ 0 := by
        unfold excess
        nlinarith [gap_lt_half (m * b)]
      obtain ⟨p, hp, hp0⟩ := intermediate_value_Icc' (by linarith : (0 : ℝ) ≤ b)
        (f := excess m) (by
          unfold excess
          have := contDiff_gap.continuous
          fun_prop)
        ⟨hneg, by rw [excess_zero]; exact gap_nonneg 0⟩
      refine ⟨p, hp.1, ?_, hp0⟩
      by_contra! hlt
      have hq : 1 ≤ (m * p) ^ 2 := by nlinarith [sq_abs (m * p)]
      rw [excess, gap_eq_zero hq, zero_sub, neg_eq_zero, mul_eq_zero, sq_eq_zero_iff] at hp0
      rcases hp0 with h0 | h0
      · linarith
      · rw [h0, mul_zero, abs_zero] at hlt; linarith
  · intro a b ⟨ha, ham, ha0⟩ ⟨hb, hbm, hb0⟩
    wlog hab : a ≤ b generalizing a b
    · exact (this b a hb hbm hb0 ha ham ha0 (le_of_not_ge hab)).symm
    by_contra hne
    have hlt : a ^ 2 < b ^ 2 := sq_lt_sq.2 (by
      rw [abs_of_nonneg ha, abs_of_nonneg hb]; exact lt_of_le_of_ne hab hne)
    have hg := gap_antitone (a := m * a) (b := m * b) (by nlinarith [sq_nonneg m])
    unfold excess at ha0 hb0
    have hm1 : m ^ 2 = 1 := by nlinarith
    rw [hm1] at ha0 hb0
    have : gap (m * a) = 0 := by linarith
    have h2 : 1 ≤ (m * a) ^ 2 := by
      by_contra! h3
      exact (gap_pos h3).ne' this
    have h3 := (sq_le_one_iff_abs_le_one (m * b)).2 hbm
    nlinarith

open Classical in
/-- The greatest `p` on the band at the slope `m`. -/
def extent (m : ℝ) : ℝ := if h : |m| ≤ 1 then (existsUnique_extent h).exists.choose else 1

lemma extent_spec {m : ℝ} (hm : |m| ≤ 1) :
    0 ≤ extent m ∧ |m * extent m| ≤ 1 ∧ excess m (extent m) = 0 := by
  rw [extent, dif_pos hm]
  exact (existsUnique_extent hm).exists.choose_spec

lemma eq_extent {m p : ℝ} (hm : |m| ≤ 1) (hp : 0 ≤ p) (hmp : |m * p| ≤ 1)
    (h : excess m p = 0) : p = extent m :=
  (existsUnique_extent hm).unique ⟨hp, hmp, h⟩ (extent_spec hm)

lemma extent_pos {m : ℝ} (hm : |m| ≤ 1) : 0 < extent m := by
  obtain ⟨h₀, -, h⟩ := extent_spec hm
  refine h₀.lt_of_ne' fun h0 => ?_
  rw [h0, excess_zero] at h
  exact (gap_pos (q := 0) (by norm_num)).ne' h

lemma extent_lt_two {m : ℝ} (hm : |m| ≤ 1) : extent m < 2 := by
  obtain ⟨h₀, h₁, h⟩ := extent_spec hm
  unfold excess at h
  nlinarith [gap_lt_half (m * extent m), (sq_le_one_iff_abs_le_one (m * extent m)).2 h₁]

lemma continuousOn_extent : ContinuousOn extent (Icc (-1) 1) := by
  have hmem : ∀ m ∈ Icc (-1 : ℝ) 1, |m| ≤ 1 := fun m hm => abs_le.2 hm
  let G : Set (ℝ × ℝ) :=
    {v ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 2 | |v.1 * v.2| ≤ 1 ∧ excess v.1 v.2 = 0}
  have hG : IsCompact G := by
    refine (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset ?_ fun v hv => hv.1
    refine (isClosed_Icc.prod isClosed_Icc).inter ?_
    have := contDiff_gap.continuous
    refine IsClosed.inter (isClosed_le (f := fun v : ℝ × ℝ => |v.1 * v.2|) (by fun_prop)
      continuous_const) (isClosed_eq (f := fun v : ℝ × ℝ => excess v.1 v.2) ?_ continuous_const)
    unfold excess
    fun_prop
  have hGeq : ∀ v : G, v.1.2 = extent v.1.1 := fun v =>
    eq_extent (hmem _ v.2.1.1) v.2.1.2.1 v.2.2.1 v.2.2.2
  let e : G ≃ Icc (-1 : ℝ) 1 :=
    { toFun := fun v => ⟨v.1.1, v.2.1.1⟩
      invFun := fun m => ⟨(m.1, extent m.1), ⟨⟨m.2, (extent_spec (hmem _ m.2)).1,
        (extent_lt_two (hmem _ m.2)).le⟩, (extent_spec (hmem _ m.2)).2⟩⟩
      left_inv := fun v => Subtype.ext (Prod.ext rfl (hGeq v).symm)
      right_inv := fun _ => rfl }
  have : CompactSpace G := isCompact_iff_compactSpace.1 hG
  have he : Continuous e := by
    show Continuous fun v : G => (⟨v.1.1, v.2.1.1⟩ : Icc (-1 : ℝ) 1)
    fun_prop
  refine continuousOn_iff_continuous_domRestrict.2 ?_
  exact continuous_snd.comp (continuous_subtype_val.comp he.homeoOfEquivCompactToT2.symm.continuous)

/-- The point of the band at slope `m` and at the fraction `s` of the extreme `p`. -/
def param (v : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (v.2 * extent v.1, v.1 * (v.2 * extent v.1),
    (log (excess v.1 (v.2 * extent v.1) / (1 + v.1 / 2)))⁻¹)

/-- The parameter square. -/
def square : Set (ℝ × ℝ) := Icc (-1) 1 ×ˢ Icc (-1) 1

lemma excess_mem {m s : ℝ} (hm : |m| ≤ 1) (hs : |s| ≤ 1) :
    0 ≤ excess m (s * extent m) / (1 + m / 2) ∧ excess m (s * extent m) / (1 + m / 2) < 1 := by
  have hk := one_add_half_pos hm
  have hP := extent_pos hm
  constructor
  · refine div_nonneg ?_ hk.le
    rw [← (extent_spec hm).2.2]
    refine excess_le_excess hm ?_
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) ((sq_le_one_iff_abs_le_one s).2 hs)
  · rw [div_lt_one hk]
    have h₁ : m ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one m).2 hm
    unfold excess
    nlinarith [gap_lt_half (m * (s * extent m)), sq_nonneg (s * extent m), (abs_le.1 hm).1]

lemma continuousOn_inv_log : ContinuousOn (fun x : ℝ => (log x)⁻¹) (Ico 0 1) := by
  intro x hx
  rcases hx.1.eq_or_lt with rfl | h
  · rw [ContinuousWithinAt, log_zero, inv_zero, ← Ioo_insert_left zero_lt_one, nhdsWithin_insert]
    refine Filter.Tendsto.sup (by simpa using tendsto_pure_nhds (fun x : ℝ => (log x)⁻¹) 0) ?_
    exact (tendsto_inv_atBot_zero.comp tendsto_log_nhdsGT_zero).mono_left
      (nhdsWithin_mono _ Ioo_subset_Ioi_self)
  · exact ((continuousAt_log h.ne').inv₀ (log_neg h hx.2).ne).continuousWithinAt

lemma continuousOn_param : ContinuousOn param square := by
  have hE : ContinuousOn (fun v : ℝ × ℝ => extent v.1) square :=
    continuousOn_extent.comp continuousOn_fst fun v hv => hv.1
  have hg := contDiff_gap.continuous
  have hP : ContinuousOn (fun v : ℝ × ℝ => v.2 * extent v.1) square := continuousOn_snd.mul hE
  refine hP.prodMk ((continuousOn_fst.mul hP).prodMk ?_)
  refine continuousOn_inv_log.comp ?_ fun v hv => excess_mem (abs_le.2 hv.1) (abs_le.2 hv.2)
  refine ContinuousOn.div ?_ (by fun_prop) fun v hv => (one_add_half_pos (abs_le.2 hv.1)).ne'
  exact (hg.comp_continuousOn (continuousOn_fst.mul hP)).sub
    ((continuousOn_const.sub (continuousOn_fst.pow 2)).mul (hP.pow 2))

lemma isCompact_square : IsCompact square := isCompact_Icc.prod isCompact_Icc

lemma bend_param_snd {m s : ℝ} (hm : |m| ≤ 1) (hs : |s| ≤ 1) :
    bend (param (m, s)).2.2 = excess m (s * extent m) / (1 + m / 2) :=
  bend_inv_log (excess_mem hm hs).1 (excess_mem hm hs).2

lemma param_injOn : InjOn param square := by
  rintro ⟨m, s⟩ hv ⟨m', s'⟩ hv' h
  obtain ⟨hm, hs⟩ := hv
  obtain ⟨hm', hs'⟩ := hv'
  simp only at hm hs hm' hs'
  rw [mem_Icc, ← abs_le] at hm hs hm' hs'
  have hz := congrArg (fun v => bend v.2.2) h
  simp only [bend_param_snd hm hs, bend_param_snd hm' hs'] at hz
  obtain ⟨hp, hq, -⟩ : s * extent m = s' * extent m' ∧ m * (s * extent m) = m' * (s' * extent m') ∧
      True := by
    simp only [param, Prod.mk.injEq] at h
    exact ⟨h.1, h.2.1, trivial⟩
  have hmm : m = m' := by
    rcases eq_or_ne (s * extent m) 0 with h0 | h0
    · rw [← hp, h0, excess_zero, excess_zero] at hz
      have hg : gap 0 ≠ 0 := (gap_pos (by norm_num)).ne'
      rw [div_eq_div_iff (one_add_half_pos hm).ne' (one_add_half_pos hm').ne'] at hz
      have := mul_left_cancel₀ hg hz
      linarith
    · rw [← hp] at hq
      exact mul_right_cancel₀ h0 hq
  subst hmm
  exact Prod.ext rfl (mul_right_cancel₀ (extent_pos hm).ne' hp)

/-- The band between the edges is the image of the square. -/
lemma param_image : param '' square = piece := by
  ext v
  constructor
  · rintro ⟨⟨m, s⟩, ⟨hm, hs⟩, rfl⟩
    simp only [mem_Icc, ← abs_le] at hm hs
    have hb := bend_param_snd hm hs
    obtain ⟨h0, h1⟩ := excess_mem hm hs
    have hk := one_add_half_pos hm
    simp only [param] at hb ⊢
    set p := s * extent m with hp
    set z := (log (excess m p / (1 + m / 2)))⁻¹ with hz
    rcases h0.eq_or_lt with h | h
    · right
      have he : excess m p = 0 := by simpa [hk.ne'] using h.symm
      have hsq : p ^ 2 ≤ extent m ^ 2 := by
        rw [hp, mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) ((sq_le_one_iff_abs_le_one s).2 hs)
      have hmp : |m * p| ≤ 1 := by
        rw [← sq_le_one_iff_abs_le_one, mul_pow]
        have := (sq_le_one_iff_abs_le_one _).2 (extent_spec hm).2.1
        rw [mul_pow] at this
        exact (mul_le_mul_of_nonneg_left hsq (sq_nonneg m)).trans this
      refine ⟨by simp [hz, ← h], ?_, hmp⟩
      rw [← sq_eq_sq₀ (abs_nonneg _) (width_pos _).le, sq_abs, sq_width]
      unfold excess at he
      linear_combination -he
    · left
      have hzn : z < 0 := inv_lt_zero.2 (log_neg h h1)
      have hbz := bend_pos hzn
      have he : bend z * (1 + m / 2) = excess m p := by rw [hb, div_mul_cancel₀ _ hk.ne']
      unfold excess at he
      refine ⟨hzn, ?_, ?_⟩
      · show bandEqn p (m * p) z = 0
        unfold bandEqn
        linear_combination p * he
      · show |slope p (m * p) z| ≤ 1
        rwa [show slope p (m * p) z = m by
          rw [slope]; field_simp; linear_combination -2 * he]
  · obtain ⟨p, q, z⟩ := v
    rintro (⟨hz, h0, hm⟩ | ⟨hz, hw, hq⟩) <;> simp only at *
    · set m := slope p q z with hmdef
      have hk := one_add_half_pos hm
      have hbz := bend_pos hz
      have hqm : q = m * p := eq_slope_mul hz h0
      have he : excess m p = bend z * (1 + m / 2) := by
        rw [excess, ← hqm, show (1 - m ^ 2) * p ^ 2 = p ^ 2 - q ^ 2 by rw [hqm]; ring, hmdef,
          slope]
        field_simp
        ring
      have hpos : 0 < excess m p := he ▸ mul_pos hbz hk
      have hle : |p| ≤ extent m := by
        by_contra! hlt
        have := excess_le_excess hm (p := extent m) (p' := |p|)
          (pow_le_pow_left₀ (extent_spec hm).1 hlt.le 2)
        rw [(extent_spec hm).2.2, show excess m |p| = excess m p by
          rcases abs_choice p with h | h <;> simp [h, excess_neg]] at this
        linarith
      refine ⟨(m, p / extent m), ⟨abs_le.1 hm, abs_le.1 ?_⟩, ?_⟩
      · rw [abs_div, abs_of_pos (extent_pos hm), div_le_one (extent_pos hm)]
        exact hle
      · simp only [param, div_mul_cancel₀ p (extent_pos hm).ne', he, mul_div_cancel_right₀ _ hk.ne',
          inv_log_bend hz.le, ← hqm]
    · subst hz
      have hp : p ≠ 0 := fun h => by
        rw [h, abs_zero] at hw
        exact (width_pos q).ne hw
      set m := q / p with hmdef
      have hqm : q = m * p := (div_mul_cancel₀ q hp).symm
      have hm : |m| ≤ 1 := by
        rw [hmdef, abs_div, div_le_one (abs_pos.2 hp), hw]
        exact abs_le_width q
      have he : excess m p = 0 := by
        rw [excess, ← hqm, show (1 - m ^ 2) * p ^ 2 = p ^ 2 - q ^ 2 by rw [hqm]; ring, ← sq_abs p,
          hw, sq_width]
        ring
      have hext : |p| = extent m := by
        refine eq_extent hm (abs_nonneg p) (by rwa [abs_mul, abs_abs, ← abs_mul, ← hqm]) ?_
        rcases abs_choice p with h | h <;> simp [h, excess_neg, he]
      refine ⟨(m, p / extent m), ⟨abs_le.1 hm, abs_le.1 ?_⟩, ?_⟩
      · rw [abs_div, abs_of_pos (extent_pos hm), hext, div_self (extent_pos hm).ne']
      · simp only [param, div_mul_cancel₀ p (extent_pos hm).ne', he, zero_div, log_zero, inv_zero,
          ← hqm]

lemma isCompact_piece : IsCompact piece :=
  param_image ▸ isCompact_square.image_of_continuousOn continuousOn_param

lemma piece_bounds {v : ℝ × ℝ × ℝ} (hv : v ∈ piece) :
    |v.1| < 2 ∧ |v.2.1| < 2 ∧ v.2.2 ≤ 0 := by
  rw [← param_image] at hv
  obtain ⟨⟨m, s⟩, ⟨hm, hs⟩, rfl⟩ := hv
  simp only [mem_Icc, ← abs_le] at hm hs
  obtain ⟨h0, h1⟩ := excess_mem hm hs
  have hp : |s * extent m| < 2 := by
    rw [abs_mul, abs_of_pos (extent_pos hm)]
    nlinarith [extent_lt_two hm, extent_pos hm, abs_nonneg s]
  refine ⟨hp, ?_, inv_nonpos.2 (log_nonpos h0 h1.le)⟩
  show |m * (s * extent m)| < 2
  rw [abs_mul]
  nlinarith [abs_nonneg m, abs_nonneg (s * extent m)]

end Canon.SeifertBand
