import Canon.Lemmas.Supplements.CobordismAction.Fill
import Canon.Lemmas.Supplements.CobordismAction.FilledBeads
import Canon.Lemmas.Supplements.CobordismAction.FilledStrands

/-!
# The picture on the filled strand region

The strand region of a standard cell, cut open along its strands and beads and filled again, is the
region itself.  In the coordinates of the region the picture on the discs and balls is the map that
spreads a tube round each strand over the gaps of the first two directions, and a neighbourhood of
each bead over the gap of the last.

## Main definitions

* `Supplements.filledPlace q`: the image of the point `q` under this map.
* `Supplements.filledPicture l`: the picture.

## Main results

* `Supplements.mem_filledPicture_iff`: it is the picture on the filled cut region.
-/

open CobordismSingularities Function HigherBord HigherFusion Real
open scoped Topology

noncomputable section

namespace Supplements

variable {l : ℕ} {len : Fin 3 → ℕ} {q : Fin 3 → ℝ}

/-! ### The map -/

/-- The image of a point near a strand: the offsets from the strand are enlarged, and the heights
apart from those near the beads are moved to the middles of the intervals. -/
def filledPlace (q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![q 0 - gapVector q 0 + 400 * gapVector q 0, q 1 - gapVector q 1 + 400 * gapVector q 1,
    q 2 - gapVector q 2 - 2 + 4 * smoothTransition ((1 + 300 * gapVector q 2) / 2)]

/-- The derivative of the map in the framing. -/
def filledScale (q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![4 * exp (cutPosition q 1), 4 * exp (cutPosition q 1),
    6 * (deriv smoothTransition ((1 + 300 * gapVector q 2) / 2) * exp (cutPosition q 0))]

/-- The picture on the strand region. -/
def filledPicture (l : ℕ) : Set (PicturePoint l) :=
  {z | ∃ q, |400 * gapVector q 0| < 1 ∧ |400 * gapVector q 1| < 1 ∧
    z.1.1 = extendZero 7 (cutPosition q) ∧ z.1.2.1 = regionCollapse 1 q ∧
      z.2 = (filledPlace q, scalePath (filledScale q))}

/-! ### Offsets and positions -/

/-- Near a strand a point is determined by its height and the position across the strand. -/
theorem coreLine_add (h : cutPosition q 1 < 1) :
    coreLine q + (exp (cutPosition q 1) / 100) • ![cutPosition q 3, cutPosition q 4, 0] = q := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := cutPosition_of_lt_strand h
  obtain ⟨e₁, e₂⟩ := cutPosition_add_across (c := coreLine q) (gapOffset_sub_self _)
    (gapOffset_sub_self _) h (p := ![cutPosition q 3, cutPosition q 4]) h₁
  refine Eq.trans ?_ (cutReturn_cutPosition zero_le_one le_rfl q)
  refine (cutReturn_cutPosition zero_le_one le_rfl _).symm.trans
    (congrArg cutReturn (Prod.ext (e₁.trans ?_) (e₂.trans h₆.symm)))
  ext i
  fin_cases i
  exacts [h₂.symm, rfl, h₃.symm, rfl, rfl, h₄.symm, h₅.symm]

/-- Near a strand the offsets across it are the position across it, enlarged by the radial
coordinate. -/
theorem gapVector_across (h : cutPosition q 1 < 1) :
    400 * gapVector q 0 = 4 * (exp (cutPosition q 1) * cutPosition q 3) ∧
      400 * gapVector q 1 = 4 * (exp (cutPosition q 1) * cutPosition q 4) := by
  have h₀ : q 0 - gapVector q 0 + exp (cutPosition q 1) / 100 * cutPosition q 3 = q 0 :=
    congrFun (coreLine_add h) 0
  have h₁ : q 1 - gapVector q 1 + exp (cutPosition q 1) / 100 * cutPosition q 4 = q 1 :=
    congrFun (coreLine_add h) 1
  constructor <;> linarith

/-- The offsets are small only near the strands. -/
theorem sq_add_sq_gapVector_lt (h₀ : |400 * gapVector q 0| < 1) (h₁ : |400 * gapVector q 1| < 1) :
    (100 * gapVector q 0) ^ 2 + (100 * gapVector q 1) ^ 2 < 1 / 8 := by
  have h₂ := (sq_lt_one_iff_abs_lt_one _).2 h₀
  have h₃ := (sq_lt_one_iff_abs_lt_one _).2 h₁
  linarith

/-- The points with small offsets lie near the strands. -/
theorem cutPosition_one_lt (h₀ : |400 * gapVector q 0| < 1) (h₁ : |400 * gapVector q 1| < 1) :
    cutPosition q 1 < -1 := by
  have h := sq_add_sq_gapVector_lt h₀ h₁
  set z := gapVector q with hz
  have hv : coreChart z ∈ beadSpace := beadChart_mem _
  have hm : beadMap (coreChart z) = ![100 * z 0, 100 * z 1, coreHeight (z 2)] := beadMap_beadChart _
  have e : cutPosition q 1 = coreChart z 1 :=
    congrFun (offsetPosition_of_le (show z 0 ^ 2 + z 1 ^ 2 ≤ 5 / 8 by linarith)) 1
  have e₀ : beadScale (coreChart z) * coreChart z 2 = 100 * z 0 := congrFun hm 0
  have e₁ : beadScale (coreChart z) * coreChart z 3 = 100 * z 1 := congrFun hm 1
  rw [e]
  by_contra! hlt
  have h₂ := hv.1
  rw [lowerRise_eq_zero hlt, zero_pow two_ne_zero, zero_add] at h₂
  have h₃ : beadScale (coreChart z) ^ 2 < 1 / 8 := by
    rw [← e₀, ← e₁, mul_pow, mul_pow, ← mul_add, h₂, mul_one] at h
    exact h
  have h₄ : exp (-1) ≤ beadScale (coreChart z) :=
    (exp_le_exp.2 hlt).trans (le_mul_of_one_le_right (exp_pos _).le
      (le_add_of_nonneg_right (mul_nonneg (upperRise_nonneg _) (exp_pos _).le)))
  have h₅ : exp (-1) * exp 1 = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  have h₆ := exp_one_lt_d9
  have h₇ := exp_pos (-1)
  have h₈ : (1 : ℝ) / 2.75 < exp (-1) := by
    rw [div_lt_iff₀ (by norm_num)]
    nlinarith
  nlinarith

/-- On a strand the offset from the beads is not small. -/
theorem one_le_abs_height (h₀ : |400 * gapVector q 0| < 1) (h₁ : |400 * gapVector q 1| < 1)
    (h : 0 ≤ cutPosition q 0) : 1 ≤ |100 * gapVector q 2| := by
  have hlt := cutPosition_one_lt h₀ h₁
  have hs := sq_add_sq_gapVector_lt h₀ h₁
  set z := gapVector q with hz
  have hv : coreChart z ∈ beadSpace := beadChart_mem _
  have hm : beadMap (coreChart z) = ![100 * z 0, 100 * z 1, coreHeight (z 2)] := beadMap_beadChart _
  have e := offsetPosition_of_le (show z 0 ^ 2 + z 1 ^ 2 ≤ 5 / 8 by linarith)
  have e₀ : cutPosition q 0 = coreChart z 0 := congrFun e 0
  have e₁ : cutPosition q 1 = coreChart z 1 := congrFun e 1
  rw [e₀] at h
  rw [e₁] at hlt
  by_contra! hz2
  have h₂ := (sq_lt_one_iff_abs_lt_one _).2 hz2
  have h₃ : exp (coreChart z 0) * coreChart z 4 = 100 * z 2 := by
    refine (congrFun hm 2).trans ?_
    show coreHeight (z 2) = _
    rw [coreHeight, heightWeight_eq_one (by linarith), one_mul, sub_self, zero_mul, add_zero]
  have h₄ := hv.2
  rw [lowerRise_eq_zero (by linarith), upperRise_eq_zero (by linarith), zero_pow two_ne_zero,
    zero_add, zero_add] at h₄
  rw [← h₃, mul_pow, h₄, mul_one] at h₂
  nlinarith [one_le_exp h]

/-! ### The strands and beads under a point -/

/-- Over a strand the map is that of the disc. -/
theorem filledPlace_eq_capPlace {v : GapStrand len} {t : ℝ} (ht : t ∈ Set.Ioo (-2 : ℝ) 2)
    (hq : coreLine q = strandPoint v t) (h : 1 ≤ |100 * gapVector q 2|) (h₁ : cutPosition q 1 < 1) :
    filledPlace q = capPlace v (diskPart (cutPosition q)) ∧
      filledScale q = capScale (diskPart (cutPosition q)) := by
  obtain ⟨a₀, a₁⟩ := gapVector_across h₁
  set o := gapVector q 2 with ho
  have hoq : q 2 = 4 * (round (q 2 / 4) : ℝ) + o := by
    change q 2 = 4 * (round (q 2 / 4) : ℝ) + (q 2 - 4 * (round (q 2 / 4) : ℝ))
    ring
  obtain ⟨o₀, o₁⟩ := abs_le.1 (abs_sub_round (q 2 / 4))
  have e₂ : q 2 = 4 * ((v.2 : ℕ) : ℝ) - 2 + t := congrFun hq 2
  obtain ⟨ht₀, ht₁⟩ := ht
  have key : q 2 - o - 2 + 4 * smoothTransition ((1 + 300 * o) / 2) = 4 * ((v.2 : ℕ) : ℝ) - 2 ∧
      deriv smoothTransition ((1 + 300 * o) / 2) = 0 := by
    rcases le_abs.1 h with h | h
    · have h4 : smoothTransition =ᶠ[𝓝 ((1 + 300 * o) / 2)] fun _ => 1 :=
        Filter.mem_of_superset (Ioi_mem_nhds (show 1 < (1 + 300 * o) / 2 by linarith)) fun t ht =>
          smoothTransition.one_of_one_le (le_of_lt ht)
      refine ⟨?_, by rw [h4.deriv_eq, deriv_const]⟩
      have h5 : |(round (q 2 / 4) : ℝ) + 1 - ((v.2 : ℕ) : ℝ)| < 1 := by
        rw [abs_lt]
        constructor <;> linarith
      have h6 : |round (q 2 / 4) + 1 - ((v.2 : ℕ) : ℤ)| < 1 := by exact_mod_cast h5
      have h7 : (round (q 2 / 4) : ℝ) + 1 = ((v.2 : ℕ) : ℝ) := by
        exact_mod_cast sub_eq_zero.1 (Int.abs_lt_one_iff.1 h6)
      rw [h4.self_of_nhds]
      linarith
    · have h4 : smoothTransition =ᶠ[𝓝 ((1 + 300 * o) / 2)] fun _ => 0 :=
        Filter.mem_of_superset (Iio_mem_nhds (show (1 + 300 * o) / 2 < 0 by linarith)) fun t ht =>
          smoothTransition.zero_of_nonpos (le_of_lt ht)
      refine ⟨?_, by rw [h4.deriv_eq, deriv_const]⟩
      have h5 : |(round (q 2 / 4) : ℝ) - ((v.2 : ℕ) : ℝ)| < 1 := by
        rw [abs_lt]
        constructor <;> linarith
      have h6 : |round (q 2 / 4) - ((v.2 : ℕ) : ℤ)| < 1 := by exact_mod_cast h5
      have h7 : (round (q 2 / 4) : ℝ) = ((v.2 : ℕ) : ℝ) := by
        exact_mod_cast sub_eq_zero.1 (Int.abs_lt_one_iff.1 h6)
      rw [h4.self_of_nhds]
      linarith
  constructor <;> funext i <;> fin_cases i
  · exact congrArg₂ (· + ·) (congrFun hq 0) a₀
  · exact congrArg₂ (· + ·) (congrFun hq 1) a₁
  · exact key.1
  · rfl
  · rfl
  · show 6 * (deriv smoothTransition ((1 + 300 * o) / 2) * _) = 0
    rw [key.2, zero_mul, mul_zero]

/-- Near a bead the map is that of the ball. -/
theorem filledPlace_eq_ballPlace {e : GapBead len} (h₀ : cutPosition q 0 < 1)
    (h₁ : cutPosition q 1 < 1) (he : regionCollapse 1 q = beadPoint e) :
    filledPlace q = ballPlace e (cutPosition q) ∧ filledScale q = ballScale (cutPosition q) := by
  obtain ⟨a₀, a₁⟩ := gapVector_across h₁
  obtain ⟨-, -, hm, hc⟩ := cutPosition_of_lt_bead h₀
  have a₂ : exp (cutPosition q 0) * cutPosition q 6 = 100 * gapVector q 2 := congrFun hm 2
  have a₃ : 300 * gapVector q 2 = 3 * (exp (cutPosition q 0) * cutPosition q 6) := by linarith
  rw [hc] at he
  constructor <;> funext i <;> fin_cases i
  · exact congrArg₂ (· + ·) (congrFun he 0) a₀
  · exact congrArg₂ (· + ·) (congrFun he 1) a₁
  · show q 2 - gapVector q 2 - 2 + 4 * smoothTransition ((1 + 300 * gapVector q 2) / 2) = _
    rw [a₃]
    exact congrArg (fun x => x - 2 + 4 * _) (congrFun he 2)
  · rfl
  · rfl
  · show 6 * (deriv smoothTransition ((1 + 300 * gapVector q 2) / 2) * _) = _
    rw [a₃]
    rfl

/-! ### The picture -/

/-- The pictures on the discs of the strands and on the balls of the beads come from the map. -/
theorem mem_filledPicture_of_mem {z : PicturePoint l}
    (h : z ∈ fillPicture (cutGraphs len l 2) (cutGraphs len l 3)) : z ∈ filledPicture l := by
  rcases h with ⟨zS, hS, s, ⟨hs, hs₀, hs₁⟩, h0, e₁, e₂⟩ |
    ⟨⟨zS, hS, s, ⟨hs, hs', hs₀, hs₁⟩, h0, e₁, e₂⟩, -⟩
  · obtain ⟨⟨⟨y, p, x⟩, w⟩, φ⟩ := zS
    obtain ⟨v, t, c, ht, hr, f₁, -, rfl⟩ := mem_cutGraphs_two_iff.1 hS
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 f₁
    obtain ⟨q, h₁, hq, rfl⟩ := exists_position_strand (v := v) (t := t) h0 (by linarith)
    obtain ⟨a₀, a₁⟩ := gapVector_across h₁
    have b₀ : |400 * gapVector q 0| < 1 := a₀.symm ▸ hs₀
    have b₁ : |400 * gapVector q 1| < 1 := a₁.symm ▸ hs₁
    have hp := strandPart_position h₁ hq
    have hr' : 0 ≤ cutPosition q 0 := hr.trans_eq (congrFun (congrArg Prod.fst hp) 0).symm
    obtain ⟨k₁, k₂⟩ := filledPlace_eq_capPlace ht hq (one_le_abs_height b₀ b₁ hr') h₁
    refine ⟨q, b₀, b₁, ?_, ?_, ?_⟩
    · rw [e₁, extendZero_eq_add (cutPosition_of_lt_strand h₁).2.2.2.1 (regionCollapse 1 q), hp]
    · rw [e₁]
      exact (congrArg Prod.snd hp).symm
    · rw [e₂, k₁, k₂]
  · obtain ⟨⟨⟨y, p, x⟩, w⟩, φ⟩ := zS
    obtain ⟨e, f₁, -, rfl⟩ := mem_cutGraphs_three_iff.1 hS
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 f₁
    obtain ⟨q, rfl, hq⟩ := exists_cutPosition_eq_of_ball (gapVector_beadPoint e) hs h0
    have h₁ : cutPosition q 1 < 1 := by linarith
    obtain ⟨a₀, a₁⟩ := gapVector_across h₁
    obtain ⟨k₁, k₂⟩ := filledPlace_eq_ballPlace hs h₁ hq
    refine ⟨q, a₀.symm ▸ hs₀, a₁.symm ▸ hs₁, ?_, ?_, ?_⟩
    · rw [e₁, ← extend_val_eq_extendZero]
      exact zero_add _
    · rw [e₁, hq]
    · rw [e₂, k₁, k₂]

/-- **The picture on the filled cut region** is that of the map. -/
theorem mem_filledPicture_iff {z : PicturePoint l} (hq : z.1.2.1 ∈ labelledRegion len) :
    z ∈ filledPicture l ↔ z ∈ fillPicture (cutGraphs len l 2) (cutGraphs len l 3) := by
  refine ⟨?_, mem_filledPicture_of_mem⟩
  rintro ⟨q, b₀, b₁, e₁, e₂, e₃⟩
  have hlt := cutPosition_one_lt b₀ b₁
  have h₁ : cutPosition q 1 < 1 := by linarith
  obtain ⟨a₀, a₁⟩ := gapVector_across h₁
  rw [e₂] at hq
  rcases le_total 0 (cutPosition q 0) with h | h
  · obtain ⟨v, t, ht, hv⟩ := exists_coreLine_eq h₁ h hq
    have hp := strandPart_position h₁ hv
    obtain ⟨k₁, k₂⟩ := filledPlace_eq_capPlace ht hv (one_le_abs_height b₀ b₁ h) h₁
    refine Or.inl ⟨(((extendZero 7 (strandCurve v t).1, (strandCurve v t).2, z.1.2.2), _),
      ⟨WithTopology.toTopology ⊥ v, _⟩), mem_cutGraphs_two_iff.2 ⟨v, t, 0, ht,
        h.trans_eq (congrFun (congrArg Prod.fst hp) 0), rfl, rfl, rfl⟩,
      diskPart (cutPosition q), ⟨hlt, a₀ ▸ b₀, a₁ ▸ b₁⟩, capEquation_diskPart h₁, ?_, ?_⟩
    · refine Prod.ext (e₁.trans ?_) (Prod.ext (e₂.trans (congrArg Prod.snd hp)) rfl)
      rw [extendZero_eq_add (cutPosition_of_lt_strand h₁).2.2.2.1 (regionCollapse 1 q), hp]
    · rw [e₃, k₁, k₂]
  · have h₀ : cutPosition q 0 < 1 := by linarith
    obtain ⟨-, -, -, hc⟩ := cutPosition_of_lt_bead h₀
    obtain ⟨e, he⟩ := exists_beadPoint_eq (c := regionCollapse 1 q)
      (hc ▸ funext fun i => gapOffset_sub_self (q i)) hq
    obtain ⟨k₁, k₂⟩ := filledPlace_eq_ballPlace h₀ h₁ he.symm
    refine Or.inr ⟨⟨(((0, beadPoint e, z.1.2.2), 0), ⟨WithTopology.toTopology ⊥ e, 0⟩),
      mem_cutGraphs_three_iff.2 ⟨e, rfl, rfl, rfl⟩, cutPosition q,
      ⟨h₀, hlt, a₀ ▸ b₀, a₁ ▸ b₁⟩, ballEquation_cutPosition h₀, ?_, ?_⟩, ?_⟩
    · refine Prod.ext (e₁.trans ?_) (Prod.ext (e₂.trans he.symm) rfl)
      rw [← extend_val_eq_extendZero]
      exact (zero_add _).symm
    · rw [e₃, k₁, k₂]
    · rw [e₁]
      exact h

end Supplements
