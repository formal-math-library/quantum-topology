/-
The crossing of the two legs of a picture at the bottom of the box.
-/
import Canon.Lemmas.Skein.BigonWallPicture.Legs
import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Lemmas.Analysis.Staircase

/-!
# The crossing of two legs

The legs `Skein.Bigon.legPt e` over two points `e₀`, `e₁` of a wall whose second coordinates and
heights are in opposite orders (`e₁.1 < e₀.1` and `e₀.2 < e₁.2`) cross exactly once in the
diagram, in the zone `1/18 < z < 1/9` where the cut-off `Skein.Bigon.boxCut` goes from `1` to
`0`: below the crossing the leg over `e₀` is on the left, above it on the right.  At the
crossing the leg over `e₀` has the larger slope and is the farther one.

## Main statements

* `Skein.Bigon.hasDerivAt_legPt`: the velocity of a leg.
* `Skein.Bigon.exists_boxCut_eq`: the level near the bottom where the cut-off has a given value
  strictly between `0` and `1`, with the order of the values on its two sides.
* `Skein.Bigon.exists_crossLevel`: the crossing level of two crossed legs.
* `Skein.Bigon.IsOrdered.of_crossed`, `Skein.Bigon.IsOrdered.legPt_fst_lt_crossed`: a list which
  is in order after the exchange of the second coordinates of two neighbours; the legs before
  the two are on their left at every level, the legs after them on their right.
-/

open Set
open scoped ContDiff

noncomputable section

namespace Skein.Bigon

/-! ### The velocity of a leg -/

/-- The velocity of the leg over `e` at the level `z`. -/
theorem hasDerivAt_legPt (e : ℝ × ℝ) (z : ℝ) :
    HasDerivAt (legPt e)
      (deriv boxCut z * (boxSigmoid e.2 - boxSigmoid e.1), deriv boxCut z * boxTanh e.2, 1) z := by
  have hc : HasDerivAt boxCut (deriv boxCut z) z :=
    (contDiff_boxCut.differentiable (by simp)).differentiableAt.hasDerivAt
  have h1 : HasDerivAt (fun z => (1 - boxCut z) * boxSigmoid e.1 + boxCut z * boxSigmoid e.2)
      (deriv boxCut z * (boxSigmoid e.2 - boxSigmoid e.1)) z := by
    have h := ((hc.const_sub 1).mul_const (boxSigmoid e.1)).add (hc.mul_const (boxSigmoid e.2))
    have e' : deriv boxCut z * (boxSigmoid e.2 - boxSigmoid e.1) =
        -deriv boxCut z * boxSigmoid e.1 + deriv boxCut z * boxSigmoid e.2 := by ring
    rw [e']
    exact h
  have h2 : HasDerivAt (fun z => -((1 - boxCut z) * boxTanh e.2))
      (deriv boxCut z * boxTanh e.2) z := by
    have h := ((hc.const_sub 1).mul_const (boxTanh e.2)).neg
    have e' : deriv boxCut z * boxTanh e.2 = -(-deriv boxCut z * boxTanh e.2) := by ring
    rw [e']
    exact h
  exact h1.prodMk (h2.prodMk (hasDerivAt_id z))

/-- The difference of the first coordinates of two legs at a level. -/
theorem legPt_fst_sub (e e' : ℝ × ℝ) (z : ℝ) :
    (legPt e z).1 - (legPt e' z).1 =
      (1 - boxCut z) * (boxSigmoid e.1 - boxSigmoid e'.1) +
        boxCut z * (boxSigmoid e.2 - boxSigmoid e'.2) := by
  show (1 - boxCut z) * boxSigmoid e.1 + boxCut z * boxSigmoid e.2 -
    ((1 - boxCut z) * boxSigmoid e'.1 + boxCut z * boxSigmoid e'.2) = _
  ring

/-! ### The cut-off near the bottom -/

/-- Up to the level `8/9` the cut-off is one minus a smooth transition. -/
theorem boxCut_of_le_eight_ninths {z : ℝ} (hz : z ≤ 8 / 9) :
    boxCut z = 1 - Real.smoothTransition (18 * z - 1) := by
  rw [boxCut, Real.smoothTransition.zero_of_nonpos (x := 18 * z - 16) (by linarith), add_zero]

/-- **The level of a value of the cut-off near the bottom.**  A value `r` strictly between `0`
and `1` is taken by the cut-off at a level `zc` between `1/18` and `1/9`, where its derivative is
negative; below `zc` the cut-off is larger than `r`, and from `zc` up to `8/9` it is smaller. -/
theorem exists_boxCut_eq {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    ∃ zc ∈ Ioo (1 / 18 : ℝ) (1 / 9), boxCut zc = r ∧ deriv boxCut zc < 0 ∧
      (∀ z < zc, r < boxCut z) ∧ ∀ z, zc < z → z ≤ 8 / 9 → boxCut z < r := by
  have hivt : Ioo (Real.smoothTransition 0) (Real.smoothTransition 1) ⊆
      Real.smoothTransition '' Ioo (0 : ℝ) 1 :=
    intermediate_value_Ioo zero_le_one Real.smoothTransition.continuous.continuousOn
  rw [Real.smoothTransition.zero, Real.smoothTransition.one] at hivt
  obtain ⟨u, ⟨hu0, hu1⟩, hu⟩ := hivt (show 1 - r ∈ Ioo (0 : ℝ) 1 from ⟨by linarith, by linarith⟩)
  have hzc : 18 * ((u + 1) / 18) - 1 = u := by ring
  refine ⟨(u + 1) / 18, ⟨by linarith, by linarith⟩, ?_, ?_, fun z hz => ?_, fun z hz hz' => ?_⟩
  · rw [boxCut_of_le_eight_ninths (by linarith), hzc, hu]
    ring
  · have hS : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition u)
        (18 * ((u + 1) / 18) - 1) := by
      rw [hzc]
      exact (Real.smoothTransition.contDiff.differentiable (n := ∞) (by simp)).differentiableAt
        |>.hasDerivAt
    have hlin : HasDerivAt (fun z : ℝ => 18 * z - 1) 18 ((u + 1) / 18) := by
      have h := ((hasDerivAt_id ((u + 1) / 18)).const_mul (18 : ℝ)).sub_const 1
      simpa using h
    have hd : HasDerivAt (fun z : ℝ => 1 - Real.smoothTransition (18 * z - 1))
        (-(deriv Real.smoothTransition u * 18)) ((u + 1) / 18) :=
      (HasDerivAt.comp (h := fun z : ℝ => 18 * z - 1) ((u + 1) / 18) hS hlin).const_sub 1
    have heq : boxCut =ᶠ[nhds ((u + 1) / 18)]
        fun z : ℝ => 1 - Real.smoothTransition (18 * z - 1) := by
      filter_upwards [Iio_mem_nhds (show (u + 1) / 18 < 8 / 9 by linarith)] with z hz
      exact boxCut_of_le_eight_ninths (le_of_lt hz)
    rw [(hd.congr_of_eventuallyEq heq).deriv]
    have := Real.deriv_smoothTransition_pos hu0 hu1
    linarith
  · rw [boxCut_of_le_eight_ninths (by linarith)]
    have hlt : Real.smoothTransition (18 * z - 1) < 1 - r := by
      rcases le_or_gt (18 * z - 1) 0 with h | h
      · rw [Real.smoothTransition.zero_of_nonpos h]
        linarith
      · rw [← hu]
        exact Real.smoothTransition_lt_of_lt h.le hu1.le (by linarith)
    linarith
  · rw [boxCut_of_le_eight_ninths hz']
    have hlt : 1 - r < Real.smoothTransition (18 * z - 1) := by
      rcases le_or_gt 1 (18 * z - 1) with h | h
      · rw [Real.smoothTransition.one_of_one_le h]
        linarith
      · rw [← hu]
        exact Real.smoothTransition_lt_of_lt hu0.le h.le (by linarith)
    linarith

/-! ### The crossing of two legs -/

/-- **The crossing level of two crossed legs.**  Let the point `e₀` of a wall have the larger
second coordinate and the smaller height than the point `e₁`.  Then the legs over `e₀` and `e₁`
lie over the same point of the plane at exactly one level `zc` up to `8/9`, which lies between
`1/18` and `1/9`: below `zc` the leg over `e₀` is on the left, above `zc` on the right.  At the
level `zc` the leg over `e₀` is the farther one and has the larger slope. -/
theorem exists_crossLevel {e₀ e₁ : ℝ × ℝ} (h₁ : e₁.1 < e₀.1) (h₂ : e₀.2 < e₁.2) :
    ∃ zc ∈ Ioo (1 / 18 : ℝ) (1 / 9), (legPt e₀ zc).1 = (legPt e₁ zc).1 ∧
      (∀ z < zc, (legPt e₀ z).1 < (legPt e₁ z).1) ∧
      (∀ z, zc < z → z ≤ 8 / 9 → (legPt e₁ z).1 < (legPt e₀ z).1) ∧
      (legPt e₁ zc).2.1 < (legPt e₀ zc).2.1 ∧
      (deriv (legPt e₁) zc).1 < (deriv (legPt e₀) zc).1 := by
  have hA : 0 < boxSigmoid e₀.1 - boxSigmoid e₁.1 := sub_pos.2 (strictMono_boxSigmoid h₁)
  have hB : 0 < boxSigmoid e₁.2 - boxSigmoid e₀.2 := sub_pos.2 (strictMono_boxSigmoid h₂)
  set A := boxSigmoid e₀.1 - boxSigmoid e₁.1 with hAdef
  set B := boxSigmoid e₁.2 - boxSigmoid e₀.2 with hBdef
  have hAB : 0 < A + B := add_pos hA hB
  obtain ⟨zc, hzc, hc, hd, hlo, hhi⟩ := exists_boxCut_eq (r := A / (A + B)) (div_pos hA hAB)
    ((div_lt_one hAB).2 (by linarith))
  have hdiff : ∀ z, (legPt e₀ z).1 - (legPt e₁ z).1 = A - boxCut z * (A + B) := fun z => by
    rw [legPt_fst_sub, hAdef, hBdef]
    ring
  have hr : A / (A + B) * (A + B) = A := div_mul_cancel₀ A hAB.ne'
  refine ⟨zc, hzc, ?_, fun z hz => ?_, fun z hz hz' => ?_, ?_, ?_⟩
  · have h := hdiff zc
    rw [hc, hr, sub_self] at h
    exact sub_eq_zero.1 h
  · have h := hdiff z
    have h3 := mul_lt_mul_of_pos_right (hlo z hz) hAB
    rw [hr] at h3
    linarith
  · have h := hdiff z
    have h3 := mul_lt_mul_of_pos_right (hhi z hz hz') hAB
    rw [hr] at h3
    linarith
  · show -((1 - boxCut zc) * boxTanh e₁.2) < -((1 - boxCut zc) * boxTanh e₀.2)
    have h3 : 0 < 1 - boxCut zc := by
      rw [hc]
      exact sub_pos.2 ((div_lt_one hAB).2 (by linarith))
    exact neg_lt_neg (mul_lt_mul_of_pos_left (strictMono_boxTanh h₂) h3)
  · rw [(hasDerivAt_legPt e₁ zc).deriv, (hasDerivAt_legPt e₀ zc).deriv]
    show deriv boxCut zc * (boxSigmoid e₁.2 - boxSigmoid e₁.1) <
      deriv boxCut zc * (boxSigmoid e₀.2 - boxSigmoid e₀.1)
    refine mul_lt_mul_of_neg_left ?_ hd
    rw [hAdef, hBdef] at hAB
    linarith

/-! ### Lists with two crossed neighbours -/

/-- A list which is in order after the exchange of the second coordinates of the two neighbours
`e₀`, `e₁`: without the two it is in order, the two are crossed, the points before them are
smaller than both and the points after them larger than both. -/
theorem IsOrdered.of_crossed {E₀ E₁ : List (ℝ × ℝ)} {e₀ e₁ : ℝ × ℝ}
    (hE : IsOrdered (E₀ ++ (e₁.1, e₀.2) :: (e₀.1, e₁.2) :: E₁)) :
    IsOrdered (E₀ ++ E₁) ∧ e₁.1 < e₀.1 ∧ e₀.2 < e₁.2 ∧
      (∀ e ∈ E₀, e.1 < e₁.1 ∧ e.2 < e₀.2) ∧ ∀ e ∈ E₁, e₀.1 < e.1 ∧ e₁.2 < e.2 := by
  obtain ⟨h0, h1, h01⟩ := List.pairwise_append.1 hE
  obtain ⟨ha, h2⟩ := List.pairwise_cons.1 h1
  obtain ⟨hb, h3⟩ := List.pairwise_cons.1 h2
  refine ⟨List.pairwise_append.2 ⟨h0, h3, fun x hx y hy =>
    h01 x hx y (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy))⟩,
    (ha _ List.mem_cons_self).1, (ha _ List.mem_cons_self).2,
    fun e he => h01 e he _ List.mem_cons_self, fun e he => hb e he⟩

/-- At every level the legs over the points before two crossed neighbours are on the left of
the two crossed legs, and the legs over the points after them are on their right. -/
theorem IsOrdered.legPt_fst_lt_crossed {E₀ E₁ : List (ℝ × ℝ)} {e₀ e₁ : ℝ × ℝ}
    (hE : IsOrdered (E₀ ++ (e₁.1, e₀.2) :: (e₀.1, e₁.2) :: E₁)) (z : ℝ) :
    (∀ e ∈ E₀, (legPt e z).1 < (legPt e₀ z).1 ∧ (legPt e z).1 < (legPt e₁ z).1) ∧
      ∀ e ∈ E₁, (legPt e₀ z).1 < (legPt e z).1 ∧ (legPt e₁ z).1 < (legPt e z).1 := by
  obtain ⟨-, h₁, h₂, hl, hr⟩ := hE.of_crossed
  refine ⟨fun e he => ⟨?_, ?_⟩, fun e he => ⟨?_, ?_⟩⟩
  · exact legPt_fst_lt ((hl e he).1.trans h₁) (hl e he).2 z
  · exact legPt_fst_lt (hl e he).1 ((hl e he).2.trans h₂) z
  · exact legPt_fst_lt (hr e he).1 (h₂.trans (hr e he).2) z
  · exact legPt_fst_lt (h₁.trans (hr e he).1) (hr e he).2 z

end Skein.Bigon
