/-
Numberings of the complement of a union of two transverse diagrams.
-/
import Canon.Lemmas.MarkedSurface.Numbering.Models
import Canon.Lemmas.MarkedSurface.Numbering.Sweep
import Canon.Lemmas.MarkedSurface.RoundCircle

/-!
# Numberings of a union of two transverse diagrams

Let `K₁` and `K₂` be closed subsets of a surface that meet transversally.  The sum of a numbering
of the complement of `K₁` and one of the complement of `K₂`, set to `0` on `K₁ ∪ K₂`, is a
numbering of the complement of `K₁ ∪ K₂` (`MarkedSurface.isNumberingAt_union`): across a strand of
`K₁` off `K₂` only the first summand jumps, and around a common point the four sums of the two
values of the first with the two values of the second exhaust `ZMod 3`.

On the closed unit disc with marked points on the unit circle every numbering of the complement
of `K₁ ∪ K₂` is such a sum in exactly one way, so that weighted counts of numberings are
multiplicative (`MarkedSurface.sum_numbering_union`).  A *splitting* of a numbering `χ` is a pair
of functions that are numberings for `K₁` and `K₂` and add up to `χ`
(`MarkedSurface.IsSplittingAt`).  Splittings exist near every point that is not a common marked
point (`MarkedSurface.exists_isSplittingAt_nhds`); two splittings over a set that is preconnected
off the finitely many common points differ by a constant moved from one component to the other
(`MarkedSurface.exists_shift_of_isSplittingAt`); and the local splittings are glued along the
segments from the base point (`MarkedSurface.exists_isSplittingAt_disc`).
-/

open Topology Filter Set

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] {M K K₁ K₂ : Set S} {χ χ₁ χ₂ : S → ZMod 3}

/-- The model function of the line takes its first value above the line. -/
theorem lineModel_of_pos {c c' : ZMod 3} {u : ℂ} (h : 0 < u.im) : lineModel c c' u = c := by
  unfold lineModel
  rw [if_neg h.ne', if_pos h]

/-- The model function of the line takes its second value below the line. -/
theorem lineModel_of_neg {c c' : ZMod 3} {u : ℂ} (h : u.im < 0) : lineModel c c' u = c' := by
  unfold lineModel
  rw [if_neg h.ne, if_neg (not_lt.2 h.le)]

/-- The model function of the line vanishes on the line. -/
theorem lineModel_of_eq {c c' : ZMod 3} {u : ℂ} (h : u.im = 0) : lineModel c c' u = 0 := by
  unfold lineModel
  rw [if_pos h]

/-- **The values of a numbering along a line.**  Let `K` be the real line in a chart `e` whose
image contains the convex open neighbourhood `W` of the origin, the centre of the chart not
being marked.  A numbering of the complement of `K` is in the chart, over `W`, the model function
of two different values. -/
theorem exists_line_pattern (e : OpenPartialHomeomorph S ℂ) {W : Set ℂ} (hW : IsOpen W)
    (hWc : Convex ℝ W) (h0 : (0 : ℂ) ∈ W) (hWt : W ⊆ e.target)
    (hK : ∀ w ∈ e.source, (w ∈ K ↔ (e w).im = 0)) (hM : e.symm 0 ∉ M)
    (hχ : ∀ w ∈ e.source, e w ∈ W → IsNumberingAt M K χ w) :
    ∃ c c' : ZMod 3, c ≠ c' ∧ ∀ w ∈ e.source, e w ∈ W → χ w = lineModel c c' (e w) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hW 0 h0
  set t : ℝ := ε / 2 with ht
  have ht0 : 0 < t := by positivity
  have hs : ∀ σ : ℝ, |σ| = 1 → (⟨0, σ * t⟩ : ℂ) ∈ W := fun σ hσ =>
    hball (mem_ball_of_abs_re_add_abs_im_lt (by
      simp only [sub_zero, abs_zero, zero_add]
      rw [abs_mul, hσ, one_mul, abs_of_pos ht0]
      linarith))
  have hq : ∀ σ : ℝ, |σ| = 1 → ∀ w ∈ e.source, e w ∈ W → 0 < σ * (e w).im →
      χ w = χ (e.symm ⟨0, σ * t⟩) := by
    intro σ hσ w hw hwW h1
    have hst := hWt (hs σ hσ)
    refine eq_of_isNumberingAt_chart e (A := {u : ℂ | u.im = 0})
      (((convex_setOf_lt_re_im 0 σ 0).inter hWc).isPreconnected) (inter_subset_right.trans hWt) hK
      ?_ (fun y hy hyQ => hχ y hy hyQ.2) hw ⟨?_, hwW⟩ (e.map_target hst) ?_
    · rintro u ⟨hu1, -⟩ hu
      rw [mem_ofPred_eq] at hu hu1
      rw [hu, mul_zero, zero_mul, add_zero] at hu1
      exact lt_irrefl _ hu1
    · rw [mem_ofPred_eq, zero_mul, zero_add]
      exact h1
    · rw [e.right_inv hst]
      refine ⟨?_, hs σ hσ⟩
      have hσσ : σ * σ = 1 := by rw [← sq, ← sq_abs, hσ, one_pow]
      change 0 < 0 * 0 + σ * (σ * t)
      rw [zero_mul, zero_add, ← mul_assoc, hσσ, one_mul]
      exact ht0
  have h1 : |(1 : ℝ)| = 1 := abs_one
  have hm1 : |(-1 : ℝ)| = 1 := by rw [abs_neg, abs_one]
  set c := χ (e.symm ⟨0, 1 * t⟩) with hc
  set c' := χ (e.symm ⟨0, -1 * t⟩) with hc'
  have hmodel : ∀ w ∈ e.source, e w ∈ W → χ w = lineModel c c' (e w) := by
    intro w hw hwW
    rcases lt_trichotomy (e w).im 0 with him | him | him
    · rw [lineModel_of_neg him]
      exact hq (-1) hm1 w hw hwW (by linarith)
    · rw [lineModel_of_eq him]
      exact (hχ w hw hwW).1 ((hK w hw).2 him)
    · rw [lineModel_of_pos him]
      exact hq 1 h1 w hw hwW (by linarith)
  refine ⟨c, c', fun hcc => ?_, hmodel⟩
  have hz₀ : e.symm 0 ∈ e.source := e.map_target (hWt h0)
  have hez₀ : e (e.symm 0) = 0 := e.right_inv (hWt h0)
  refine (hχ _ hz₀ (by rwa [hez₀])).not_eventually_const ((hK _ hz₀).2 (by rw [hez₀]; rfl)) hM
    ⟨c, ?_⟩
  filter_upwards [e.open_source.mem_nhds hz₀,
    (e.continuousAt hz₀).preimage_mem_nhds (hW.mem_nhds (by rwa [hez₀]))] with w hw hwW hwK
  rw [hmodel w hw hwW]
  rcases lt_or_gt_of_ne (fun h => hwK ((hK w hw).2 h)) with him | him
  · rw [lineModel_of_neg him, hcc]
  · rw [lineModel_of_pos him]

/-- The four sums of two different elements of `ZMod 3` with two different elements exhaust
`ZMod 3`, and neighbouring sums are different. -/
theorem sum_pattern : ∀ a a' c c' : ZMod 3, a ≠ a' → c ≠ c' →
    a + c ≠ a + c' ∧ a + c' ≠ a' + c' ∧ a' + c' ≠ a' + c ∧ a' + c ≠ a + c ∧
      ∀ v, v = a + c ∨ v = a + c' ∨ v = a' + c' ∨ v = a' + c := by
  decide

open Classical in
/-- **The sum of two numberings.**  Let the closed sets `K₁` and `K₂` meet transversally.  The sum
of a numbering of the complement of `K₁` and a numbering of the complement of `K₂`, set to `0` on
`K₁ ∪ K₂`, satisfies the conditions of a numbering of the complement of `K₁ ∪ K₂` at every
point. -/
theorem isNumberingAt_union (hK₁ : IsClosed K₁) (hK₂ : IsClosed K₂) (ht : Transverse M K₁ K₂)
    (h₁ : ∀ w, IsNumberingAt M K₁ χ₁ w) (h₂ : ∀ w, IsNumberingAt M K₂ χ₂ w) (z : S) :
    IsNumberingAt M (K₁ ∪ K₂) (fun w => if w ∈ K₁ ∪ K₂ then 0 else χ₁ w + χ₂ w) z := by
  by_cases hz₁ : z ∈ K₁ <;> by_cases hz₂ : z ∈ K₂
  · -- a common point
    by_cases hzM : z ∈ M
    · exact ⟨fun _ => if_pos (Or.inl hz₁), fun h => absurd (Or.inl hz₁) h,
        fun _ h => absurd hzM h⟩
    obtain ⟨e, hze, hz0, he₁, he₂⟩ := ht.1 z ⟨hz₁, hz₂⟩ hzM
    rw [image_inter_source_eq_iff] at he₁ he₂
    have h0t : (0 : ℂ) ∈ e.target := hz0 ▸ e.map_source hze
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 e.open_target 0 h0t
    have hz' : e.symm 0 = z := by rw [← hz0, e.left_inv hze]
    obtain ⟨a, a', haa, hA⟩ := exists_line_pattern (M := M) (χ := χ₁) e Metric.isOpen_ball
      (convex_ball 0 r) (Metric.mem_ball_self hr) hball he₁ (hz' ▸ hzM) (fun w _ _ => h₁ w)
    -- the chart turned by a quarter
    set e' := e.transHomeomorph (Homeomorph.mulLeft₀ Complex.I Complex.I_ne_zero) with he'
    have he'w : ∀ w, e' w = Complex.I * e w := fun w => rfl
    have hnorm : ∀ u : ℂ, ‖Complex.I * u‖ = ‖u‖ := fun u => by
      rw [norm_mul, Complex.norm_I, one_mul]
    obtain ⟨c, c', hcc, hC⟩ := exists_line_pattern (M := M) (K := K₂) (χ := χ₂) e'
      Metric.isOpen_ball (convex_ball 0 r) (Metric.mem_ball_self hr) (fun u hu => by
        change Complex.I⁻¹ * u ∈ e.target
        refine hball ?_
        rw [mem_ball_zero_iff, norm_mul, norm_inv, Complex.norm_I, inv_one, one_mul]
        exact mem_ball_zero_iff.1 hu) (fun w hw => by
        rw [he'w, Complex.I_mul_im]
        exact he₂ w hw) (by
        change e.symm (Complex.I⁻¹ * 0) ∉ M
        rw [mul_zero, hz']
        exact hzM) (fun w _ _ => h₂ w)
    obtain ⟨p1, p2, p3, p4, pall⟩ := sum_pattern a a' c c' haa hcc
    refine IsNumberingAt.of_chart e hze (A := cross)
      (F := crossModel (a + c) (a + c') (a' + c') (a' + c)) (fun w hw => ?_) ?_
      (isNumberingAt_crossModel p1 p2 p3 p4 pall (e z))
    · rw [mem_union, he₁ w hw, he₂ w hw]
      exact or_comm
    · filter_upwards [e.open_source.mem_nhds hze,
        (e.continuousAt hze).preimage_mem_nhds (Metric.ball_mem_nhds (e z) hr)] with w hw hwW0
      have hwW : e w ∈ Metric.ball (0 : ℂ) r := hz0 ▸ hwW0
      have hwW' : e' w ∈ Metric.ball (0 : ℂ) r := by
        rw [he'w, mem_ball_zero_iff, hnorm]
        exact mem_ball_zero_iff.1 hwW
      have hA' := hA w hw hwW
      have hC' := hC w hw hwW'
      rw [he'w] at hC'
      by_cases hwK : w ∈ K₁ ∪ K₂
      · rw [if_pos hwK]
        have : (e w).re = 0 ∨ (e w).im = 0 := by
          rcases hwK with h | h
          · exact Or.inr ((he₁ w hw).1 h)
          · exact Or.inl ((he₂ w hw).1 h)
        unfold crossModel
        rw [if_pos this]
      · rw [if_neg hwK, hA', hC']
        have hre : (e w).re ≠ 0 := fun h => hwK (Or.inr ((he₂ w hw).2 h))
        have him : (e w).im ≠ 0 := fun h => hwK (Or.inl ((he₁ w hw).2 h))
        rcases lt_or_gt_of_ne hre with hre | hre <;> rcases lt_or_gt_of_ne him with him | him
        · rw [(crossModel_neg_neg hre him).2, lineModel_of_neg him,
            lineModel_of_neg (by rwa [Complex.I_mul_im])]
        · rw [(crossModel_neg_pos hre him).2, lineModel_of_pos him,
            lineModel_of_neg (by rwa [Complex.I_mul_im])]
        · rw [(crossModel_pos_neg hre him).2, lineModel_of_neg him,
            lineModel_of_pos (by rwa [Complex.I_mul_im])]
        · rw [(crossModel_pos_pos hre him).2, lineModel_of_pos him,
            lineModel_of_pos (by rwa [Complex.I_mul_im])]
  · -- a point of `K₁` off `K₂`
    obtain ⟨t, ht1, ht2, ht3⟩ := eventually_nhds_iff.1 ((h₂ z).2.1 hz₂)
    refine ((h₁ z).add_const hK₁ (χ₂ z)).congr (U := t ∩ K₂ᶜ) (ht2.inter hK₂.isOpen_compl)
      ⟨ht3, hz₂⟩ ?_ ?_
    · ext w
      constructor
      · rintro ⟨hw, hwU⟩
        exact ⟨Or.inl hw, hwU⟩
      · rintro ⟨hw | hw, hwU⟩
        · exact ⟨hw, hwU⟩
        · exact absurd hw hwU.2
    · rintro w ⟨hwt, hw₂⟩
      by_cases hw₁ : w ∈ K₁
      · rw [if_pos (show w ∈ K₁ ∪ K₂ from Or.inl hw₁), if_pos hw₁]
      · rw [if_neg (show w ∉ K₁ ∪ K₂ from fun h => h.elim hw₁ hw₂), if_neg hw₁, ht1 w hwt]
  · -- a point of `K₂` off `K₁`
    obtain ⟨t, ht1, ht2, ht3⟩ := eventually_nhds_iff.1 ((h₁ z).2.1 hz₁)
    refine ((h₂ z).add_const hK₂ (χ₁ z)).congr (U := t ∩ K₁ᶜ) (ht2.inter hK₁.isOpen_compl)
      ⟨ht3, hz₁⟩ ?_ ?_
    · ext w
      constructor
      · rintro ⟨hw, hwU⟩
        exact ⟨Or.inr hw, hwU⟩
      · rintro ⟨hw | hw, hwU⟩
        · exact absurd hw hwU.2
        · exact ⟨hw, hwU⟩
    · rintro w ⟨hwt, hw₁⟩
      by_cases hw₂ : w ∈ K₂
      · rw [if_pos (show w ∈ K₁ ∪ K₂ from Or.inr hw₂), if_pos hw₂]
      · rw [if_neg (show w ∉ K₁ ∪ K₂ from fun h => h.elim hw₁ hw₂), if_neg hw₂, ht1 w hwt,
          add_comm]
  · -- a point off both
    have hz : z ∉ K₁ ∪ K₂ := fun h => h.elim hz₁ hz₂
    refine isNumberingAt_of_notMem hz ?_
    filter_upwards [(h₁ z).2.1 hz₁, (h₂ z).2.1 hz₂, (hK₁.union hK₂).isOpen_compl.mem_nhds hz]
      with w hw1 hw2 hw
    rw [if_neg hw, if_neg hz, hw1, hw2]

/-! ### Splittings -/

/-- The conditions of a numbering at a point of a closed set `K` only involve the value at the
point and the values off `K` near the point. -/
theorem IsNumberingAt.congr_off {χ' : S → ZMod 3} {z : S} (h : IsNumberingAt M K χ z)
    (hK : IsClosed K) (hz : χ' z = χ z) (hχ : ∀ᶠ w in 𝓝 z, w ∉ K → χ' w = χ w) :
    IsNumberingAt M K χ' z := by
  refine ⟨fun hzK => hz.trans (h.1 hzK), fun hzK => ?_, fun hzK hzM => ?_⟩
  · filter_upwards [h.2.1 hzK, hχ, hK.isOpen_compl.mem_nhds hzK] with w hw hw' hwK
    rw [hw' hwK, hw, hz]
  · rcases h.2.2 hzK hzM with ⟨hl, hn⟩ | ⟨hx, hv⟩
    · refine Or.inl ⟨hl, ?_⟩
      rintro ⟨c, hc⟩
      refine hn ⟨c, ?_⟩
      filter_upwards [hc, hχ] with w hw hw' hwK
      rw [← hw' hwK]
      exact hw hwK
    · refine Or.inr ⟨hx, fun v => ?_⟩
      refine ((hv v).and_eventually hχ).mono ?_
      rintro w ⟨⟨hwK, hw⟩, hw'⟩
      exact ⟨hwK, by rw [hw' hwK, hw]⟩

/-- The pair of functions `F` is a *splitting* at `z` of the function `χ` along `K₁` and `K₂`:
its components satisfy at `z` the conditions of a numbering of the complement of `K₁` and of
`K₂`, and their sum at `z` is `χ z` if `z` lies off `K₁ ∪ K₂`. -/
def IsSplittingAt (M K₁ K₂ : Set S) (χ : S → ZMod 3) (F : S → ZMod 3 × ZMod 3) (z : S) : Prop :=
  IsNumberingAt M K₁ (fun w => (F w).1) z ∧ IsNumberingAt M K₂ (fun w => (F w).2) z ∧
    (z ∉ K₁ ∪ K₂ → χ z = (F z).1 + (F z).2)

open Classical in
/-- The pair of functions `F` with the constant `c` added to its first component off `K₁` and
subtracted from its second component off `K₂`. -/
noncomputable def shiftSplitting (K₁ K₂ : Set S) (c : ZMod 3) (F : S → ZMod 3 × ZMod 3) (w : S) :
    ZMod 3 × ZMod 3 :=
  (if w ∈ K₁ then (F w).1 else (F w).1 + c, if w ∈ K₂ then (F w).2 else (F w).2 - c)

/-- A splitting stays a splitting when a constant is moved from one component to the other. -/
theorem IsSplittingAt.shift {F : S → ZMod 3 × ZMod 3} {z : S} (h : IsSplittingAt M K₁ K₂ χ F z)
    (hK₁ : IsClosed K₁) (hK₂ : IsClosed K₂) (c : ZMod 3) :
    IsSplittingAt M K₁ K₂ χ (shiftSplitting K₁ K₂ c F) z := by
  classical
  refine ⟨(h.1.add_const hK₁ c).congr_off hK₁ ?_ (Eventually.of_forall fun w hw => ?_),
    (h.2.1.add_const hK₂ (-c)).congr_off hK₂ ?_ (Eventually.of_forall fun w hw => ?_),
    fun hz => ?_⟩
  · by_cases hz : z ∈ K₁
    · simp only [shiftSplitting]
      rw [if_pos hz, if_pos hz]
      exact h.1.1 hz
    · simp only [shiftSplitting]
      rw [if_neg hz, if_neg hz]
  · simp only [shiftSplitting]
    rw [if_neg hw, if_neg hw]
  · by_cases hz : z ∈ K₂
    · simp only [shiftSplitting]
      rw [if_pos hz, if_pos hz]
      exact h.2.1.1 hz
    · simp only [shiftSplitting]
      rw [if_neg hz, if_neg hz, sub_eq_add_neg]
  · simp only [shiftSplitting]
    rw [if_neg hw, if_neg hw, sub_eq_add_neg]
  · simp only [shiftSplitting]
    rw [if_neg (fun h1 => hz (Or.inl h1)), if_neg (fun h2 => hz (Or.inr h2)), h.2.2 hz]
    ring

/-- **Two splittings differ by a constant.**  On an open set `W` whose part off `K₁ ∩ K₂` is
preconnected, two splittings of the same function differ by moving a constant from one component
to the other. -/
theorem exists_shift_of_isSplittingAt {W : Set S} (hW : IsOpen W) (hK₁ : IsClosed K₁)
    (hK₂ : IsClosed K₂) (hconn : IsPreconnected (W \ (K₁ ∩ K₂))) {F G : S → ZMod 3 × ZMod 3}
    (hF : ∀ w ∈ W, IsSplittingAt M K₁ K₂ χ F w) (hG : ∀ w ∈ W, IsSplittingAt M K₁ K₂ χ G w) :
    ∃ c, ∀ w ∈ W, G w = shiftSplitting K₁ K₂ c F w := by
  classical
  set H : S → ZMod 3 := fun w => if w ∈ K₁ then (F w).2 - (G w).2 else (G w).1 - (F w).1 with hH
  have hHpos : ∀ w, w ∈ K₁ → H w = (F w).2 - (G w).2 := fun w hw => if_pos hw
  have hHneg : ∀ w, w ∉ K₁ → H w = (G w).1 - (F w).1 := fun w hw => if_neg hw
  have hF₁ : ∀ w ∈ W, w ∈ K₁ → (F w).1 = 0 := fun w hw hw₁ => (hF w hw).1.1 hw₁
  have hG₁ : ∀ w ∈ W, w ∈ K₁ → (G w).1 = 0 := fun w hw hw₁ => (hG w hw).1.1 hw₁
  have hF₂ : ∀ w ∈ W, w ∈ K₂ → (F w).2 = 0 := fun w hw hw₂ => (hF w hw).2.1.1 hw₂
  have hG₂ : ∀ w ∈ W, w ∈ K₂ → (G w).2 = 0 := fun w hw hw₂ => (hG w hw).2.1.1 hw₂
  have hsum : ∀ w ∈ W, w ∉ K₁ → w ∉ K₂ → (G w).1 - (F w).1 = (F w).2 - (G w).2 := by
    intro w hw hw₁ hw₂
    have h1 := (hF w hw).2.2 (fun h => h.elim hw₁ hw₂)
    have h2 := (hG w hw).2.2 (fun h => h.elim hw₁ hw₂)
    linear_combination h1 - h2
  have hloc : ∀ z ∈ W \ (K₁ ∩ K₂), ∀ᶠ w in 𝓝 z, H w = H z := by
    rintro z ⟨hzW, hzK⟩
    by_cases hz₁ : z ∈ K₁
    · have hz₂ : z ∉ K₂ := fun h => hzK ⟨hz₁, h⟩
      have e1 : ∀ᶠ w in 𝓝 z, (F w).2 = (F z).2 := (hF z hzW).2.1.2.1 hz₂
      have e2 : ∀ᶠ w in 𝓝 z, (G w).2 = (G z).2 := (hG z hzW).2.1.2.1 hz₂
      filter_upwards [e1, e2, hW.mem_nhds hzW, hK₂.isOpen_compl.mem_nhds hz₂]
        with w hFw hGw hwW hw₂
      rw [hHpos z hz₁]
      by_cases hw₁ : w ∈ K₁
      · rw [hHpos w hw₁, hFw, hGw]
      · rw [hHneg w hw₁, ← hFw, ← hGw]
        exact hsum w hwW hw₁ hw₂
    · have e1 : ∀ᶠ w in 𝓝 z, (F w).1 = (F z).1 := (hF z hzW).1.2.1 hz₁
      have e2 : ∀ᶠ w in 𝓝 z, (G w).1 = (G z).1 := (hG z hzW).1.2.1 hz₁
      filter_upwards [e1, e2, hK₁.isOpen_compl.mem_nhds hz₁] with w hFw hGw hw₁
      rw [hHneg z hz₁, hHneg w hw₁, hFw, hGw]
  by_cases hne : (W \ (K₁ ∩ K₂)).Nonempty
  · obtain ⟨z₀, hz₀⟩ := hne
    have key : ∀ w ∈ W, w ∉ K₁ ∩ K₂ → H w = H z₀ := fun w hw hwK =>
      eq_of_forall_eventually_eq hconn hloc ⟨hw, hwK⟩ hz₀
    refine ⟨H z₀, fun w hw => ?_⟩
    refine Prod.ext ?_ ?_
    · change (G w).1 = if w ∈ K₁ then (F w).1 else (F w).1 + H z₀
      by_cases hw₁ : w ∈ K₁
      · rw [if_pos hw₁, hF₁ w hw hw₁, hG₁ w hw hw₁]
      · rw [if_neg hw₁, ← key w hw (fun h => hw₁ h.1), hHneg w hw₁]
        ring
    · change (G w).2 = if w ∈ K₂ then (F w).2 else (F w).2 - H z₀
      by_cases hw₂ : w ∈ K₂
      · rw [if_pos hw₂, hF₂ w hw hw₂, hG₂ w hw hw₂]
      · rw [if_neg hw₂, ← key w hw (fun h => hw₂ h.2)]
        by_cases hw₁ : w ∈ K₁
        · rw [hHpos w hw₁]
          ring
        · rw [hHneg w hw₁, hsum w hw hw₁ hw₂]
          ring
  · refine ⟨0, fun w hw => ?_⟩
    have hwK : w ∈ K₁ ∩ K₂ := by
      by_contra h
      exact hne ⟨w, hw, h⟩
    refine Prod.ext ?_ ?_
    · change (G w).1 = if w ∈ K₁ then (F w).1 else (F w).1 + 0
      rw [if_pos hwK.1, hF₁ w hw hwK.1, hG₁ w hw hwK.1]
    · change (G w).2 = if w ∈ K₂ then (F w).2 else (F w).2 - 0
      rw [if_pos hwK.2, hF₂ w hw hwK.2, hG₂ w hw hwK.2]

/-- The four values of a numbering around a crossing are sums of two values with two values. -/
theorem cross_pattern_sum : ∀ q₁ q₂ q₃ q₄ : ZMod 3,
    (q₁ ≠ q₂ ∧ q₂ ≠ q₃ ∧ q₃ ≠ q₄ ∧ q₄ ≠ q₁ ∧ ∀ v, v = q₁ ∨ v = q₂ ∨ v = q₃ ∨ v = q₄) →
      q₂ = q₁ - q₄ + q₃ := by
  decide

/-- **Splittings exist locally.**  Let the closed sets `K₁` and `K₂` meet transversally on a
surface whose marked points have no planar chart.  Near a point that is not a common marked
point of `K₁` and `K₂`, a numbering of the complement of `K₁ ∪ K₂` has a splitting. -/
theorem exists_isSplittingAt_nhds (hK₁ : IsClosed K₁) (hK₂ : IsClosed K₂)
    (ht : Transverse M K₁ K₂) (hM : ∀ w ∈ M, ∀ e : OpenPartialHomeomorph S ℂ, w ∉ e.source)
    (hχ : ∀ w, IsNumberingAt M (K₁ ∪ K₂) χ w) {z : S} (hz : z ∉ K₁ ∩ K₂ ∩ M) :
    ∃ U ∈ 𝓝 z, ∃ F : S → ZMod 3 × ZMod 3, ∀ w ∈ U, IsSplittingAt M K₁ K₂ χ F w := by
  by_cases hz₁ : z ∈ K₁
  swap
  · refine ⟨K₁ᶜ, hK₁.isOpen_compl.mem_nhds hz₁, fun w => (0, χ w), fun w hw => ⟨?_, ?_, ?_⟩⟩
    · exact isNumberingAt_of_notMem hw (Eventually.of_forall fun _ => rfl)
    · refine (hχ w).congr hK₁.isOpen_compl hw ?_ (fun _ _ => rfl)
      ext y
      constructor
      · rintro ⟨hy | hy, hyU⟩
        · exact absurd hy hyU
        · exact ⟨hy, hyU⟩
      · rintro ⟨hy, hyU⟩
        exact ⟨Or.inr hy, hyU⟩
    · intro _
      exact (zero_add _).symm
  by_cases hz₂ : z ∈ K₂
  swap
  · refine ⟨K₂ᶜ, hK₂.isOpen_compl.mem_nhds hz₂, fun w => (χ w, 0), fun w hw => ⟨?_, ?_, ?_⟩⟩
    · refine (hχ w).congr hK₂.isOpen_compl hw ?_ (fun _ _ => rfl)
      ext y
      constructor
      · rintro ⟨hy | hy, hyU⟩
        · exact ⟨hy, hyU⟩
        · exact absurd hy hyU
      · rintro ⟨hy, hyU⟩
        exact ⟨Or.inl hy, hyU⟩
    · exact isNumberingAt_of_notMem hw (Eventually.of_forall fun _ => rfl)
    · intro _
      exact (add_zero _).symm
  have hzM : z ∉ M := fun h => hz ⟨⟨hz₁, hz₂⟩, h⟩
  obtain ⟨e, hze, hz0, he₁, he₂⟩ := ht.1 z ⟨hz₁, hz₂⟩ hzM
  rw [image_inter_source_eq_iff] at he₁ he₂
  have h0t : (0 : ℂ) ∈ e.target := hz0 ▸ e.map_source hze
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 e.open_target 0 h0t
  have heK : ∀ w ∈ e.source, (w ∈ K₁ ∪ K₂ ↔ e w ∈ cross) := fun w hw => by
    rw [mem_union, he₁ w hw, he₂ w hw]
    exact or_comm
  obtain ⟨q₁, q₂, q₃, q₄, h12, h23, h34, h41, hall, hq⟩ := exists_cross_pattern (M := M) (χ := χ) e
    Metric.isOpen_ball (convex_ball 0 r) (Metric.mem_ball_self hr) hball heK
    (fun w hw hwM => hM w hwM e hw) (fun w _ _ => hχ w)
  have hsum := cross_pattern_sum q₁ q₂ q₃ q₄ ⟨h12, h23, h34, h41, hall⟩
  set e' := e.transHomeomorph (Homeomorph.mulLeft₀ Complex.I Complex.I_ne_zero) with he'
  have he'w : ∀ w, e' w = Complex.I * e w := fun w => rfl
  refine ⟨e.source ∩ e ⁻¹' Metric.ball 0 r,
    (e.isOpen_inter_preimage Metric.isOpen_ball).mem_nhds ⟨hze, by
      rw [mem_preimage, hz0]
      exact Metric.mem_ball_self hr⟩,
    fun w => (lineModel (q₁ - q₄) 0 (e w), lineModel q₄ q₃ (Complex.I * e w)),
    fun w hw => ⟨?_, ?_, fun hwK => ?_⟩⟩
  · exact IsNumberingAt.of_chart e hw.1 (A := {u : ℂ | u.im = 0}) he₁
      (Eventually.of_forall fun _ => rfl)
      (isNumberingAt_lineModel (sub_ne_zero.2 (Ne.symm h41)) (e w))
  · refine IsNumberingAt.of_chart e' hw.1 (A := {u : ℂ | u.im = 0}) (fun y hy => ?_)
      (Eventually.of_forall fun _ => rfl) (isNumberingAt_lineModel (Ne.symm h34) (e' w))
    rw [mem_ofPred_eq, he'w, Complex.I_mul_im]
    exact he₂ y hy
  · change χ w = lineModel (q₁ - q₄) 0 (e w) + lineModel q₄ q₃ (Complex.I * e w)
    rw [hq w hw.1 hw.2]
    have hre : (e w).re ≠ 0 := fun h => hwK (Or.inr ((he₂ w hw.1).2 h))
    have him : (e w).im ≠ 0 := fun h => hwK (Or.inl ((he₁ w hw.1).2 h))
    rcases lt_or_gt_of_ne hre with hre | hre <;> rcases lt_or_gt_of_ne him with him | him
    · rw [(crossModel_neg_neg hre him).2, lineModel_of_neg him,
        lineModel_of_neg (by rwa [Complex.I_mul_im]), zero_add]
    · rw [(crossModel_neg_pos hre him).2, lineModel_of_pos him,
        lineModel_of_neg (by rwa [Complex.I_mul_im])]
      exact hsum
    · rw [(crossModel_pos_neg hre him).2, lineModel_of_neg him,
        lineModel_of_pos (by rwa [Complex.I_mul_im]), zero_add]
    · rw [(crossModel_pos_pos hre him).2, lineModel_of_pos him,
        lineModel_of_pos (by rwa [Complex.I_mul_im]), sub_add_cancel]

/-- Two closed sets that meet transversally, one of them compact, have finitely many common
points. -/
theorem Transverse.finite_inter (ht : Transverse M K₁ K₂) (hK₁ : IsCompact K₁)
    (hK₂ : IsClosed K₂) : (K₁ ∩ K₂).Finite := by
  have hloc : ∀ p ∈ K₁ ∩ K₂, ∃ U ∈ 𝓝 p, K₁ ∩ K₂ ∩ U ⊆ {p} := by
    intro p hp
    by_cases hpM : p ∈ M
    · obtain ⟨U, hU, h⟩ := ht.2 p hp hpM
      exact ⟨U, hU, h.subset⟩
    · obtain ⟨e, hpe, hp0, he₁, he₂⟩ := ht.1 p hp hpM
      rw [image_inter_source_eq_iff] at he₁ he₂
      refine ⟨e.source, e.open_source.mem_nhds hpe, ?_⟩
      rintro x ⟨⟨hx₁, hx₂⟩, hx⟩
      have h1 : (e x).im = 0 := (he₁ x hx).1 hx₁
      have h2 : (e x).re = 0 := (he₂ x hx).1 hx₂
      exact e.injOn hx hpe ((Complex.ext h2 h1).trans hp0.symm)
  choose! U hU hUp using hloc
  obtain ⟨t, htK, hcover⟩ := (hK₁.inter_right hK₂).elim_nhds_subcover U hU
  refine t.finite_toSet.subset fun y hy => ?_
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hcover hy)
  have h := hUp x (htK x hx) ⟨hy, hyx⟩
  rw [mem_singleton_iff] at h
  rw [h]
  exact hx

/-! ### Transverse diagrams on the closed disc -/

section disc

variable {M K₁ K₂ : Set (Metric.closedBall (0 : ℂ) 1)}
  {χ : Metric.closedBall (0 : ℂ) 1 → ZMod 3}

/-- A point of the unit circle that is not marked does not lie on a curve diagram on the closed
unit disc. -/
theorem IsCurveDiagram.notMem_of_norm_eq_one {K : Set (Metric.closedBall (0 : ℂ) 1)}
    (hK : IsCurveDiagram M K) {x : Metric.closedBall (0 : ℂ) 1} (hx : ‖(x : ℂ)‖ = 1)
    (hxM : x ∉ M) : x ∉ K := by
  intro hxK
  rcases hK.unmarked x hxK hxM with ⟨e, he, -⟩ | ⟨e, he, -⟩
  · exact not_exists_chart_closedBall_of_norm_eq_one hx ⟨e, he⟩
  · exact not_exists_chart_closedBall_of_norm_eq_one hx ⟨e, he⟩

/-- **Splittings exist on the disc.**  Let `K₁` and `K₂` be curve diagrams on the closed unit
disc, marked on the unit circle, that meet transversally.  A numbering of the complement of
`K₁ ∪ K₂` has a splitting at all points except the common marked points of `K₁` and `K₂`: the
local splittings are glued along the segments from a point of the unit circle. -/
theorem exists_isSplittingAt_disc (hM : ∀ x ∈ M, ‖(x : ℂ)‖ = 1) (hK₁ : IsCurveDiagram M K₁)
    (hK₂ : IsCurveDiagram M K₂) (ht : Transverse M K₁ K₂) {b : Metric.closedBall (0 : ℂ) 1}
    (hb : ‖(b : ℂ)‖ = 1) (hbM : b ∉ M) (hχ : ∀ w, IsNumberingAt M (K₁ ∪ K₂) χ w) :
    ∃ F : Metric.closedBall (0 : ℂ) 1 → ZMod 3 × ZMod 3,
      ∀ z, z ∉ K₁ ∩ K₂ ∩ M → IsSplittingAt M K₁ K₂ χ F z := by
  classical
  have hK₁c : IsClosed K₁ := hK₁.isCompact.isClosed
  have hK₂c : IsClosed K₂ := hK₂.isCompact.isClosed
  have hfin : (K₁ ∩ K₂).Finite := ht.finite_inter hK₁.isCompact hK₂c
  have hE : (K₁ ∩ K₂ ∩ M).Finite := hfin.subset inter_subset_left
  have hb₁ : b ∉ K₁ := hK₁.notMem_of_norm_eq_one hb hbM
  refine exists_forall_of_forall_exists_nhds_of_star (X := Metric.closedBall (0 : ℂ) 1)
    (convex_closedBall 0 1) (α := ZMod 3 × ZMod 3) (C := ZMod 3) (Ω := (K₁ ∩ K₂ ∩ M)ᶜ)
    hE.isClosed.isOpen_compl (b := b) (fun h => hbM h.2) ?_
    (fun F z => IsSplittingAt M K₁ K₂ χ F z) ?_ (shiftSplitting K₁ K₂)
    (fun c F z h => h.shift hK₁c hK₂c c) ?_ ?_ ?_
  · -- the complement of the common marked points is star-shaped about `b`
    intro z hz θ hθ w hw hwE
    have hw1 : ‖(w : ℂ)‖ = 1 := hM w hwE.2
    have hθ0 : θ ≠ 0 := by
      rintro rfl
      rw [AffineMap.lineMap_apply_zero] at hw
      exact hbM (Subtype.ext hw ▸ hwE.2)
    have hθ1 : θ ≠ 1 := by
      rintro rfl
      rw [AffineMap.lineMap_apply_one] at hw
      exact hz (Subtype.ext hw ▸ hwE)
    have hbz : (b : ℂ) ≠ z := by
      intro h
      rw [h, AffineMap.lineMap_same_apply] at hw
      exact hz (Subtype.ext hw ▸ hwE)
    have hlt : ‖(w : ℂ)‖ < 1 := by
      rw [hw, AffineMap.lineMap_apply_module]
      exact norm_combo_lt_of_ne hb.le (mem_closedBall_zero_iff.1 z.2) hbz
        (sub_pos.2 (lt_of_le_of_ne hθ.2 hθ1)) (lt_of_le_of_ne hθ.1 (Ne.symm hθ0)) (by ring)
    exact absurd hw1 hlt.ne
  · -- the condition is local
    intro F G z hF hev
    have hz : G z = F z := hev.self_of_nhds
    exact ⟨hF.1.congr_off hK₁c (congrArg Prod.fst hz) (hev.mono fun w hw _ => congrArg Prod.fst hw),
      hF.2.1.congr_off hK₂c (congrArg Prod.snd hz) (hev.mono fun w hw _ => congrArg Prod.snd hw),
      fun hzK => by rw [hz]; exact hF.2.2 hzK⟩
  · -- a shift that fixes the value at `b` is trivial
    intro c F h
    have h1 : (if b ∈ K₁ then (F b).1 else (F b).1 + c) = (F b).1 := congrArg Prod.fst h
    rw [if_neg hb₁] at h1
    have hc : c = 0 := by simpa using h1
    subst hc
    funext w
    refine Prod.ext ?_ ?_
    · change (if w ∈ K₁ then (F w).1 else (F w).1 + 0) = (F w).1
      rw [add_zero, ite_self]
    · change (if w ∈ K₂ then (F w).2 else (F w).2 - 0) = (F w).2
      rw [sub_zero, ite_self]
  · -- two splittings over a convex piece differ by a shift
    intro V hV hVc _ F G hF hG
    exact exists_shift_of_isSplittingAt (W := {w : Metric.closedBall (0 : ℂ) 1 | (w : ℂ) ∈ V})
      (hV.preimage continuous_subtype_val) hK₁c hK₂c (isPreconnected_disc_diff_finite hV hVc hfin)
      hF hG
  · -- splittings exist locally
    intro z hz
    exact exists_isSplittingAt_nhds hK₁c hK₂c ht
      (fun w hw e he => not_exists_chart_closedBall_of_norm_eq_one (hM w hw) ⟨e, he⟩) hχ hz

/-- **The numberings of a union of two transverse diagrams.**  Let `K₁` and `K₂` be curve
diagrams on the closed unit disc, marked on the unit circle, that meet transversally, and let the
weight of a sum of two functions be the product of their weights, where the weight of a function
depends only on its values on a set `X₀` of points of the unit circle that are not marked, among
them the base point `b`.  Then the sum of the weights of the numberings of the complement of
`K₁ ∪ K₂` is the product of the sums for `K₁` and for `K₂`: every numbering of the union is the
sum of exactly one numbering of `K₁` and one of `K₂`. -/
theorem sum_numbering_union {R : Type*} [Semiring R] (hM : ∀ x ∈ M, ‖(x : ℂ)‖ = 1)
    (hK₁ : IsCurveDiagram M K₁) (hK₂ : IsCurveDiagram M K₂) (ht : Transverse M K₁ K₂)
    {X₀ : Set (Metric.closedBall (0 : ℂ) 1)} (hX₀ : ∀ x ∈ X₀, ‖(x : ℂ)‖ = 1 ∧ x ∉ M)
    {b : Metric.closedBall (0 : ℂ) 1} (hb : b ∈ X₀)
    (wt : (Metric.closedBall (0 : ℂ) 1 → ZMod 3) → R)
    (hwt : ∀ χ χ₁ χ₂, (∀ x ∈ X₀, χ x = χ₁ x + χ₂ x) → wt χ = wt χ₁ * wt χ₂)
    (hf : {χ | IsNumbering M (K₁ ∪ K₂) b χ}.Finite) (hf₁ : {χ | IsNumbering M K₁ b χ}.Finite)
    (hf₂ : {χ | IsNumbering M K₂ b χ}.Finite) :
    ∑ χ ∈ hf.toFinset, wt χ = (∑ χ ∈ hf₁.toFinset, wt χ) * ∑ χ ∈ hf₂.toFinset, wt χ := by
  classical
  have hK₁c : IsClosed K₁ := hK₁.isCompact.isClosed
  have hK₂c : IsClosed K₂ := hK₂.isCompact.isClosed
  have hfin : (K₁ ∩ K₂).Finite := ht.finite_inter hK₁.isCompact hK₂c
  have hoff₁ : ∀ x ∈ X₀, x ∉ K₁ := fun x hx =>
    hK₁.notMem_of_norm_eq_one (hX₀ x hx).1 (hX₀ x hx).2
  have hoff₂ : ∀ x ∈ X₀, x ∉ K₂ := fun x hx =>
    hK₂.notMem_of_norm_eq_one (hX₀ x hx).1 (hX₀ x hx).2
  have hoff : ∀ x ∈ X₀, x ∉ K₁ ∪ K₂ := fun x hx h => h.elim (hoff₁ x hx) (hoff₂ x hx)
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ z => if z ∈ K₁ ∪ K₂ then 0 else p.1 z + p.2 z) ?_ ?_ ?_ ?_
  · -- the sum of two numberings is a numbering
    rintro ⟨χ₁, χ₂⟩ hp
    rw [Finset.mem_product, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset] at hp
    have hp₁ : IsNumbering M K₁ b χ₁ := hp.1
    have hp₂ : IsNumbering M K₂ b χ₂ := hp.2
    rw [Set.Finite.mem_toFinset]
    refine ⟨?_, fun z => isNumberingAt_union hK₁c hK₂c ht hp₁.2 hp₂.2 z⟩
    change (if b ∈ K₁ ∪ K₂ then 0 else χ₁ b + χ₂ b) = 0
    rw [if_neg (hoff b hb), hp₁.1, hp₂.1, add_zero]
  · -- a numbering of the union is a sum in at most one way
    rintro ⟨χ₁, χ₂⟩ hp ⟨χ₁', χ₂'⟩ hp' heq
    rw [Finset.mem_product, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset] at hp hp'
    have hp₁ : IsNumbering M K₁ b χ₁ := hp.1
    have hp₂ : IsNumbering M K₂ b χ₂ := hp.2
    have hp₁' : IsNumbering M K₁ b χ₁' := hp'.1
    have hp₂' : IsNumbering M K₂ b χ₂' := hp'.2
    have heq' : ∀ z, z ∉ K₁ ∪ K₂ → χ₁ z + χ₂ z = χ₁' z + χ₂' z := by
      intro z hz
      have := congrFun heq z
      simp only [if_neg hz] at this
      exact this
    have hconn : IsPreconnected ((univ : Set (Metric.closedBall (0 : ℂ) 1)) \ (K₁ ∩ K₂)) := by
      have := isPreconnected_disc_diff_finite isOpen_univ convex_univ hfin
      simpa using this
    obtain ⟨c, hc⟩ := exists_shift_of_isSplittingAt (M := M) (χ := fun z => χ₁ z + χ₂ z)
      (F := fun w => (χ₁ w, χ₂ w)) (G := fun w => (χ₁' w, χ₂' w)) isOpen_univ hK₁c hK₂c hconn
      (fun w _ => ⟨hp₁.2 w, hp₂.2 w, fun _ => rfl⟩)
      (fun w _ => ⟨hp₁'.2 w, hp₂'.2 w, fun hw => heq' w hw⟩)
    have hcb : (χ₁' b, χ₂' b) = (if b ∈ K₁ then χ₁ b else χ₁ b + c,
        if b ∈ K₂ then χ₂ b else χ₂ b - c) := hc b (mem_univ _)
    rw [if_neg (hoff₁ b hb), hp₁.1, hp₁'.1, zero_add] at hcb
    have hc0 : c = 0 := (congrArg Prod.fst hcb).symm
    subst hc0
    refine Prod.ext (funext fun w => ?_) (funext fun w => ?_)
    · have hw : (χ₁' w, χ₂' w) = (if w ∈ K₁ then χ₁ w else χ₁ w + 0,
          if w ∈ K₂ then χ₂ w else χ₂ w - 0) := hc w (mem_univ _)
      rw [add_zero, ite_self] at hw
      exact (congrArg Prod.fst hw).symm
    · have hw : (χ₁' w, χ₂' w) = (if w ∈ K₁ then χ₁ w else χ₁ w + 0,
          if w ∈ K₂ then χ₂ w else χ₂ w - 0) := hc w (mem_univ _)
      rw [sub_zero, ite_self] at hw
      exact (congrArg Prod.snd hw).symm
  · -- every numbering of the union is a sum
    intro χ hχ
    rw [Set.Finite.mem_toFinset] at hχ
    obtain ⟨hχb, hχ⟩ := hχ
    obtain ⟨F, hF⟩ := exists_isSplittingAt_disc hM hK₁ hK₂ ht (hX₀ b hb).1 (hX₀ b hb).2 hχ
    have hbE : b ∉ K₁ ∩ K₂ ∩ M := fun h => (hX₀ b hb).2 h.2
    have hFb : χ b = (F b).1 + (F b).2 := (hF b hbE).2.2 (hoff b hb)
    have h₁ : IsNumbering M K₁ b (fun w => if w ∈ K₁ then 0 else (F w).1 + -(F b).1) := by
      refine ⟨?_, fun z => ?_⟩
      · change (if b ∈ K₁ then 0 else (F b).1 + -(F b).1) = 0
        rw [if_neg (hoff₁ b hb), add_neg_cancel]
      · by_cases hz : z ∈ K₁ ∩ K₂ ∩ M
        · exact ⟨fun _ => if_pos hz.1.1, fun h => absurd hz.1.1 h, fun _ h => absurd hz.2 h⟩
        · exact (hF z hz).1.add_const hK₁c (-(F b).1)
    have h₂ : IsNumbering M K₂ b (fun w => if w ∈ K₂ then 0 else (F w).2 + (F b).1) := by
      refine ⟨?_, fun z => ?_⟩
      · change (if b ∈ K₂ then 0 else (F b).2 + (F b).1) = 0
        rw [if_neg (hoff₂ b hb), add_comm, ← hFb, hχb]
      · by_cases hz : z ∈ K₁ ∩ K₂ ∩ M
        · exact ⟨fun _ => if_pos hz.1.2, fun h => absurd hz.1.2 h, fun _ h => absurd hz.2 h⟩
        · exact (hF z hz).2.1.add_const hK₂c (F b).1
    refine ⟨(fun w => if w ∈ K₁ then 0 else (F w).1 + -(F b).1,
      fun w => if w ∈ K₂ then 0 else (F w).2 + (F b).1), Finset.mem_product.2
      ⟨(Set.Finite.mem_toFinset _).2 h₁, (Set.Finite.mem_toFinset _).2 h₂⟩, funext fun z => ?_⟩
    by_cases hz : z ∈ K₁ ∪ K₂
    · rw [if_pos hz, (hχ z).1 hz]
    · have hz₁ : z ∉ K₁ := fun h => hz (Or.inl h)
      have hz₂ : z ∉ K₂ := fun h => hz (Or.inr h)
      change (if z ∈ K₁ ∪ K₂ then 0 else (if z ∈ K₁ then 0 else (F z).1 + -(F b).1) +
        (if z ∈ K₂ then 0 else (F z).2 + (F b).1)) = χ z
      rw [if_neg hz, if_neg hz₁, if_neg hz₂, (hF z (fun h => hz₁ h.1.1)).2.2 hz]
      ring
  · -- the weights
    rintro ⟨χ₁, χ₂⟩ _
    refine (hwt _ χ₁ χ₂ fun x hx => ?_).symm
    change (if x ∈ K₁ ∪ K₂ then 0 else χ₁ x + χ₂ x) = χ₁ x + χ₂ x
    rw [if_neg (hoff x hx)]

end disc

end MarkedSurface
