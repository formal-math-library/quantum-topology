import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# The disc under a lifted arc

The closed square is mapped injectively into the closed disc, one side onto the upper half of the
circle and the other three into the lower half. So an arc of `X × ℝ` whose shadow is the upper side
of an embedded disc of `X` spans, with the lower side, a disc over it, each point at the height of
a point of the arc.

* `HalfDiscLift.exists_square`: that disc.
-/

open Set Metric Function Topology

noncomputable section

namespace HalfDiscLift

/-- The weight of the lower half circle at a point of the rectangle `[-1, 1] × [0, 1]`. -/
def weight (p : ℝ × ℝ) : ℝ := p.2 / (p.2 + (1 - |p.1|) * (1 - p.2))

/-- The map of the rectangle `[-1, 1] × [0, 1]` into the disc. -/
def toDisc (p : ℝ × ℝ) : ℂ :=
  ⟨p.1 * (1 - p.2 / 2), √(1 - (p.1 * (1 - p.2 / 2)) ^ 2) * (1 - 2 * weight p)⟩

/-- The rectangle `[-1, 1] × [0, 1]`. -/
abbrev rect : Set (ℝ × ℝ) := Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1

/-- The weight is between zero and one. -/
theorem weight_mem {p : ℝ × ℝ} (hp : p ∈ rect) : weight p ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h1, h2, h3⟩ : |p.1| ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 := ⟨abs_le.2 hp.1, hp.2.1, hp.2.2⟩
  have hd : 0 ≤ (1 - |p.1|) * (1 - p.2) := mul_nonneg (by linarith) (by linarith)
  exact ⟨div_nonneg h2 (by linarith), div_le_one_of_le₀ (by linarith) (by linarith)⟩

/-- The rectangle goes into the closed disc. -/
theorem norm_toDisc_le {p : ℝ × ℝ} (hp : p ∈ rect) : ‖toDisc p‖ ≤ 1 := by
  have hX : (p.1 * (1 - p.2 / 2)) ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one, abs_mul]
    exact mul_le_one₀ (abs_le.2 hp.1) (abs_nonneg _)
      (abs_le.2 ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩)
  have hw := weight_mem hp
  have hμ : (1 - 2 * weight p) ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one, abs_le]
    exact ⟨by linarith [hw.2], by linarith [hw.1]⟩
  have key : ‖toDisc p‖ ^ 2 ≤ 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [toDisc]
    have hs := Real.mul_self_sqrt (show 0 ≤ 1 - (p.1 * (1 - p.2 / 2)) ^ 2 by linarith)
    nlinarith [mul_nonneg (show 0 ≤ 1 - (p.1 * (1 - p.2 / 2)) ^ 2 by linarith)
      (sub_nonneg.2 hμ)]
  nlinarith [norm_nonneg (toDisc p)]

/-- Where the weight is one, the rectangle goes onto the lower half of the circle. -/
theorem norm_toDisc_eq_one {p : ℝ × ℝ} (hp : p ∈ rect)
    (hw : weight p = 1 ∨ (|p.1| = 1 ∧ p.2 = 0)) :
    ‖toDisc p‖ = 1 ∧ (toDisc p).im ≤ 0 := by
  have hX : (p.1 * (1 - p.2 / 2)) ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one, abs_mul]
    exact mul_le_one₀ (abs_le.2 hp.1) (abs_nonneg _)
      (abs_le.2 ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩)
  have him : (toDisc p).im = -√(1 - (p.1 * (1 - p.2 / 2)) ^ 2) := by
    rcases hw with hw | ⟨h1, h2⟩
    · simp [toDisc, hw]; norm_num
    · have : (p.1 * (1 - p.2 / 2)) ^ 2 = 1 := by rw [h2, ← sq_abs]; simp [h1]
      simp [toDisc, this]
  refine ⟨?_, by rw [him]; exact neg_nonpos.2 (Real.sqrt_nonneg _)⟩
  have key : ‖toDisc p‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply, him]
    simp only [toDisc, neg_mul_neg, Real.mul_self_sqrt (sub_nonneg.2 hX)]
    ring
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 key

/-- The bottom side goes onto the upper half of the circle. -/
theorem toDisc_bottom (x : ℝ) : toDisc (x, 0) = ⟨x, √(1 - x ^ 2)⟩ := by
  simp [toDisc, weight]

/-- Three sides of the rectangle go into the lower half of the circle. -/
theorem norm_toDisc_side {p : ℝ × ℝ} (hp : p ∈ rect) (hs : p.1 = -1 ∨ p.1 = 1 ∨ p.2 = 1) :
    ‖toDisc p‖ = 1 ∧ (toDisc p).im ≤ 0 := by
  refine norm_toDisc_eq_one hp ?_
  rcases hs with h | h | h
  all_goals first
    | (by_cases h0 : p.2 = 0
       · exact Or.inr ⟨by rw [h]; norm_num, h0⟩
       · exact Or.inl (by simp [weight, h, h0]))
    | exact Or.inl (by simp [weight, h])

/-- The rectangle is mapped injectively. -/
theorem injOn_toDisc : InjOn toDisc rect := by
  have key : ∀ p ∈ rect, ∀ q ∈ rect, toDisc p = toDisc q → p.2 < q.2 → False := by
    intro p hp q hq he hlt
    obtain ⟨hp1, hp2, hp3⟩ : |p.1| ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 := ⟨abs_le.2 hp.1, hp.2.1, hp.2.2⟩
    obtain ⟨hq1, hq2, hq3⟩ : |q.1| ≤ 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ 1 := ⟨abs_le.2 hq.1, hq.2.1, hq.2.2⟩
    have hre : p.1 * (1 - p.2 / 2) = q.1 * (1 - q.2 / 2) := congrArg Complex.re he
    have habs : |p.1| * (1 - p.2 / 2) = |q.1| * (1 - q.2 / 2) := by
      have h := congrArg (fun r : ℝ => |r|) hre
      simpa only [abs_mul, abs_of_pos (show 0 < 1 - p.2 / 2 by linarith),
        abs_of_pos (show 0 < 1 - q.2 / 2 by linarith)] using h
    have hx : |p.1| ≤ |q.1| := by nlinarith [abs_nonneg p.1, abs_nonneg q.1]
    have hp' : |p.1| < 1 := by nlinarith [abs_nonneg p.1, abs_nonneg q.1]
    have him := congrArg Complex.im he
    have hU : 0 < √(1 - (p.1 * (1 - p.2 / 2)) ^ 2) := by
      refine Real.sqrt_pos.2 (sub_pos.2 ?_)
      rw [← sq_abs, abs_mul, abs_of_pos (show 0 < 1 - p.2 / 2 by linarith)]
      have : |p.1| * (1 - p.2 / 2) < 1 := by nlinarith [abs_nonneg p.1]
      nlinarith [mul_nonneg (abs_nonneg p.1) (show 0 ≤ 1 - p.2 / 2 by linarith)]
    simp only [toDisc] at him
    rw [← hre] at him
    have hw : weight p = weight q := by linarith [mul_left_cancel₀ hU.ne' him]
    have hdp : 0 < p.2 + (1 - |p.1|) * (1 - p.2) := by nlinarith
    have hdq : 0 < q.2 + (1 - |q.1|) * (1 - q.2) := by nlinarith
    rw [weight, weight, div_eq_div_iff hdp.ne' hdq.ne'] at hw
    nlinarith [mul_nonneg hp2 (sub_nonneg.2 hx), mul_pos (sub_pos.2 hp') (sub_pos.2 hlt),
      mul_nonneg (mul_nonneg hp2 (sub_nonneg.2 hx)) (sub_nonneg.2 hq3)]
  intro p hp q hq he
  rcases lt_trichotomy p.2 q.2 with h | h | h
  · exact (key p hp q hq he h).elim
  · refine Prod.ext ?_ h
    have hre : p.1 * (1 - p.2 / 2) = q.1 * (1 - q.2 / 2) := congrArg Complex.re he
    rw [← h] at hre
    exact mul_right_cancel₀ (by linarith [hp.2.2] : (1 - p.2 / 2 : ℝ) ≠ 0) hre
  · exact (key q hq p hp he.symm h).elim

/-- The map of the rectangle is continuous. -/
theorem continuousOn_toDisc : ContinuousOn toDisc rect := by
  intro p hp
  set U : ℝ × ℝ → ℝ := fun q => √(1 - (q.1 * (1 - q.2 / 2)) ^ 2) with hU
  have hUc : Continuous U := by simp only [hU]; fun_prop
  have him : ContinuousWithinAt (fun q => U q * (1 - 2 * weight q)) rect p := by
    by_cases hd : p.2 + (1 - |p.1|) * (1 - p.2) = 0
    · have h0 : U p = 0 := by
        obtain ⟨h1, h2, h3⟩ : |p.1| ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 := ⟨abs_le.2 hp.1, hp.2.1, hp.2.2⟩
        have hm := mul_nonneg (show 0 ≤ 1 - |p.1| by linarith) (show 0 ≤ 1 - p.2 by linarith)
        have hv : p.2 = 0 := by linarith
        have ha : |p.1| = 1 := by nlinarith
        simp [hU, hv, ← sq_abs p.1, ha]
      show Filter.Tendsto _ _ (𝓝 (U p * (1 - 2 * weight p)))
      rw [h0, zero_mul]
      refine squeeze_zero_norm' (a := U) ?_ (h0 ▸ (hUc.tendsto p).mono_left nhdsWithin_le_nhds)
      filter_upwards [self_mem_nhdsWithin] with q hq
      have hw := weight_mem hq
      rw [norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg _)
        (abs_le.2 ⟨by linarith [hw.2], by linarith [hw.1]⟩)
    · refine ContinuousAt.continuousWithinAt ?_
      unfold weight
      exact hUc.continuousAt.mul (continuousAt_const.sub (continuousAt_const.mul
        (ContinuousAt.div (by fun_prop) (by fun_prop) hd)))
  exact (Complex.equivRealProdCLM.symm.continuous.continuousAt).comp_continuousWithinAt
    (ContinuousWithinAt.prodMk (f := fun q : ℝ × ℝ => q.1 * (1 - q.2 / 2)) (by fun_prop) him)

variable {X : Type*} [TopologicalSpace X]

/-- An arc in `X × ℝ` over the upper side of an embedded disc spans a disc over it whose other
three sides lie over the lower side and whose heights are those of the arc. -/
theorem exists_square {f : closedBall (0 : ℂ) 1 → X} (hf : IsEmbedding f) {γ : ℝ → X × ℝ}
    (hγ : ContinuousOn γ (Icc 0 1)) (hγi : InjOn (fun t => (γ t).1) (Icc 0 1))
    (hup : (fun t => (γ t).1) '' Icc 0 1 = f '' {z | ‖(z : ℂ)‖ = 1 ∧ 0 ≤ (z : ℂ).im}) :
    ∃ h : ℝ × ℝ → X × ℝ, ContinuousOn h (Icc 0 1 ×ˢ Icc 0 1) ∧
      InjOn h (Icc 0 1 ×ˢ Icc 0 1) ∧ (∀ t ∈ Icc (0 : ℝ) 1, h (t, 0) = γ t) ∧
      (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
        (h p).1 ∈ range f ∧ (h p).2 = (γ p.1).2) ∧
      ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 1 →
        (h p).1 ∈ f '' {z | ‖(z : ℂ)‖ = 1 ∧ (z : ℂ).im ≤ 0} := by
  classical
  have hpre : ∀ t ∈ Icc (0 : ℝ) 1, ∃ z : closedBall (0 : ℂ) 1,
      (‖(z : ℂ)‖ = 1 ∧ 0 ≤ (z : ℂ).im) ∧ f z = (γ t).1 := fun t ht =>
    hup.subset ⟨t, ht, rfl⟩
  have : Nonempty (closedBall (0 : ℂ) 1) := ⟨⟨0, mem_closedBall_self zero_le_one⟩⟩
  choose! u hu1 hu2 using hpre
  have hux : ∀ t ∈ Icc (0 : ℝ) 1, ((u t : ℂ)).re ∈ Icc (-1 : ℝ) 1 := fun t ht =>
    abs_le.1 ((Complex.abs_re_le_norm _).trans (hu1 t ht).1.le)
  have hueq : ∀ t ∈ Icc (0 : ℝ) 1,
      toDisc ((u t : ℂ).re, 0) = u t := fun t ht => by
    rw [toDisc_bottom]
    refine Complex.ext rfl ?_
    have h := congrArg (· ^ 2) (hu1 t ht).1
    simp only [Complex.sq_norm, Complex.normSq_apply, one_pow] at h
    show √(1 - (u t : ℂ).re ^ 2) = _
    rw [show 1 - (u t : ℂ).re ^ 2 = (u t : ℂ).im ^ 2 by nlinarith, Real.sqrt_sq (hu1 t ht).2]
  have huc : ContinuousOn u (Icc 0 1) := by
    rw [hf.isInducing.continuousOn_iff]
    exact (continuous_fst.comp_continuousOn hγ).congr hu2
  set x : ℝ → ℝ := fun t => (u t : ℂ).re
  have hxc : ContinuousOn x (Icc 0 1) :=
    (Complex.continuous_re.comp continuous_subtype_val).comp_continuousOn huc
  have hxi : InjOn x (Icc 0 1) := fun s hs t ht e => hγi hs ht (by
    show (γ s).1 = (γ t).1
    rw [← hu2 s hs, ← hu2 t ht]
    exact congrArg f (Subtype.ext ((hueq s hs).symm.trans
      ((congrArg (fun r : ℝ => toDisc (r, 0)) e).trans (hueq t ht)))))
  -- the ends of the arc are the ends of the half circle
  have hends : ∀ t, t = 0 ∨ t = 1 → x t = -1 ∨ x t = 1 := by
    intro t ht
    have htI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
    have hsur : ∀ r ∈ Icc (-1 : ℝ) 1, ∃ s ∈ Icc (0 : ℝ) 1, x s = r := fun r hr => by
      have hmem : f ⟨toDisc (r, 0), mem_closedBall_zero_iff.2
          (norm_toDisc_le ⟨hr, le_rfl, zero_le_one⟩)⟩ ∈ (fun t => (γ t).1) '' Icc 0 1 := by
        rw [hup]
        refine mem_image_of_mem f ⟨?_, ?_⟩
        · show ‖toDisc (r, 0)‖ = 1
          have h : ‖toDisc (r, 0)‖ ^ 2 = 1 := by
            rw [toDisc_bottom, Complex.sq_norm, Complex.normSq_apply, Real.mul_self_sqrt
              (sub_nonneg.2 (sq_le_one_iff_abs_le_one _ |>.2 (abs_le.2 hr)))]
            ring
          exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
        · show 0 ≤ (toDisc (r, 0)).im
          rw [toDisc_bottom]
          exact Real.sqrt_nonneg _
      obtain ⟨s, hs, he⟩ := hmem
      refine ⟨s, hs, ?_⟩
      have := hf.injective ((hu2 s hs).trans he)
      show (u s : ℂ).re = r
      rw [this]
      simp [toDisc]
    obtain ⟨a, ha, hxa⟩ := hsur (-1) ⟨le_rfl, by norm_num⟩
    obtain ⟨b, hb, hxb⟩ := hsur 1 ⟨by norm_num, le_rfl⟩
    rcases ContinuousOn.strictMonoOn_of_injOn_Icc' zero_le_one hxc hxi with hm | hm <;>
      rcases ht with rfl | rfl
    · exact Or.inl (le_antisymm ((hm.monotoneOn htI ha ha.1).trans_eq hxa) (hux 0 htI).1)
    · exact Or.inr (le_antisymm (hux 1 htI).2 (hxb.symm.trans_le (hm.monotoneOn hb htI hb.2)))
    · exact Or.inr (le_antisymm (hux 0 htI).2 (hxb.symm.trans_le (hm.antitoneOn htI hb hb.1)))
    · exact Or.inl (le_antisymm ((hm.antitoneOn ha htI ha.2).trans_eq hxa) (hux 1 htI).1)
  have hR : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, (x p.1, p.2) ∈ rect := fun p hp =>
    ⟨hux _ hp.1, hp.2⟩
  set D : ℝ × ℝ → closedBall (0 : ℂ) 1 := fun p =>
    if h : (x p.1, p.2) ∈ rect then ⟨toDisc (x p.1, p.2), mem_closedBall_zero_iff.2 (norm_toDisc_le h)⟩
    else ⟨0, mem_closedBall_self zero_le_one⟩
  have hD : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, (D p : ℂ) = toDisc (x p.1, p.2) :=
    fun p hp => congrArg Subtype.val (dif_pos (hR p hp))
  refine ⟨fun p => (f (D p), (γ p.1).2), ?_, ?_, fun t ht => ?_,
    fun p _ => ⟨mem_range_self _, rfl⟩, fun p hp hs => mem_image_of_mem f ?_⟩
  · refine ContinuousOn.prodMk (hf.continuous.comp_continuousOn
      (Topology.IsEmbedding.subtypeVal.isInducing.continuousOn_iff.2 ?_))
      (continuous_snd.comp_continuousOn (hγ.comp continuous_fst.continuousOn fun p hp => hp.1))
    exact (continuousOn_toDisc.comp ((hxc.comp continuous_fst.continuousOn fun p hp => hp.1).prodMk
      continuous_snd.continuousOn) hR).congr hD
  · intro p hp q hq e
    have he : toDisc (x p.1, p.2) = toDisc (x q.1, q.2) := by
      rw [← hD p hp, ← hD q hq, hf.injective (congrArg Prod.fst e)]
    have h := injOn_toDisc (hR p hp) (hR q hq) he
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (hxi hp.1 hq.1 h.1) h.2
  · refine Prod.ext ?_ rfl
    show f (D (t, 0)) = (γ t).1
    rw [← hu2 t ht]
    exact congrArg f (Subtype.ext ((hD _ ⟨ht, le_rfl, zero_le_one⟩).trans (hueq t ht)))
  · show ‖(D p : ℂ)‖ = 1 ∧ (D p : ℂ).im ≤ 0
    rw [hD p hp]
    refine norm_toDisc_side (hR p hp) ?_
    rcases hs with h | h | h
    · rcases hends p.1 (Or.inl h) with e | e
      exacts [Or.inl e, Or.inr (Or.inl e)]
    · rcases hends p.1 (Or.inr h) with e | e
      exacts [Or.inl e, Or.inr (Or.inl e)]
    · exact Or.inr (Or.inr h)

end HalfDiscLift
