/-
A disk breaks off from the disks with a slit.
-/
import Canon.Lemmas.Published5.BrokenProducts
import Canon.Lemmas.Published5.SlitDisk.Family

/-!
# The end of the disks with a slit

When the slit becomes as long as the diameter, it cuts the disk into two half disks.  The upper one
is the limit of the rectangles, and the lower one has broken off at their first vertex.

## Main result

* `Published5.SlitDisk.breaksAtVertex_rectangle`.
-/

open Complex Metric Set Filter
open HeegaardFloer hiding stripPoint
open FloerAnalysis FloerAnalysis.StripPath
open scoped Topology ComplexConjugate Real Manifold ContDiff

noncomputable section

namespace Published5

namespace SlitDisk

/-- The heights converge to the largest one exactly when the parameter goes to infinity. -/
theorem tendsto_height_iff {t : ℕ → ℝ} :
    Tendsto (fun n => height (Real.exp (-t n))) atTop (𝓝 (height 0)) ↔ Tendsto t atTop atTop := by
  have h0 : Tendsto (fun n => Real.exp (-t n)) atTop (𝓝 0) ↔ Tendsto t atTop atTop := by
    rw [Real.tendsto_exp_comp_nhds_zero, tendsto_neg_atBot_iff]
  rw [← h0]
  constructor
  · intro h
    have h1 : Tendsto (fun n => Real.exp (π * height (Real.exp (-t n)) / 2)) atTop (𝓝 2) := by
      have h2 := (exp_height le_rfl).2
      rw [add_zero, one_mul, zero_mul, sub_zero] at h2
      have : Continuous fun x : ℝ => Real.exp (π * x / 2) := by fun_prop
      have := (this.tendsto (height 0)).comp h
      rwa [h2] at this
    have h2 : Tendsto (fun x : ℝ => x * (2 - x) / (x ^ 2 - 1)) (𝓝 2) (𝓝 0) := by
      have : ContinuousAt (fun x : ℝ => x * (2 - x) / (x ^ 2 - 1)) 2 :=
        ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
      simpa using this.tendsto
    refine (h2.comp h1).congr fun n => ?_
    obtain ⟨h3, h4⟩ := exp_height (Real.exp_pos (-t n)).le
    rw [Real.exp_neg (_ / 2)] at h4
    set l := Real.exp (π * height (Real.exp (-t n)) / 2)
    have h5 : 0 < l ^ 2 - 1 := by nlinarith
    have h6 : l ≠ 0 := (Real.exp_pos _).ne'
    rw [Function.comp_apply, div_eq_iff h5.ne']
    field_simp at h4
    linarith
  · intro h
    have h1 : ContinuousAt height 0 := by
      unfold height
      refine continuousAt_const.mul (ContinuousAt.log (ContinuousAt.div (by fun_prop) (by fun_prop)
        (by norm_num)) (by norm_num))
    exact h1.tendsto.comp h

/-- Maps whose values off a point depend continuously on a parameter converge off this point. -/
theorem tendstoOff {p : ℂ} {x : ℕ → ℝ} (hx : ∀ n, 0 ≤ x n) (hx0 : Tendsto x atTop (𝓝 0))
    {u : ℕ → C(closedBall (0 : ℂ) 1, ℂ)} {f : C(closedBall (0 : ℂ) 1, ℂ)} {F : ℝ → ℂ → ℂ}
    (hF : ContinuousOn (Function.uncurry F) (Ici 0 ×ˢ (closedBall 0 1 \ {p})))
    (hu : ∀ n (z : closedBall (0 : ℂ) 1), (z : ℂ) ≠ p → u n z = F (x n) z)
    (hf : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) ≠ p → f z = F 0 z) : TendstoOff p u f := by
  let G : C(Ici (0 : ℝ) × {z : closedBall (0 : ℂ) 1 | (z : ℂ) ≠ p}, ℂ) :=
    ⟨fun q => F q.1 q.2.1, hF.comp_continuous
      (f := fun q : Ici (0 : ℝ) × {z : closedBall (0 : ℂ) 1 | (z : ℂ) ≠ p} =>
        ((q.1 : ℝ), (q.2.1 : ℂ))) (by fun_prop) fun q => ⟨q.1.2, q.2.1.2, q.2.2⟩⟩
  have h1 : Tendsto (fun n => (⟨x n, hx n⟩ : Ici (0 : ℝ))) atTop (𝓝 ⟨0, self_mem_Ici⟩) :=
    tendsto_subtype_rng.2 hx0
  have h2 := (G.curry.continuous.tendsto _).comp h1
  rw [show G.curry ⟨0, self_mem_Ici⟩ = f.restrict _ from
    ContinuousMap.ext fun z => (hf z.1 z.2).symm] at h2
  exact h2.congr fun n => ContinuousMap.ext fun z => (hu n z.1 z.2).symm

/-- The map of the disk onto the disk with a slit depends continuously on the parameters, also when
one of them vanishes, off the point where the denominator vanishes. -/
theorem continuousOn_slitFun {p : ℂ} {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b)
    (h : ∀ x ∈ Ici (0 : ℝ), ∀ w : ℂ, ‖w‖ ≤ 1 → w ≠ bigonMap p →
      (a x * (1 + w) ^ 2 + b x * (1 - w) ^ 2 + (1 + w) * (1 - w) : ℂ) ≠ 0) :
    ContinuousOn (Function.uncurry fun x z => slitFun (a x) (b x) (bigonMap z))
      (Ici 0 ×ˢ (closedBall 0 1 \ {p})) := by
  have h1 : ContinuousOn (fun q : ℝ × ℂ => slitFun (a q.1) (b q.1) q.2)
      {q | (a q.1 * (1 + q.2) ^ 2 + b q.1 * (1 - q.2) ^ 2 + (1 + q.2) * (1 - q.2) : ℂ) ≠ 0} := by
    unfold slitFun
    exact ContinuousOn.div (Continuous.continuousOn (by fun_prop)) (Continuous.continuousOn
      (by fun_prop)) fun q hq => hq
  refine h1.comp (f := fun q : ℝ × ℂ => (q.1, bigonMap q.2)) (continuousOn_fst.prodMk
    (continuousOn_bigonMap.comp continuousOn_snd fun q hq => hq.2.1)) fun q hq => ?_
  exact h _ hq.1 _ (Orientation.bigonMap_mem_upperHalfDisc (mem_closedBall_zero_iff.1 hq.2.1)).1
    fun h => hq.2.2 (injective_bigonMap h)

/-- The rectangles break into two half disks when the parameter goes to infinity. -/
theorem isBroken_rectangle {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) :
    IsBroken (fun n => translate (-(2 / π * t n)) (rectangle (t n)).2) (fun n => 2 / π * t n)
      (-bigonDisk) bigonDisk := by
  have h0 : Tendsto (fun n => Real.exp (-t n)) atTop (𝓝 0) :=
    Real.tendsto_exp_comp_nhds_zero.2 (tendsto_neg_atBot_iff.2 ht)
  have hr : Tendsto (fun n => 2 / π * t n) atTop atTop := ht.const_mul_atTop (by positivity)
  have h1 : ∀ n, translate (-(2 / π * t n)) (rectangle (t n)).2 =
      slitMap (Real.log (1 + Real.exp (-t n)) - t n) 0 := fun n => by
    rw [rectangle, translate_slitMap]
    congr 1
    · field_simp
      ring
    · field_simp
      ring
  have h2 : ∀ n, 0 < 1 + Real.exp (-t n) := fun n => by positivity
  refine ⟨hr, ?_, ?_, fun U hU => ?_⟩
  · refine tendstoOff (x := fun n => (1 + Real.exp (-t n)) * Real.exp (-t n))
      (F := fun a z => slitFun a 1 (bigonMap z)) (fun n => by positivity) ?_
      (continuousOn_slitFun continuous_id continuous_const fun x hx w hw hw' => ?_)
      (fun n z hz => ?_) fun z hz => ?_
    · simpa using (h0.const_add 1).mul h0
    · rcases (show 0 ≤ x from hx).eq_or_lt with rfl | hx
      · have h3 : 1 - w ≠ 0 := sub_ne_zero.2 (bigonMap_I ▸ hw'.symm)
        convert mul_ne_zero two_ne_zero h3 using 1
        push_cast [id]
        ring
      · exact slitFun_denom_ne_zero hx one_pos hw
    · rw [h1]
      change slitFun _ _ _ = _
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (h2 n), Real.exp_zero]
    · have h3 : 1 - bigonMap z ≠ 0 :=
        sub_ne_zero.2 (bigonMap_I ▸ fun h => hz (injective_bigonMap h.symm))
      rw [ContinuousMap.neg_apply, bigonDisk_apply, slitFun, eq_div_iff]
      · push_cast
        ring
      · convert mul_ne_zero two_ne_zero h3 using 1
        push_cast
        ring
  · refine tendstoOff (x := fun n => Real.exp (-t n))
      (F := fun b z => slitFun (1 + b) b (bigonMap z)) (fun n => by positivity) h0
      (continuousOn_slitFun (by fun_prop) continuous_id fun x hx w hw hw' => ?_) (fun n z hz => ?_)
      fun z hz => ?_
    · rcases (show 0 ≤ x from hx).eq_or_lt with rfl | hx
      · have h3 : 1 + w ≠ 0 := fun h => hw' (by rw [bigonMap_neg_I]; linear_combination h)
        convert mul_ne_zero two_ne_zero h3 using 1
        push_cast [id]
        ring
      · exact slitFun_denom_ne_zero (by positivity) hx hw
    · have h3 := translate_neg_translate (-(2 / π * t n)) (rectangle (t n)).2
      rw [neg_neg] at h3
      rw [h3]
      change slitFun _ _ _ = _
      rw [Real.exp_log (h2 n)]
    · have h3 : 1 + bigonMap z ≠ 0 := fun h =>
        hz (injective_bigonMap (by rw [bigonMap_neg_I]; linear_combination h))
      change bigonDisk z = _
      rw [bigonDisk_apply, slitFun, eq_div_iff]
      · push_cast
        ring
      · convert mul_ne_zero two_ne_zero h3 using 1
        push_cast
        ring
  · have h3 : (-bigonDisk) topPoint = ((0 : ℂ) - 1) / (0 + 1) := by
      rw [ContinuousMap.neg_apply, bigonDisk_apply, show (topPoint : ℂ) = I from rfl, bigonMap_I]
      norm_num
    rw [h3] at hU
    have h4 : ContinuousAt (fun ε : ℂ => (ε - 1) / (ε + 1)) 0 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1 (h4 hU)
    have h5 : Tendsto (fun R : ℝ => 3 * Real.exp (-(π * R / 2))) atTop (𝓝 0) := by
      have h6 : Tendsto (fun R : ℝ => π * R / 2) atTop atTop :=
        (tendsto_id.const_mul_atTop Real.pi_pos).atTop_div_const two_pos
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h6).const_mul 3
    obtain ⟨R, hR⟩ := (h5.eventually (gt_mem_nhds hδ)).exists
    refine ⟨R, (ht.eventually_ge_atTop 0).mono fun n hn τ hτ s => ?_⟩
    have hE : ‖stripExp τ s‖ = Real.exp (-(π * τ / 2)) := by
      rw [stripExp, norm_exp]
      congr 1
      simp
      ring
    have hE0 : stripExp τ s ≠ 0 := exp_ne_zero _
    beta_reduce
    rw [h1, stripArc_slitMap]
    set E := stripExp τ s
    set a : ℝ := Real.exp (Real.log (1 + Real.exp (-t n)) - t n) with ha
    have h6 : ‖(a : ℂ) / E + E‖ < δ := by
      refine lt_of_le_of_lt ((norm_add_le _ _).trans ?_) hR
      have h7 : a / Real.exp (-(π * τ / 2)) ≤ 2 * Real.exp (-(π * R / 2)) := by
        rw [ha, Real.exp_sub, Real.exp_log (h2 n), div_div, ← Real.exp_add, div_eq_mul_inv,
          ← Real.exp_neg]
        have h8 : π * τ / 2 ≤ t n - π * R / 2 := by
          have := mul_le_mul_of_nonneg_left hτ.2 Real.pi_pos.le
          have h9 : π * (2 / π * t n - R) = 2 * t n - π * R := by field_simp
          linarith
        exact mul_le_mul (by linarith [Real.exp_le_one_iff.2 (neg_nonpos.2 hn)])
          (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le zero_le_two
      have h8 : Real.exp (-(π * τ / 2)) ≤ Real.exp (-(π * R / 2)) := by
        have := mul_le_mul_of_nonneg_left hτ.1 Real.pi_pos.le
        exact Real.exp_le_exp.2 (by linarith)
      rw [norm_div, hE, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      linarith
    have h7 : ∀ σ : ℂ, a + 1 * E ^ 2 + σ * E = E * (a / E + E + σ) := fun σ => by
      field_simp
    have h8 := h7 1
    have h9 := h7 (-1)
    rw [one_mul, one_mul] at h8
    rw [one_mul, neg_one_mul, ← sub_eq_add_neg, ← sub_eq_add_neg] at h9
    rw [Real.exp_zero, ofReal_one, one_mul, h8, h9, mul_div_mul_left _ _ hE0]
    exact hδU (mem_ball_zero_iff.2 h6)

/-- **A disk breaks off** at the first vertex when the parameter goes to infinity. -/
theorem breaksAtVertex_rectangle {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) :
    BreaksAtVertex (-bigonDisk) (height 0, bigonDisk) (fun n => rectangle (t n)) 0 1 :=
  ⟨tendsto_height_iff.2 ht, _, (isBroken_rectangle ht).breaksInto⟩

end SlitDisk

end Published5
