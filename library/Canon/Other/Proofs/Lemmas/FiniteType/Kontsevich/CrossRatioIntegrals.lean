import Canon.Other.Proofs.Lemmas.FiniteType.KZ.Series
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.CrossRatio
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.LevelSplit
import Mathlib.Topology.Order.ExtendFrom

/-!
# Iterated integrals along the cross ratio of the hump

While the level runs over `(1, 5/4)` the cross ratio `u` runs from `0` to `1`. So the iterated
integrals of `du/u` and `du/(u - 1)` over decreasing levels are polylogarithms of `u`, and for a
convergent word over all levels the coefficient of the KZ associator.

## Main statements

* `Canon.Kontsevich.integral_tuples_crossRatioForm`: the value for a convergent word.
-/

noncomputable section

open Set Filter Topology MeasureTheory

namespace Canon.Kontsevich

open FiniteType LevelSplit
open FiniteType.KZ (polylog)

/-- The derivatives in the level of `log u` and of `log (u - 1)` for the cross ratio `u`, for the
letters `A` and `B`. -/
def crossRatioForm (a : Fin 2) (t : ℝ) : ℝ :=
  crossRatioDeriv t / ![crossRatio t, crossRatio t - 1] a

/-- The sign of `crossRatioForm` on the band. -/
def formSign (a : Fin 2) : ℝ := ![1, -1] a

/-- The signed forms are nonnegative on the band. -/
lemma formSign_mul_crossRatioForm_nonneg {t : ℝ} (ht : t ∈ Ioo 1 (5 / 4 : ℝ)) (a : Fin 2) :
    0 ≤ formSign a * crossRatioForm a t := by
  obtain ⟨h0, h1⟩ := crossRatio_mem_Ioo ht
  have hd := (crossRatioDeriv_pos ht).le
  fin_cases a
  · simpa [formSign, crossRatioForm] using div_nonneg hd h0.le
  · simpa [formSign, crossRatioForm] using div_nonpos_of_nonneg_of_nonpos hd (by linarith)

/-- The absolute value of a form is the signed form. -/
lemma abs_crossRatioForm {t : ℝ} (ht : t ∈ Ioo 1 (5 / 4 : ℝ)) (a : Fin 2) :
    |crossRatioForm a t| = formSign a * crossRatioForm a t := by
  conv_rhs => rw [← abs_of_nonneg (formSign_mul_crossRatioForm_nonneg ht a), abs_mul]
  fin_cases a <;> simp [formSign]

/-- The forms are measurable. -/
lemma measurable_crossRatioForm (a : Fin 2) : Measurable (crossRatioForm a) := by
  fin_cases a <;>
    unfold crossRatioForm crossRatioDeriv crossRatio <;> simp <;> fun_prop

/-- The derivative of a polylogarithm of the cross ratio. -/
lemma hasDerivAt_polylog_crossRatio {t : ℝ} (ht : t ∈ Ioo 1 (5 / 4 : ℝ)) {a : Fin 2}
    {u : List (Fin 2)} (hu : (a :: u).getLast? ≠ some 0) :
    HasDerivAt (fun x => polylog (a :: u) (crossRatio x))
      (crossRatioForm a t * polylog u (crossRatio t)) t := by
  obtain ⟨h0, h1⟩ := crossRatio_mem_Ioo ht
  have hc := hasDerivAt_crossRatio ht.1
  rcases eq_or_ne a 0 with rfl | ha
  · refine ((KZ.hasDerivAt_polylog_zero_cons (u := u) (fun h => hu (by simp [h])) h0 h1).comp t
      hc).congr_deriv ?_
    simp [crossRatioForm]; ring
  · obtain rfl := Fin.eq_one_of_ne_zero a ha
    refine ((KZ.hasDerivAt_polylog_one_cons u h0 h1).comp t hc).congr_deriv ?_
    simp [crossRatioForm]; ring

/-- The polylogarithms of nonempty words tend to zero at the lower end of the band. -/
lemma tendsto_polylog_crossRatio_one {u : List (Fin 2)} (hu : u ≠ []) :
    Tendsto (fun x => polylog u (crossRatio x)) (𝓝[>] 1) (𝓝 0) := by
  have hc : Tendsto crossRatio (𝓝[>] 1) (𝓝 0) :=
    crossRatio_one ▸ ((continuousOn_crossRatio 1 self_mem_Ici).mono Ioi_subset_Ici_self).tendsto
  refine squeeze_zero_norm' ?_ (by simpa using hc.const_mul 2)
  filter_upwards [hc.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
    Ioo_mem_nhdsGT (show (1 : ℝ) < 5 / 4 by norm_num)] with x hx hx'
  rw [Real.norm_eq_abs]
  exact KZ.abs_polylog_le hu (crossRatio_mem_Ioo hx').1.le (mem_Iio.1 hx).le

/-- A function with a non-negative derivative and limits at both ends of an interval. -/
lemma integral_deriv_of_nonneg_of_tendsto {f f' : ℝ → ℝ} {a b la lb : ℝ} (hab : a < b)
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (hnn : ∀ x ∈ Ioo a b, 0 ≤ f' x)
    (ha : Tendsto f (𝓝[>] a) (𝓝 la)) (hb : Tendsto f (𝓝[<] b) (𝓝 lb)) :
    IntegrableOn f' (Ioo a b) ∧ ∫ x in Ioo a b, f' x = lb - la := by
  have hc : ContinuousOn f (Ioo a b) := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have hi : IntegrableOn f' (Ioc a b) :=
    intervalIntegral.integrableOn_deriv_of_nonneg (continuousOn_Icc_extendFrom_Ioo hc ha hb)
      (fun x hx => (hd x hx).congr_of_eventuallyEq
        (eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun y hy => extendFrom_extends hc y hy)) hnn
  refine ⟨hi.mono_set Ioo_subset_Ioc_self, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hab hd
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).2 hi) ha hb

/-- A decreasing tuple is a top level and a decreasing tuple below it. -/
lemma mem_tuples_succ {τ : ℝ} {k : ℕ} {t : Fin (k + 1) → ℝ} :
    t ∈ tuples (Ioo 1 τ) (k + 1) ↔
      t 0 ∈ Ioo 1 τ ∧ (fun j => t j.succ) ∈ tuples (Ioo 1 (t 0)) k := by
  constructor
  · rintro ⟨h, hL⟩
    exact ⟨hL 0, fun a b hab => h (Fin.succ_lt_succ_iff.2 hab), fun j =>
      ⟨(hL j.succ).1, h (Fin.succ_pos j)⟩⟩
  · rintro ⟨h0, h, hL⟩
    refine ⟨Fin.strictAnti_iff_succ_lt.2 fun i => ?_, fun j => ?_⟩
    · cases k with
      | zero => exact i.elim0
      | succ k =>
        cases i using Fin.cases with
        | zero => exact (hL 0).2
        | succ i => exact h i.castSucc_lt_succ
    · cases j using Fin.cases with
      | zero => exact h0
      | succ j => exact ⟨(hL j).1, (hL j).2.trans h0.2⟩

/-- The iterated integral below a level is a polylogarithm of the cross ratio. -/
theorem integral_tuples_crossRatioForm_below : ∀ {k : ℕ} (w : Fin k → Fin 2),
    (List.ofFn w).getLast? ≠ some 0 → ∀ {τ L : ℝ}, 1 < τ → τ ≤ 5 / 4 →
      Tendsto (fun x => polylog (List.ofFn w) (crossRatio x)) (𝓝[<] τ) (𝓝 L) →
      IntegrableOn (fun t => ∏ j, crossRatioForm (w j) (t j)) (tuples (Ioo 1 τ) k) ∧
        ∫ t in tuples (Ioo 1 τ) k, ∏ j, crossRatioForm (w j) (t j) = L
  | 0, w, _, τ, L, _, _, hL => by
    have huniv : tuples (Ioo 1 τ) 0 = univ :=
      eq_univ_of_forall fun t => ⟨fun a => a.elim0, fun j => j.elim0⟩
    have hL1 : L = 1 := tendsto_nhds_unique hL (by simp)
    simp [huniv, hL1, volume_pi, measureReal_def]
  | k + 1, w, hw, τ, L, h1, hτ, hL => by
    set a := w 0
    set v : Fin k → Fin 2 := fun j => w j.succ
    have hu : List.ofFn w = a :: List.ofFn v := List.ofFn_succ
    rw [hu] at hw hL
    have hv : (List.ofFn v).getLast? ≠ some 0 := fun h =>
      hw (by simp [List.getLast?_cons, h])
    have hmem : ∀ {x}, x ∈ Ioo 1 τ → x ∈ Ioo 1 (5 / 4 : ℝ) := fun hx =>
      ⟨hx.1, hx.2.trans_le hτ⟩
    -- the integrand on pairs of a top level and the levels below it
    set P : Set (ℝ × (Fin k → ℝ)) := {p | p.1 ∈ Ioo 1 τ ∧ p.2 ∈ tuples (Ioo 1 p.1) k} with hP
    set F : ℝ × (Fin k → ℝ) → ℝ :=
      P.indicator fun p => crossRatioForm a p.1 * ∏ j, crossRatioForm (v j) (p.2 j) with hF
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
    have he : ∀ t, e t = (t 0, fun j : Fin k => t j.succ) := fun t => by
      refine Prod.ext rfl (funext fun j => ?_)
      simp [e, MeasurableEquiv.piFinSuccAbove_apply, Fin.tail]
    have hm := volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
    have hS := measurableSet_tuples (measurableSet_Ioo (a := 1) (b := τ)) (k + 1)
    have hpre : tuples (Ioo 1 τ) (k + 1) = e ⁻¹' P := by
      ext t; simp [mem_tuples_succ, he, hP]
    have hPm : MeasurableSet P := by
      rw [← e.measurableSet_preimage, ← hpre]; exact hS
    have hFm : Measurable F := by
      refine Measurable.indicator ((measurable_crossRatioForm a).comp measurable_fst |>.mul ?_) hPm
      exact Finset.measurable_prod _ fun j _ =>
        (measurable_crossRatioForm (v j)).comp ((measurable_pi_apply j).comp measurable_snd)
    have heq : (tuples (Ioo 1 τ) (k + 1)).indicator
        (fun t => ∏ j, crossRatioForm (w j) (t j)) = fun t => F (e t) := by
      funext t
      rw [hpre, hF]
      by_cases ht : e t ∈ P
      · rw [indicator_of_mem (mem_preimage.2 ht), indicator_of_mem ht, Fin.prod_univ_succ, he]
      · rw [indicator_of_notMem (s := e ⁻¹' P) ht, indicator_of_notMem ht]
    -- one slice
    have hout : ∀ x ∉ Ioo 1 τ, ∀ y, F (x, y) = 0 := fun x hx y =>
      indicator_of_notMem (fun h => hx h.1) _
    have hin : ∀ x ∈ Ioo 1 τ, (fun y => F (x, y)) = (tuples (Ioo 1 x) k).indicator
        fun y => crossRatioForm a x * ∏ j, crossRatioForm (v j) (y j) := by
      intro x hx
      funext y
      by_cases hy : y ∈ tuples (Ioo 1 x) k
      · rw [indicator_of_mem hy, hF, indicator_of_mem]; exact ⟨hx, hy⟩
      · rw [indicator_of_notMem hy, hF, indicator_of_notMem]; exact fun h => hy h.2
    have hslice : ∀ x ∈ Ioo 1 τ, Integrable (fun y => F (x, y)) ∧
        (∫ y, F (x, y)) = crossRatioForm a x * polylog (List.ofFn v) (crossRatio x) := by
      intro x hx
      have hpx := (KZ.hasDerivAt_polylog_series (List.ofFn v)
        (t := crossRatio x) (by
          rw [abs_of_pos (crossRatio_mem_Ioo (hmem hx)).1]
          exact (crossRatio_mem_Ioo (hmem hx)).2)).continuousAt
      obtain ⟨hi, hval⟩ := integral_tuples_crossRatioForm_below v hv hx.1 (hmem hx).2.le
        ((hpx.comp (hasDerivAt_crossRatio hx.1).continuousAt).tendsto.mono_left
          nhdsWithin_le_nhds)
      have hSx := measurableSet_tuples (measurableSet_Ioo (a := 1) (b := x)) k
      rw [hin x hx, integrable_indicator_iff hSx, integral_indicator hSx, integral_const_mul, hval]
      exact ⟨hi.const_mul _, rfl⟩
    -- the sign is constant
    set c : ℝ := formSign a * ∏ j, formSign (v j) with hc
    have habs : ∀ p, ‖F p‖ = c * F p := by
      intro p
      by_cases hp : p ∈ P
      · rw [hF, indicator_of_mem hp, Real.norm_eq_abs, abs_mul, Finset.abs_prod,
          abs_crossRatioForm (hmem hp.1), Finset.prod_congr rfl fun j _ =>
            abs_crossRatioForm ⟨(hp.2.2 j).1, ((hp.2.2 j).2.trans hp.1.2).trans_le hτ⟩ _,
          Finset.prod_mul_distrib, hc]
        ring
      · rw [hF, indicator_of_notMem hp, norm_zero, mul_zero]
    have hc0 : c ≠ 0 := by
      have : ∀ b, formSign b ≠ 0 := fun b => by fin_cases b <;> simp [formSign]
      exact mul_ne_zero (this a) (Finset.prod_ne_zero_iff.2 fun j _ => this _)
    -- the top level
    obtain ⟨hi, hval⟩ := integral_deriv_of_nonneg_of_tendsto h1
      (f := fun x => c * polylog (a :: List.ofFn v) (crossRatio x))
      (f' := fun x => c * (crossRatioForm a x * polylog (List.ofFn v) (crossRatio x)))
      (fun x hx => (hasDerivAt_polylog_crossRatio (hmem hx) hw).const_mul c)
      (fun x hx => by
        rw [← (hslice x hx).2, ← integral_const_mul]
        exact integral_nonneg fun y => (habs (x, y)) ▸ norm_nonneg (F (x, y)))
      ((tendsto_polylog_crossRatio_one (List.cons_ne_nil _ _)).const_mul c) (hL.const_mul c)
    have hsliceAll : ∀ x, (∫ y, F (x, y)) = (Ioo 1 τ).indicator
        (fun x => crossRatioForm a x * polylog (List.ofFn v) (crossRatio x)) x := fun x => by
      by_cases hx : x ∈ Ioo 1 τ
      · rw [indicator_of_mem hx, (hslice x hx).2]
      · rw [indicator_of_notMem hx]; simp [hout x hx]
    have hint : Integrable F := by
      rw [show (volume : Measure (ℝ × (Fin k → ℝ))) = volume.prod volume from rfl,
        integrable_prod_iff hFm.aestronglyMeasurable]
      refine ⟨.of_forall fun x => ?_, ?_⟩
      · by_cases hx : x ∈ Ioo 1 τ
        · exact (hslice x hx).1
        · simp [hout x hx]
      · simp only [habs, integral_const_mul, hsliceAll]
        refine ((integrable_indicator_iff measurableSet_Ioo).2 hi).congr (.of_forall fun x => ?_)
        by_cases hx : x ∈ Ioo 1 τ <;> simp [hx]
    rw [← integrable_indicator_iff hS, ← integral_indicator hS, heq]
    refine ⟨(hm.integrable_comp_emb e.measurableEmbedding).2 hint, ?_⟩
    rw [hm.integral_comp e.measurableEmbedding,
      show (volume : Measure (ℝ × (Fin k → ℝ))) = volume.prod volume from rfl,
      integral_prod _ hint]
    simp only [hsliceAll]
    rw [integral_indicator measurableSet_Ioo]
    rw [integral_const_mul, mul_zero, sub_zero] at hval
    exact mul_left_cancel₀ hc0 hval

/-- The iterated integral of a convergent word over all levels of the band is the coefficient of
the KZ associator. -/
theorem integral_tuples_crossRatioForm {k : ℕ} {w : Fin k → Fin 2}
    (hw : KZ.IsConvergent (List.ofFn w)) :
    IntegrableOn (fun t => ((∏ j, crossRatioForm (w j) (t j) : ℝ) : ℂ))
        (tuples (Ioo 1 (5 / 4)) k) ∧
      ∫ t in tuples (Ioo 1 (5 / 4)) k, ((∏ j, crossRatioForm (w j) (t j) : ℝ) : ℂ) =
        KZ.coeff (List.ofFn w) := by
  have hc : Tendsto crossRatio (𝓝[<] (5 / 4)) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨crossRatio_top ▸ ((continuousOn_crossRatio.continuousAt
      (Ici_mem_nhds (show (1 : ℝ) < 5 / 4 by norm_num))).tendsto.mono_left nhdsWithin_le_nhds),
      ?_⟩
    filter_upwards [Ioo_mem_nhdsLT (show (1 : ℝ) < 5 / 4 by norm_num)] with x hx
    exact (crossRatio_mem_Ioo hx).2
  obtain ⟨hi, hval⟩ := integral_tuples_crossRatioForm_below w hw.2 (by norm_num) le_rfl
    ((KZ.tendsto_polylog hw).comp hc)
  refine ⟨hi.ofReal, ?_⟩
  rw [integral_complex_ofReal, hval, ← KZ.phiCoeff_eq_coeff, KZ.phiCoeff_of_isConvergent hw]
  push_cast
  rfl

end Canon.Kontsevich

end
