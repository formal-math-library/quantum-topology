/-
A scale of a tree in a window, integrated through one ratio.
-/
import Canon.Lemmas.Manifold3.KKT.Stokes.SectionBound
import Canon.Lemmas.Jacobi.PointClusters.Tree
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# A scale in a window

The derivative of a scale of a tree in one of its ratios is the product of the others.  Divided
by `ε`, where the scale is at most a multiple of `ε`, it has bounded integral along this ratio,
whatever `ε` is; so over a box it is bounded, and small on sets of small measure that do not
depend on this ratio.

## Main definitions

* `Manifold3.KKT.ratioSet`: the ratios of a scale.
* `Manifold3.KKT.otherRatios`: the product of all but one of them.
* `Manifold3.KKT.windowWeight`: this product over `ε`, on the window.

## Main results

* `Manifold3.KKT.abs_fderiv_scale_le`
* `Manifold3.KKT.setLIntegral_windowWeight_le`
* `Manifold3.KKT.exists_small_positive`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set Jacobi.PointClusters Filter
open scoped ENNReal ContDiff Topology

noncomputable section

namespace Manifold3.KKT

variable {m : ℕ} (S : Tree m)

/-- The ratios whose product is the scale at `k`. -/
def ratioSet (k : Fin m) : Finset (Fin m) :=
  Finset.univ.filter fun l => S.parent l ≠ none ∧ S.rank l ≤ S.rank k

theorem mem_ratioSet {k l : Fin m} :
    l ∈ ratioSet S k ↔ S.parent l ≠ none ∧ S.rank l ≤ S.rank k := by
  simp [ratioSet]

/-- The product of all but one of the ratios. -/
def otherRatios (k l : Fin m) (q : Fin m → R3) : ℝ :=
  ∏ n ∈ (ratioSet S k).erase l, q n (S.face n)

theorem continuous_otherRatios (k l : Fin m) : Continuous (otherRatios S k l) :=
  continuous_finsetProd _ fun n _ => (Tree.contDiff_coord n _).continuous

theorem scale_eq_mul_otherRatios {k l : Fin m} (hl : l ∈ ratioSet S k) (q : Fin m → R3) :
    S.scale q k = q l (S.face l) * otherRatios S k l q :=
  (Finset.mul_prod_erase _ (fun n => q n (S.face n)) hl).symm

theorem otherRatios_pos {q : Fin m → R3} (hq : S.Pos q) (k l : Fin m) :
    0 < otherRatios S k l q :=
  Finset.prod_pos fun n hn => hq n ((mem_ratioSet S).1 (Finset.mem_of_mem_erase hn)).1

/-- Coordinates other than the moved one are unchanged. -/
theorem coord_add_smul_screenVector {n : Fin m} {i : Fin 3} {c : Fin m × Fin 3}
    (h : (n, i) ≠ c) (q : Fin m → R3) (r : ℝ) : (q + r • screenVector c) n i = q n i := by
  rcases eq_or_ne n c.1 with hn | hn
  · have hi : i ≠ c.2 := fun e => h (Prod.ext hn e)
    subst hn
    simp [screenVector, hi]
  · simp [screenVector, hn]

theorem otherRatios_update (k l : Fin m) (i : Fin 3) (q : Fin m → R3) (r : ℝ) :
    otherRatios S k l (q + r • screenVector (l, i)) = otherRatios S k l q :=
  Finset.prod_congr rfl fun _ hn => coord_add_smul_screenVector
    (fun e => (Finset.ne_of_mem_erase hn) (Prod.ext_iff.1 e).1) q r

theorem between_update {j k l : Fin m} (h : S.rank l ≤ S.rank j) (i : Fin 3) (q : Fin m → R3)
    (r : ℝ) : S.between (q + r • screenVector (l, i)) j k = S.between q j k :=
  Finset.prod_congr rfl fun n hn => coord_add_smul_screenVector
    (fun e => by
      obtain rfl : n = l := (Prod.ext_iff.1 e).1
      exact not_lt.2 h (Finset.mem_filter.1 hn).2.2.1) q r

theorem scale_update {j l : Fin m} (h : l ∉ ratioSet S j) (i : Fin 3) (q : Fin m → R3) (r : ℝ) :
    S.scale (q + r • screenVector (l, i)) j = S.scale q j :=
  Finset.prod_congr rfl fun n hn => coord_add_smul_screenVector
    (fun e => by
      obtain rfl : n = l := (Prod.ext_iff.1 e).1
      exact h hn) q r

/-- The derivative of a scale along a slot is at most the product of the other ratios. -/
theorem abs_fderiv_scale_le {q : Fin m → R3} (hq : S.Pos q) (k : Fin m) (c : Fin m × Fin 3) :
    |fderiv ℝ (fun q => S.scale q k) q (screenVector c)| ≤
      ∑ l ∈ ratioSet S k, otherRatios S k l q := by
  classical
  have hd : HasFDerivAt (fun q : Fin m → R3 => S.scale q k)
      (∑ l ∈ ratioSet S k, (∏ n ∈ (ratioSet S k).erase l, q n (S.face n)) •
        ((EuclideanSpace.proj (S.face l)).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => R3) l))) q :=
    HasFDerivAt.finsetProd fun l _ =>
      ((EuclideanSpace.proj (𝕜 := ℝ) (S.face l)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => R3) l)).hasFDerivAt
  rw [hd.fderiv, _root_.sum_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [_root_.smul_apply, smul_eq_mul,
    show (∏ n ∈ (ratioSet S k).erase l, q n (S.face n)) = otherRatios S k l q from rfl, abs_mul,
    abs_of_pos (otherRatios_pos S hq k l)]
  refine mul_le_of_le_one_right (otherRatios_pos S hq k l).le ?_
  show |screenVector c l (S.face l)| ≤ 1
  rcases eq_or_ne l c.1 with hl | hl
  · subst hl
    rcases eq_or_ne (S.face c.1) c.2 with hi | hi
    · simp [screenVector, hi]
    · simp [screenVector, hi]
  · simp [screenVector, hl]

/-- The other ratios over `ε`, where the scale is positive and at most `A ε`. -/
def windowWeight (k l : Fin m) (A ε : ℝ) (q : Fin m → R3) : ℝ≥0∞ :=
  {q : Fin m → R3 | 0 < q l (S.face l) ∧ 0 < otherRatios S k l q ∧
      q l (S.face l) * otherRatios S k l q ≤ A * ε}.indicator
    (fun q => ENNReal.ofReal (otherRatios S k l q / ε)) q

theorem measurable_windowWeight (k l : Fin m) (A ε : ℝ) :
    Measurable (windowWeight S k l A ε) := by
  refine ((continuous_otherRatios S k l).div_const ε).measurable.ennreal_ofReal.indicator ?_
  exact ((isOpen_lt continuous_const (Tree.contDiff_coord l _).continuous).measurableSet).inter
    ((isOpen_lt continuous_const (continuous_otherRatios S k l)).measurableSet.inter
      (isClosed_le ((Tree.contDiff_coord l _).continuous.mul (continuous_otherRatios S k l))
        continuous_const).measurableSet)

/-- **The window through its ratio.** On a set that does not depend on the ratio the integral is
at most a constant times the measure of the set. -/
theorem setLIntegral_windowWeight_le (k l : Fin m) {R A ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    {B : Set (Fin m → R3)} (hB : MeasurableSet B)
    (hBi : ∀ (q : Fin m → R3) (r : ℝ), q + r • screenVector (l, S.face l) ∈ B ↔ q ∈ B) :
    ∫⁻ q in coordBox m R ∩ B, windowWeight S k l A ε q ≤
      (ENNReal.ofReal (2 * R))⁻¹ * ENNReal.ofReal A * volume (coordBox m R ∩ B) := by
  classical
  rw [inter_comm, ← setLIntegral_indicator hB, inter_comm]
  refine (setLIntegral_box_le hR (l, S.face l) ((measurable_windowWeight S k l A ε).indicator hB)
    (K := B.indicator fun _ => ENNReal.ofReal A) (measurable_const.indicator hB) (fun q r => ?_)
    fun w _ => ?_).trans (le_of_eq ?_)
  · rw [indicator, indicator]
    exact if_congr (hBi q r) rfl rfl
  · by_cases hw : w ∈ B
    · rw [indicator_of_mem hw]
      have hin : ∀ r : ℝ, w + (r - w l (S.face l)) • screenVector (l, S.face l) ∈ B :=
        fun r => (hBi _ _).2 hw
      simp only [indicator_of_mem (hin _)]
      set a := otherRatios S k l w with ha
      refine le_trans (lintegral_mono fun r => ?_)
        (le_trans (setLIntegral_le_lintegral _ _) (le_of_eq_of_le
          (lintegral_indicator_const (measurableSet_Ioc (a := (0 : ℝ)) (b := A * ε / a))
            (ENNReal.ofReal (a / ε))) ?_))
      · have hc : (w + (r - w l (S.face l)) • screenVector (l, S.face l)) l (S.face l) = r := by
          simp [screenVector]
        unfold windowWeight
        set x : Fin m → R3 := w + (r - w l (S.face l)) • screenVector (l, S.face l) with hx
        by_cases hmem : x ∈ {q : Fin m → R3 | 0 < q l (S.face l) ∧ 0 < otherRatios S k l q ∧
            q l (S.face l) * otherRatios S k l q ≤ A * ε}
        · rw [indicator_of_mem hmem]
          have hrec : x l (S.face l) = r ∧ otherRatios S k l x = a := by
            refine ⟨?_, ?_⟩
            · rw [hx]; exact hc
            · rw [hx, otherRatios_update]
          obtain ⟨h1, h2, h3⟩ := hmem
          rw [hrec.2] at h2 h3 ⊢
          rw [hrec.1] at h1 h3
          rw [indicator_of_mem]
          exact ⟨h1, (le_div_iff₀ h2).2 h3⟩
        · rw [indicator_of_notMem hmem]
          exact zero_le
      · rw [Real.volume_Ioc, sub_zero]
        rcases le_or_gt a 0 with h | h
        · rw [ENNReal.ofReal_eq_zero.2 (div_nonpos_of_nonpos_of_nonneg h hε.le), zero_mul]
          exact zero_le
        · rw [← ENNReal.ofReal_mul (div_nonneg h.le hε.le)]
          refine le_of_eq (congrArg _ ?_)
          field_simp
    · rw [indicator_of_notMem hw]
      refine le_of_eq ((lintegral_congr fun r => indicator_of_notMem
        (fun h => hw ((hBi _ _).1 h)) _).trans lintegral_zero)
  · rw [setLIntegral_indicator hB, setLIntegral_const, inter_comm, mul_assoc]

/-- The points of a set of finite measure where a function is positive and small form a set of
small measure. -/
theorem exists_small_positive {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (hf : Measurable f) {s : Set X} (hs : MeasurableSet s) (hμ : μ s ≠ ⊤) {η : ℝ≥0∞}
    (hη : η ≠ 0) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), μ (s ∩ {x | 0 < f x ∧ f x < δ}) ≤ η := by
  set t : ℕ → Set X := fun n => s ∩ {x | 0 < f x ∧ f x < 1 / (n + 1)} with ht
  have hlim : Tendsto (fun n => μ (t n)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := μ) (s := t)
      (fun n => (hs.inter ((measurableSet_lt measurable_const hf).inter
        (measurableSet_lt hf measurable_const))).nullMeasurableSet)
      (fun a b hab x hx => ⟨hx.1, hx.2.1, hx.2.2.trans_le (Nat.one_div_le_one_div hab)⟩)
      ⟨0, ne_top_of_le_ne_top hμ (measure_mono inter_subset_left)⟩
    rwa [show ⋂ n, t n = ∅ from eq_empty_of_forall_notMem fun x hx => by
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (mem_iInter.1 hx 0).2.1
      exact lt_asymm hn (mem_iInter.1 hx n).2.2, measure_empty] at h
  obtain ⟨n, hn⟩ := (hlim.eventually_le_const (pos_iff_ne_zero.2 hη)).exists
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
    (eventually_lt_nhds (show (0 : ℝ) < 1 / (n + 1) by positivity))] with δ hδ
  exact (measure_mono fun x hx => ⟨hx.1, hx.2.1, lt_trans hx.2.2 hδ⟩ :
    μ (s ∩ {x | 0 < f x ∧ f x < δ}) ≤ μ (t n)).trans hn

end Manifold3.KKT

end
