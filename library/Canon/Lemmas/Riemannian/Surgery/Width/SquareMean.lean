/-
Means of a map of the plane over squares.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Means over squares and the energy

For a continuously differentiable map `u` of the plane into a normed space the mean of `u` over a
square is within `2ε` of a value of `u` as soon as the energy `∫ ‖Du‖²` over the square is at most
`ε²`, whatever the size of the square.

* `Riemannian.Width.intervalIntegral_sq_norm_fderiv_le`: the energy on a square is at most the
  energy on the plane.
* `Riemannian.Width.squareMean u c r`: the mean of `u` over the square of centre `c`, half side
  `r`.
* `Riemannian.Width.exists_norm_squareMean_sub_le`: the Poincaré inequality described above.
* `Riemannian.Width.norm_squareMean_sub_le_of_far`: means over squares that are large or far away
  are close to the limit of `u` at infinity.
-/

open MeasureTheory Set Complex
open scoped Topology

namespace Riemannian.Width

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The mean of `u` over the square with centre `c` and half side `r`. -/
noncomputable def squareMean (u : ℂ → V) (c : ℂ) (r : ℝ) : V :=
  (4 : ℝ)⁻¹ • ∫ x in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1,
    u (((c.re + r * x : ℝ) : ℂ) + ((c.im + r * y : ℝ) : ℂ) * I)

/-- Iterated integrals over intervals of a continuous function commute. -/
theorem intervalIntegral_comm_of_continuous {f : ℝ → ℝ → ℝ} (hf : Continuous f.uncurry)
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    ∫ x in a..b, ∫ y in c..d, f x y = ∫ y in c..d, ∫ x in a..b, f x y := by
  simp only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  refine integral_integral_swap ?_
  rw [Measure.prod_restrict]
  exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

/-- The mean of a constant is the constant. -/
theorem squareMean_const [CompleteSpace V] (v : V) (c : ℂ) (r : ℝ) :
    squareMean (fun _ => v) c r = v := by
  simp [squareMean, smul_smul]
  norm_num

/-- Means over squares of half side zero are values. -/
theorem squareMean_zero [CompleteSpace V] (u : ℂ → V) (c : ℂ) : squareMean u c 0 = u c := by
  simp [squareMean, smul_smul, re_add_im]
  norm_num

/-- The mean depends continuously on the map, the centre and the side. -/
theorem continuous_squareMean {X : Type*} [TopologicalSpace X] {u : X → ℂ → V}
    (hu : Continuous fun q : X × ℂ => u q.1 q.2) :
    Continuous fun q : X × ℂ × ℝ => squareMean (u q.1) q.2.1 q.2.2 := by
  refine continuous_const.smul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    ?_ _ _)
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
  exact hu.comp (by fun_prop : Continuous fun p : ((X × ℂ × ℝ) × ℝ) × ℝ =>
    (p.1.1.1, ((p.1.1.2.1.re + p.1.1.2.2 * p.1.2 : ℝ) : ℂ) +
      ((p.1.1.2.1.im + p.1.1.2.2 * p.2 : ℝ) : ℂ) * I))

/-- The difference of two values on a segment parallel to an axis is at most the integral of the
derivative. -/
theorem norm_sub_le_integral_norm_fderiv [CompleteSpace V] {u : ℂ → V} (hu : ContDiff ℝ 1 u)
    (p v : ℂ) (hv : ‖v‖ ≤ 1) {a b s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ‖u (p + s • v) - u (p + t • v)‖ ≤ ∫ τ in a..b, ‖fderiv ℝ u (p + τ • v)‖ := by
  have hline : Continuous fun τ : ℝ => p + τ • v := by fun_prop
  have hc : Continuous fun τ : ℝ => fderiv ℝ u (p + τ • v) :=
    (hu.continuous_fderiv one_ne_zero).comp hline
  have hd : ∀ τ : ℝ, HasDerivAt (fun τ : ℝ => u (p + τ • v)) (fderiv ℝ u (p + τ • v) v) τ :=
    fun τ => by
      have h1 : HasDerivAt (fun τ : ℝ => p + τ • v) v τ := by
        simpa using ((hasDerivAt_id τ).smul_const v).const_add p
      exact ((hu.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt τ h1
  wlog hst : t ≤ s generalizing s t
  · rw [norm_sub_rev]
    exact this ht hs (le_of_not_ge hst)
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => hd τ)
    ((hc.clm_apply continuous_const).intervalIntegrable _ _)]
  refine (intervalIntegral.norm_integral_le_integral_norm hst).trans ?_
  calc ∫ τ in t..s, ‖fderiv ℝ u (p + τ • v) v‖
      ≤ ∫ τ in t..s, ‖fderiv ℝ u (p + τ • v)‖ := by
        refine intervalIntegral.integral_mono_on hst
          ((hc.clm_apply continuous_const).norm.intervalIntegrable _ _)
          (hc.norm.intervalIntegrable _ _) fun τ _ => ?_
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_of_le_one_right (norm_nonneg _) hv)
    _ ≤ ∫ τ in a..b, ‖fderiv ℝ u (p + τ • v)‖ :=
        intervalIntegral.integral_mono_interval ht.1 hst hs.2
          (Filter.Eventually.of_forall fun _ => norm_nonneg _) (hc.norm.intervalIntegrable _ _)

/-- **Poincaré inequality on squares.** If the energy of `u` over a square is at most `ε²`, the
mean over the square is within `2ε` of a value of `u`. -/
theorem exists_norm_squareMean_sub_le [CompleteSpace V] {u : ℂ → V} (hu : ContDiff ℝ 1 u) (c : ℂ)
    {r : ℝ} (hr : 0 < r) {ε : ℝ} (hε : 0 < ε)
    (hE : ∫ x in (c.re - r)..(c.re + r), ∫ y in (c.im - r)..(c.im + r),
      ‖fderiv ℝ u ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 ≤ ε ^ 2) :
    ∃ z, ‖squareMean u c r - u z‖ ≤ 2 * ε := by
  set a := c.re - r with ha
  set b := c.re + r with hb
  set a' := c.im - r with ha'
  set b' := c.im + r with hb'
  have hab : a ≤ b := by simp only [ha, hb]; linarith
  have hab' : a' ≤ b' := by simp only [ha', hb']; linarith
  set g : ℝ → ℝ → ℝ := fun x y => ‖fderiv ℝ u ((x : ℂ) + (y : ℂ) * I)‖ with hg
  have hgc : Continuous g.uncurry :=
    ((hu.continuous_fderiv one_ne_zero).comp (by fun_prop : Continuous fun p : ℝ × ℝ =>
      (p.1 : ℂ) + (p.2 : ℂ) * I)).norm
  set Q : ℝ → ℝ := fun x => ∫ y in a'..b', g x y
  set P : ℝ → ℝ := fun y => ∫ x in a..b, g x y
  have hQc : Continuous Q :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hgc _ _
  have hPc : Continuous P :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun y x => g x y) (hgc.comp continuous_swap) _ _
  set G := ∫ x in a..b, Q x
  -- the energy bounds `G`
  have hG : G ≤ 2 * r * ε := by
    have hsq : ∀ x y, g x y ≤ r / ε * g x y ^ 2 + ε / (4 * r) := fun x y => by
      have h0 : 0 ≤ (2 * r * g x y - ε) ^ 2 / (4 * r * ε) := by positivity
      have h1 : (2 * r * g x y - ε) ^ 2 / (4 * r * ε) =
          r / ε * g x y ^ 2 + ε / (4 * r) - g x y := by field_simp; ring
      linarith
    have hg2 : Continuous (fun x => fun y => g x y ^ 2).uncurry := hgc.pow 2
    calc G ≤ ∫ x in a..b, ∫ y in a'..b', (r / ε * g x y ^ 2 + ε / (4 * r)) := by
          refine intervalIntegral.integral_mono_on hab (hQc.intervalIntegrable _ _) ?_ fun x _ => ?_
          · exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
              ((continuous_const.mul hg2).add continuous_const) _ _).intervalIntegrable _ _
          · exact intervalIntegral.integral_mono_on hab'
              ((hgc.comp (Continuous.prodMk_right x)).intervalIntegrable _ _)
              ((((hgc.comp (Continuous.prodMk_right x)).pow 2).const_mul _ |>.add
                continuous_const).intervalIntegrable _ _) fun y _ => hsq x y
      _ = r / ε * (∫ x in a..b, ∫ y in a'..b', g x y ^ 2) +
            (b - a) * ((b' - a') * (ε / (4 * r))) := by
          have hin : ∀ x, ∫ y in a'..b', (r / ε * g x y ^ 2 + ε / (4 * r)) =
              r / ε * (∫ y in a'..b', g x y ^ 2) + (b' - a') * (ε / (4 * r)) := fun x => by
            rw [intervalIntegral.integral_add (f := fun y => r / ε * g x y ^ 2)
              (g := fun _ => ε / (4 * r))
              ((((hgc.comp (Continuous.prodMk_right x)).pow 2).const_mul _).intervalIntegrable _ _)
              (continuous_const.intervalIntegrable _ _)]
            simp
            ring
          simp only [hin]
          rw [intervalIntegral.integral_add
            (((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg2 _ _
              ).const_mul _).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)]
          simp
          ring
      _ ≤ r / ε * ε ^ 2 + (b - a) * ((b' - a') * (ε / (4 * r))) := by
          have hE' : ∫ x in a..b, ∫ y in a'..b', g x y ^ 2 ≤ ε ^ 2 := hE
          gcongr
      _ = 2 * r * ε := by
          simp only [ha, hb, ha', hb']
          field_simp
          ring
  obtain ⟨x', hx', hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab) hQc.continuousOn
  have hQx' : (b - a) * Q x' ≤ G := by
    calc (b - a) * Q x' = ∫ _ in a..b, Q x' := by simp
      _ ≤ G := intervalIntegral.integral_mono_on hab (continuous_const.intervalIntegrable _ _)
          (hQc.intervalIntegrable _ _) fun x hx => hmin hx
  have hPG : ∫ y in a'..b', P y = G := (intervalIntegral_comm_of_continuous hgc hab hab').symm
  refine ⟨(x' : ℂ) + (c.im : ℂ) * I, ?_⟩
  have hpt : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
      ‖u (((c.re + r * x : ℝ) : ℂ) + ((c.im + r * y : ℝ) : ℂ) * I) -
        u ((x' : ℂ) + (c.im : ℂ) * I)‖ ≤ P (c.im + r * y) + Q x' := by
    intro x hx y hy
    set Y := c.im + r * y
    have hX : c.re + r * x ∈ Icc a b := by
      constructor <;> simp only [ha, hb] <;> nlinarith [hx.1, hx.2]
    have hY : Y ∈ Icc a' b' := by
      constructor <;> simp only [ha', hb', Y] <;> nlinarith [hy.1, hy.2]
    have h1 := norm_sub_le_integral_norm_fderiv hu ((Y : ℂ) * I) 1 (by simp) hX hx'
    have h2 := norm_sub_le_integral_norm_fderiv hu (x' : ℂ) I (by simp) hY
      (show c.im ∈ Icc a' b' by constructor <;> simp only [ha', hb'] <;> linarith)
    simp only [real_smul, mul_one] at h1 h2
    refine (norm_sub_le_norm_sub_add_norm_sub _ (u ((x' : ℂ) + (Y : ℂ) * I)) _).trans
      (add_le_add ?_ h2)
    rw [add_comm ((Y : ℂ) * I), add_comm ((Y : ℂ) * I)] at h1
    refine h1.trans_eq (intervalIntegral.integral_congr fun τ _ => ?_)
    simp only [hg]
    rw [add_comm]
  set z := (x' : ℂ) + (c.im : ℂ) * I
  have hcu : Continuous fun p : ℝ × ℝ =>
      u (((c.re + r * p.1 : ℝ) : ℂ) + ((c.im + r * p.2 : ℝ) : ℂ) * I) :=
    hu.continuous.comp (by fun_prop)
  have hinner : ∀ x, ∫ y in (-1 : ℝ)..1,
      (u (((c.re + r * x : ℝ) : ℂ) + ((c.im + r * y : ℝ) : ℂ) * I) - u z) =
      (∫ y in (-1 : ℝ)..1, u (((c.re + r * x : ℝ) : ℂ) + ((c.im + r * y : ℝ) : ℂ) * I)) -
        (2 : ℝ) • u z := fun x => by
    rw [intervalIntegral.integral_sub
      (f := fun y => u (((c.re + r * x : ℝ) : ℂ) + ((c.im + r * y : ℝ) : ℂ) * I))
      ((hcu.comp (Continuous.prodMk_right x)).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const]
    norm_num
  have hsub : squareMean u c r - u z = (4 : ℝ)⁻¹ • ∫ x in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1,
      (u (((c.re + r * x : ℝ) : ℂ) + ((c.im + r * y : ℝ) : ℂ) * I) - u z) := by
    simp only [hinner]
    rw [intervalIntegral.integral_sub
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun x y => u (((c.re + r * x : ℝ) : ℂ) + ((c.im + r * y : ℝ) : ℂ) * I))
        hcu _ _).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const, smul_sub,
      smul_smul, smul_smul, squareMean]
    norm_num
  rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hPr : ∫ y in (-1 : ℝ)..1, (P (c.im + r * y) + Q x') = r⁻¹ * G + 2 * Q x' := by
    rw [intervalIntegral.integral_add (f := fun y => P (c.im + r * y)) (g := fun _ => Q x')
      ((hPc.comp (by fun_prop : Continuous fun y : ℝ => c.im + r * y)).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
      intervalIntegral.integral_comp_add_mul _ hr.ne', intervalIntegral.integral_const, ← hPG,
      show c.im + r * -1 = a' by rw [ha']; ring, show c.im + r * 1 = b' by rw [hb']; ring]
    norm_num
  calc (4 : ℝ)⁻¹ * ‖∫ x in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1,
        (u (((c.re + r * x : ℝ) : ℂ) + ((c.im + r * y : ℝ) : ℂ) * I) - u z)‖
      ≤ (4 : ℝ)⁻¹ * ((r⁻¹ * G + 2 * Q x') * |(1 : ℝ) - -1|) := by
        gcongr
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
        rw [uIoc_of_le (by norm_num)] at hx
        rw [← hPr]
        exact intervalIntegral.norm_integral_le_of_norm_le (by norm_num)
          (Filter.Eventually.of_forall fun y hy =>
            hpt x (Ioc_subset_Icc_self hx) y (Ioc_subset_Icc_self hy))
          (((hPc.comp (by fun_prop : Continuous fun y : ℝ => c.im + r * y)).add
            continuous_const).intervalIntegrable _ _)
    _ ≤ 2 * ε := by
        have h2 : (b - a) * Q x' ≤ 2 * r * ε := hQx'.trans hG
        simp only [ha, hb] at h2
        have h3 : Q x' ≤ ε := le_of_mul_le_mul_left (by linarith) (by positivity : 0 < 2 * r)
        have h4 : r⁻¹ * G ≤ 2 * ε := by
          rw [inv_mul_le_iff₀ hr]
          linarith
        norm_num
        linarith

/-- **Means near infinity.** If `u` is bounded by `C` and within `ε` of `v` outside the square of
half side `R`, then its means over squares that are large or far away are within `2ε` of `v`. -/
theorem norm_squareMean_sub_le_of_far [CompleteSpace V] {u : ℂ → V} (hu : Continuous u) {v : V}
    {C R ε r : ℝ} {c : ℂ} (hR : 0 < R) (hε : 0 < ε) (hr : 0 ≤ r) (hC : ∀ z, ‖u z - v‖ ≤ C)
    (hfar : ∀ z : ℂ, R < |z.re| ∨ R < |z.im| → ‖u z - v‖ ≤ ε)
    (hbig : 4 * R + C * R / ε < r ∨ r + R < |c.re| ∨ r + R < |c.im|) :
    ‖squareMean u c r - v‖ ≤ 2 * ε := by
  set F : ℝ → ℝ → V := fun x y => u (((c.re + r * x : ℝ) : ℂ) + ((c.im + r * y : ℝ) : ℂ) * I)
  have hF : Continuous F.uncurry := hu.comp (by fun_prop)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  set J : ℝ → V := fun x => ∫ y in (-1 : ℝ)..1, (F x y - v)
  have hJc : Continuous J :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x y => F x y - v) (hF.sub continuous_const) _ _
  have hinner : ∀ x, J x = (∫ y in (-1 : ℝ)..1, F x y) - (2 : ℝ) • v := fun x => by
    simp only [J]
    rw [intervalIntegral.integral_sub (f := fun y => F x y)
      ((hF.comp (Continuous.prodMk_right x)).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const]
    norm_num
  have hsub : squareMean u c r - v = (4 : ℝ)⁻¹ • ∫ x in (-1 : ℝ)..1, J x := by
    simp only [hinner]
    rw [intervalIntegral.integral_sub
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF _ _
        ).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_sub, smul_smul, smul_smul, squareMean]
    norm_num [F]
  -- the abscissae whose point may lie in the exceptional square
  set K : Set ℝ := if r + R < |c.re| ∨ r + R < |c.im| then ∅ else
    Icc ((-R - c.re) / r) ((R - c.re) / r)
  have hout : ∀ x ∈ Icc (-1 : ℝ) 1, x ∉ K → ‖J x‖ ≤ 2 * ε := by
    intro x hx hxK
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1 : ℝ)) (b := 1)
      (f := fun y => F x y - v) (C := ε) fun y hy => hfar _ ?_
    · exact h.trans_eq (by norm_num; ring)
    rw [uIoc_of_le (by norm_num)] at hy
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add]
    by_cases hfc : r + R < |c.re| ∨ r + R < |c.im|
    · rcases hfc with h' | h'
      · left
        have : |r * x| ≤ r := by
          rw [abs_mul, abs_of_nonneg hr]
          exact mul_le_of_le_one_right hr (abs_le.2 hx)
        have := abs_sub_abs_le_abs_add c.re (r * x)
        linarith
      · right
        have : |r * y| ≤ r := by
          rw [abs_mul, abs_of_nonneg hr]
          exact mul_le_of_le_one_right hr (abs_le.2 ⟨hy.1.le, hy.2⟩)
        have := abs_sub_abs_le_abs_add c.im (r * y)
        linarith
    · left
      have hr0 : 0 < r := by
        rcases hbig with h' | h'
        · have : 0 ≤ C * R / ε := by positivity
          linarith
        · exact absurd h' hfc
      simp only [K, if_neg hfc, mem_Icc, not_and_or, not_le] at hxK
      rcases hxK with h' | h'
      · rw [lt_div_iff₀ hr0] at h'
        exact lt_abs.2 (Or.inr (by linarith))
      · rw [div_lt_iff₀ hr0] at h'
        exact lt_abs.2 (Or.inl (by linarith))
  have hall : ∀ x, ‖J x‖ ≤ 2 * C := fun x => by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1 : ℝ)) (b := 1)
      (f := fun y => F x y - v) (C := C) fun y _ => hC _
    exact h.trans_eq (by norm_num; ring)
  have hKm : MeasurableSet K := by
    simp only [K]
    split_ifs
    · exact MeasurableSet.empty
    · exact measurableSet_Icc
  have hmaj : ∀ x ∈ Ioc (-1 : ℝ) 1, ‖J x‖ ≤ 2 * ε + K.indicator (fun _ => 2 * C) x :=
    fun x hx => by
      by_cases hxK : x ∈ K
      · rw [indicator_of_mem hxK]
        linarith [hall x]
      · rw [indicator_of_notMem hxK, add_zero]
        exact hout x (Ioc_subset_Icc_self hx) hxK
  have hKint : ∫ x in Ioc (-1 : ℝ) 1, K.indicator (fun _ => 2 * C) x ≤ 4 * ε := by
    rw [setIntegral_indicator hKm, setIntegral_const, smul_eq_mul]
    by_cases hfc : r + R < |c.re| ∨ r + R < |c.im|
    · simp only [K, if_pos hfc, inter_empty, measureReal_empty, zero_mul]
      positivity
    · have hr0 : 4 * R + C * R / ε < r := hbig.resolve_right hfc
      have hr1 : 0 < r := lt_of_le_of_lt (by positivity) hr0
      have hle : volume.real (Ioc (-1 : ℝ) 1 ∩ K) ≤ 2 * R / r := by
        simp only [K, if_neg hfc]
        refine (measureReal_mono inter_subset_right measure_Icc_lt_top.ne).trans_eq ?_
        rw [Real.volume_real_Icc_of_le (by gcongr; linarith)]
        field_simp
        ring
      refine (mul_le_mul_of_nonneg_right hle (by positivity)).trans ?_
      rw [div_mul_eq_mul_div, div_le_iff₀ hr1]
      have h1 : C * R < r * ε := (div_lt_iff₀ hε).1 (by linarith)
      linarith
  have hc1 : Integrable (fun _ : ℝ => 2 * ε) (volume.restrict (Ioc (-1 : ℝ) 1)) :=
    integrable_const _
  have hc2 : Integrable (K.indicator fun _ : ℝ => 2 * C) (volume.restrict (Ioc (-1 : ℝ) 1)) :=
    (integrable_const _).indicator hKm
  rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity),
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have h1 : ‖∫ x in Ioc (-1 : ℝ) 1, J x‖ ≤ 8 * ε := by
    refine (norm_integral_le_of_norm_le (hc1.add hc2)
      ((ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall hmaj))).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add hc1 hc2, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioc_of_le (by norm_num)]
    linarith
  linarith

/-- The energy of a map on a square is at most its energy on the plane. -/
theorem intervalIntegral_sq_norm_fderiv_le {u : ℂ → V}
    (hint : Integrable fun z : ℂ => ‖fderiv ℝ u z‖ ^ 2) {a b a' b' : ℝ} (hab : a ≤ b)
    (hab' : a' ≤ b') :
    ∫ x in a..b, ∫ y in a'..b', ‖fderiv ℝ u ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 ≤
      ∫ z, ‖fderiv ℝ u z‖ ^ 2 := by
  have hmp := volume_preserving_equiv_real_prod.symm _
  have he : (fun p : ℝ × ℝ => ‖fderiv ℝ u ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ^ 2) =
      (fun z => ‖fderiv ℝ u z‖ ^ 2) ∘ measurableEquivRealProd.symm := by
    funext p
    simp only [Function.comp_apply, measurableEquivRealProd_symm_apply,
      ← Complex.mk_eq_add_mul_I]
  have hi : Integrable (fun p : ℝ × ℝ => ‖fderiv ℝ u ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ^ 2) := by
    rw [he]
    exact hmp.integrable_comp_of_integrable hint
  have hz : ∫ p : ℝ × ℝ, ‖fderiv ℝ u ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ^ 2 =
      ∫ z, ‖fderiv ℝ u z‖ ^ 2 := by
    rw [he]
    exact hmp.integral_comp' (fun z => ‖fderiv ℝ u z‖ ^ 2)
  rw [← hz, intervalIntegral.integral_of_le hab]
  simp only [intervalIntegral.integral_of_le hab']
  rw [← setIntegral_prod _ hi.integrableOn]
  exact setIntegral_le_integral hi (ae_of_all _ fun p => sq_nonneg _)

end Riemannian.Width
