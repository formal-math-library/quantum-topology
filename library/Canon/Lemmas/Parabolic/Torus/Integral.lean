/-
Integral calculus on the unit cube for periodic functions of several variables.
-/
import Canon.Lemmas.Parabolic.Torus.Quasilinear.Coercive
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Integration by parts, Sobolev embedding and interpolation on the torus

For smooth functions of period one in every variable, with the Sobolev sums `Parabolic.sob`:

* `Parabolic.integral_pd`, `Parabolic.integral_pd_mul`, `Parabolic.integral_field_mul`:
  integration by parts over the unit cube, also along a vector field;
* `Parabolic.integral_mul_alongField`: the same for `Parabolic.alongField`;
* `Parabolic.abs_integral_mul_le`, `Parabolic.abs_ip_le`: Cauchy–Schwarz inequalities;
* `Parabolic.exists_sq_jet_le`, `Parabolic.exists_integral_sq_jet_le`,
  `Parabolic.exists_integral_sq_fieldJet_le`: the jets against the Sobolev sums;
* `Parabolic.sq_le_sob`, `Parabolic.sq_pdl_le_sob`: the supremum is bounded by a Sobolev sum
  with `d` more derivatives;
* `Parabolic.sob_succ_le_sqrt`: interpolation between neighbouring orders;
* `Parabolic.tendsto_sob_zero`: a sequence bounded in every order and tending to zero in the mean
  tends to zero in every order.
-/

open scoped ContDiff Topology
open MeasureTheory Set Filter

noncomputable section

namespace Parabolic

variable {d : ℕ}

/-- A continuous function is integrable on the unit cube. -/
theorem integrableOn_cube {f : (Fin d → ℝ) → ℝ} (hf : Continuous f) : IntegrableOn f (cube d) :=
  hf.continuousOn.integrableOn_compact isCompact_cube

/-- The unit cube has volume one. -/
theorem volume_cube : volume (cube d) = 1 := by
  rw [cube, Real.volume_Icc_pi]
  simp

/-- The unit cube is measurable. -/
theorem measurableSet_cube : MeasurableSet (cube d) :=
  measurableSet_Icc

/-- The integral of a constant over the cube. -/
theorem setIntegral_cube_const (c : ℝ) : ∫ _x in cube d, c = c := by
  simp [Measure.real, volume_cube]

/-- A bound for the integral over the cube. -/
theorem setIntegral_cube_le {f : (Fin d → ℝ) → ℝ} (hf : Continuous f) {c : ℝ}
    (h : ∀ x ∈ cube d, f x ≤ c) : ∫ x in cube d, f x ≤ c := by
  refine (setIntegral_mono_on (integrableOn_cube hf) (integrableOn_cube continuous_const)
    measurableSet_cube h).trans ?_
  rw [setIntegral_cube_const]

/-! ### Slices -/

/-- The linear part of the insertion of a coordinate. -/
def insertCLM (i : Fin (d + 1)) : (Fin d → ℝ) →L[ℝ] (Fin (d + 1) → ℝ) :=
  ContinuousLinearMap.pi
    (i.insertNth 0 fun j => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j)

/-- Inserting a fixed value of one coordinate is affine. -/
theorem hasFDerivAt_insertNth (i : Fin (d + 1)) (s : ℝ) (y : Fin d → ℝ) :
    HasFDerivAt (fun y : Fin d → ℝ => (i.insertNth s y : Fin (d + 1) → ℝ)) (insertCLM i) y := by
  rw [hasFDerivAt_pi']
  intro k
  refine Fin.succAboveCases i ?_ ?_ k
  · refine (hasFDerivAt_const s y).congr_of_eventuallyEq ?_ |>.congr_fderiv ?_
    · exact Eventually.of_forall fun z => by simp
    · ext v; simp [insertCLM]
  · intro j
    refine (hasFDerivAt_apply j y).congr_of_eventuallyEq ?_ |>.congr_fderiv ?_
    · exact Eventually.of_forall fun z => by simp
    · ext v; simp [insertCLM]

/-- The insertion sends a coordinate vector to a coordinate vector. -/
theorem insertCLM_single (i : Fin (d + 1)) (j : Fin d) :
    insertCLM i (Pi.single j 1) = Pi.single (i.succAbove j) 1 := by
  funext k
  refine Fin.succAboveCases i ?_ ?_ k
  · simp [insertCLM, (Fin.succAbove_ne i j).symm]
  · intro l
    by_cases h : l = j
    · subst h; simp [insertCLM]
    · have h' : i.succAbove l ≠ i.succAbove j := fun e => h (Fin.succAbove_right_injective e)
      simp [insertCLM, h, h']

/-- A slice of a smooth function is smooth. -/
theorem contDiff_slice {f : (Fin (d + 1) → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin (d + 1))
    (s : ℝ) : ContDiff ℝ ∞ (fun y : Fin d → ℝ => f (i.insertNth s y)) := by
  refine hf.comp (contDiff_pi.2 fun k => ?_)
  refine Fin.succAboveCases i ?_ ?_ k
  · simpa using contDiff_const
  · intro j
    simpa using contDiff_apply ℝ ℝ j

/-- A partial derivative of a slice. -/
theorem pd_slice {f : (Fin (d + 1) → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin (d + 1))
    (s : ℝ) (j : Fin d) :
    pd j (fun y : Fin d → ℝ => f (i.insertNth s y)) =
      fun y => pd (i.succAbove j) f (i.insertNth s y) := by
  funext y
  have h := ((hf.differentiable (by simp)) (i.insertNth s y)).hasFDerivAt.comp y
    (hasFDerivAt_insertNth i s y)
  change fderiv ℝ _ y (Pi.single j 1) = _
  rw [show (fun y : Fin d → ℝ => f (i.insertNth s y)) = f ∘ fun y => i.insertNth s y from rfl,
    h.fderiv, ContinuousLinearMap.comp_apply, insertCLM_single]
  rfl

/-- A slice of a periodic function is periodic. -/
theorem IsPeriodic.slice {f : (Fin (d + 1) → ℝ) → ℝ} (hf : IsPeriodic f) (i : Fin (d + 1))
    (s : ℝ) : IsPeriodic (fun y : Fin d → ℝ => f (i.insertNth s y)) := by
  intro y j
  have e : (i.insertNth s (y + Pi.single j 1) : Fin (d + 1) → ℝ) =
      i.insertNth s y + Pi.single (i.succAbove j) 1 := by
    funext k
    refine Fin.succAboveCases i ?_ ?_ k
    · simp [(Fin.succAbove_ne i j).symm]
    · intro l
      by_cases h : l = j
      · subst h; simp
      · have h' : i.succAbove l ≠ i.succAbove j := fun e => h (Fin.succAbove_right_injective e)
        simp [h, h']
  simpa only [e] using hf (i.insertNth s y) (i.succAbove j)

/-- The derivative along the inserted coordinate. -/
theorem hasDerivAt_insertNth {f : (Fin (d + 1) → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    (i : Fin (d + 1)) (y : Fin d → ℝ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => f (i.insertNth t y)) (pd i f (i.insertNth t y)) t := by
  have h : HasDerivAt (fun t : ℝ => (i.insertNth t y : Fin (d + 1) → ℝ)) (Pi.single i 1) t := by
    rw [hasDerivAt_pi]
    intro k
    refine Fin.succAboveCases i ?_ ?_ k
    · simpa using hasDerivAt_id' t
    · intro j
      simpa [Fin.succAbove_ne i j] using hasDerivAt_const t (y j)
  exact ((hf.differentiable (by simp)) (i.insertNth t y)).hasFDerivAt.comp_hasDerivAt t h

/-- A periodic function is periodic along the inserted coordinate. -/
theorem IsPeriodic.insertNth_periodic {f : (Fin (d + 1) → ℝ) → ℝ} (hf : IsPeriodic f)
    (i : Fin (d + 1)) (y : Fin d → ℝ) : Function.Periodic (fun t : ℝ => f (i.insertNth t y)) 1 := by
  intro t
  have e : (i.insertNth (t + 1) y : Fin (d + 1) → ℝ) = i.insertNth t y + Pi.single i 1 := by
    funext k
    refine Fin.succAboveCases i ?_ ?_ k
    · simp
    · intro j; simp [Fin.succAbove_ne i j]
  change f (i.insertNth (t + 1) y) = _
  rw [e]
  exact hf _ i

/-- The insertion of a coordinate is jointly continuous. -/
theorem continuous_insertNth (i : Fin (d + 1)) :
    Continuous (fun p : ℝ × (Fin d → ℝ) => (i.insertNth p.1 p.2 : Fin (d + 1) → ℝ)) := by
  refine continuous_pi fun k => ?_
  refine Fin.succAboveCases i ?_ ?_ k
  · simpa using continuous_fst
  · intro j
    simp only [Fin.insertNth_apply_succAbove]
    fun_prop

/-- Integration over the cube in one coordinate after the others. -/
theorem setIntegral_cube_succ {f : (Fin (d + 1) → ℝ) → ℝ} (hf : Continuous f) (i : Fin (d + 1)) :
    ∫ x in cube (d + 1), f x = ∫ t in Icc (0 : ℝ) 1, ∫ y in cube d, f (i.insertNth t y) := by
  set e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) i).symm with he
  have hm : MeasurePreserving e := (volume_preserving_piFinSuccAbove
    (fun _ : Fin (d + 1) => ℝ) i).symm _
  have hpre : e ⁻¹' cube (d + 1) = Icc (0 : ℝ) 1 ×ˢ cube d := by
    ext ⟨t, y⟩
    have : e (t, y) = i.insertNth t y := rfl
    simp only [cube, mem_preimage, this, Fin.insertNth_mem_Icc, mem_prod, Pi.zero_apply,
      Pi.one_apply]
    rfl
  rw [← hm.setIntegral_preimage_emb e.measurableEmbedding, hpre, Measure.volume_eq_prod,
    setIntegral_prod]
  · rfl
  · have hc : Continuous fun z : ℝ × (Fin d → ℝ) => f (i.insertNth z.1 z.2) :=
      hf.comp (continuous_insertNth i)
    have h1 := hc.continuousOn.integrableOn_compact (μ := volume) (isCompact_Icc.prod isCompact_cube)
      (K := Icc (0 : ℝ) 1 ×ˢ cube d)
    rw [Measure.volume_eq_prod] at h1
    exact h1

/-- Integration over the cube in the other coordinates after one. -/
theorem setIntegral_cube_succ' {f : (Fin (d + 1) → ℝ) → ℝ} (hf : Continuous f)
    (i : Fin (d + 1)) :
    ∫ x in cube (d + 1), f x = ∫ y in cube d, ∫ t in Icc (0 : ℝ) 1, f (i.insertNth t y) := by
  rw [setIntegral_cube_succ hf i]
  refine integral_integral_swap ?_
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  exact (hf.comp (continuous_insertNth i)).continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_cube)

/-! ### Integration by parts -/

/-- The integral of a partial derivative of a periodic function vanishes. -/
theorem integral_pd {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (hp : IsPeriodic f) (i : Fin d) :
    ∫ x in cube d, pd i f x = 0 := by
  cases d with
  | zero => exact i.elim0
  | succ d =>
    rw [setIntegral_cube_succ' (contDiff_pd hf i).continuous i]
    refine (setIntegral_congr_fun measurableSet_cube fun y _ => ?_).trans (integral_zero _ _)
    change ∫ t in Icc (0 : ℝ) 1, pd i f (i.insertNth t y) = 0
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_insertNth hf i y t)
        (((contDiff_pd hf i).continuous.comp ((continuous_insertNth i).comp
          (continuous_id.prodMk continuous_const))).intervalIntegrable 0 1)]
    simpa using sub_eq_zero.2 ((hp.insertNth_periodic i y) 0)

/-- Integration by parts over the cube. -/
theorem integral_pd_mul {f g : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfp : IsPeriodic f) (hgp : IsPeriodic g) (i : Fin d) :
    ∫ x in cube d, pd i f x * g x = -∫ x in cube d, f x * pd i g x := by
  have h := integral_pd (f := f * g) (hf.mul hg) (hfp.mul hgp) i
  rw [pd_mul hf hg] at h
  simp only [Pi.add_apply, Pi.mul_apply] at h
  rw [integral_add (integrableOn_cube (hf.continuous.fun_mul (contDiff_pd hg i).continuous))
    (integrableOn_cube ((contDiff_pd hf i).continuous.fun_mul hg.continuous))] at h
  linarith

/-- Integration by parts along a vector field. -/
theorem integral_field_mul {b : Fin d → (Fin d → ℝ) → ℝ} (hb : ∀ a, ContDiff ℝ ∞ (b a))
    (hbp : ∀ a, IsPeriodic (b a)) {f g : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hfp : IsPeriodic f) (hgp : IsPeriodic g) :
    ∫ x in cube d, (∑ a, b a x * pd a f x) * g x =
      -(∫ x in cube d, f x * ∑ a, b a x * pd a g x) -
        ∫ x in cube d, f x * g x * ∑ a, pd a (b a) x := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum _ fun a _ => integrableOn_cube
      (((hb a).continuous.fun_mul (contDiff_pd hf a).continuous).fun_mul hg.continuous),
    integral_finsetSum _ fun a _ => integrableOn_cube
      (hf.continuous.fun_mul ((hb a).continuous.fun_mul (contDiff_pd hg a).continuous)),
    integral_finsetSum _ fun a _ => integrableOn_cube
      ((hf.continuous.fun_mul hg.continuous).fun_mul (contDiff_pd (hb a) a).continuous),
    ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h := integral_pd_mul hf ((hb a).mul hg) hfp ((hbp a).mul hgp) a
  rw [show (fun x => b a x * g x) = b a * g from rfl, pd_mul (hb a) hg] at h
  simp only [Pi.mul_apply, Pi.add_apply, mul_add] at h
  rw [integral_add (integrableOn_cube (hf.continuous.fun_mul ((hb a).continuous.fun_mul
      (contDiff_pd hg a).continuous))) (integrableOn_cube (hf.continuous.fun_mul
      ((contDiff_pd (hb a) a).continuous.fun_mul hg.continuous)))] at h
  rw [show (∫ x in cube d, b a x * pd a f x * g x) = ∫ x in cube d, pd a f x * (b a x * g x) from
      setIntegral_congr_fun measurableSet_cube fun x _ => by ring, h,
    show (∫ x in cube d, f x * g x * pd a (b a) x) =
      ∫ x in cube d, f x * (pd a (b a) x * g x) from
      setIntegral_congr_fun measurableSet_cube fun x _ => by ring]
  ring

/-- The Cauchy–Schwarz inequality on the cube. -/
theorem sq_integral_mul_le {f g : (Fin d → ℝ) → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ x in cube d, f x * g x) ^ 2 ≤
      (∫ x in cube d, f x ^ 2) * ∫ x in cube d, g x ^ 2 := by
  have key : ∀ t : ℝ, 0 ≤ (∫ x in cube d, g x ^ 2) * (t * t) +
      (2 * ∫ x in cube d, f x * g x) * t + ∫ x in cube d, f x ^ 2 := by
    intro t
    have e : ∫ x in cube d, (t * g x + f x) ^ 2 = (∫ x in cube d, g x ^ 2) * (t * t) +
        (2 * ∫ x in cube d, f x * g x) * t + ∫ x in cube d, f x ^ 2 := by
      calc ∫ x in cube d, (t * g x + f x) ^ 2
          = ∫ x in cube d, (t * t * g x ^ 2 + 2 * t * (f x * g x) + f x ^ 2) := by
            congr 1; funext x; ring
        _ = _ := by
            rw [integral_add (integrableOn_cube (by fun_prop)) (integrableOn_cube (by fun_prop)),
              integral_add (integrableOn_cube (by fun_prop)) (integrableOn_cube (by fun_prop)),
              integral_const_mul, integral_const_mul]
            ring
    rw [← e]
    exact integral_nonneg fun x => sq_nonneg _
  have := discrim_le_zero key
  simp only [discrim] at this
  nlinarith

/-- The Cauchy–Schwarz inequality on the cube, with square roots. -/
theorem abs_integral_mul_le {f g : (Fin d → ℝ) → ℝ} (hf : Continuous f) (hg : Continuous g) :
    |∫ x in cube d, f x * g x| ≤
      √(∫ x in cube d, f x ^ 2) * √(∫ x in cube d, g x ^ 2) := by
  rw [← Real.sqrt_mul (integral_nonneg fun x => sq_nonneg (f x)), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (sq_integral_mul_le hf hg)

/-! ### Comparing Sobolev sums -/

/-- Sobolev sums increase with the order. -/
theorem sob_mono {j k : ℕ} (h : j ≤ k) (f : (Fin d → ℝ) → ℝ) : sob j f ≤ sob k f :=
  monotone_nat_of_le_succ (f := fun n => sob n f) (fun n => sob_le_succ n f) h

/-- The Sobolev sum of an iterated derivative. -/
theorem sob_pdl_le (k : ℕ) (f : (Fin d → ℝ) → ℝ) (l : List (Fin d)) :
    sob k (pdl l f) ≤ sob (k + l.length) f := by
  induction l generalizing k with
  | nil => simp
  | cons i l ih =>
    rw [pdl_cons, List.length_cons, ← add_assoc, add_right_comm]
    exact (sob_pd_le k _ i).trans (ih (k + 1))

/-- The mean square of a derivative is bounded by every Sobolev sum of at least its order. -/
theorem integral_sq_pdl_le {k : ℕ} (f : (Fin d → ℝ) → ℝ) (l : List (Fin d)) (h : l.length ≤ k) :
    ∫ x in cube d, pdl l f x ^ 2 ≤ sob k f :=
  (sob_pdl_le 0 f l).trans ((zero_add l.length).symm ▸ sob_mono h f)

/-- A Sobolev sum is bounded by the bounds of the derivatives up to its order. -/
theorem sob_le_of_abs_pdl_le (k : ℕ) {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) {M : ℝ}
    (h : ∀ l : List (Fin d), l.length ≤ k → ∀ x ∈ cube d, |pdl l f x| ≤ M) :
    sob k f ≤ ((d : ℝ) + 1) ^ k * M ^ 2 := by
  induction k generalizing f with
  | zero =>
    simp only [pow_zero, one_mul]
    exact setIntegral_cube_le (hf.continuous.pow 2) fun x hx =>
      sq_le_sq' (abs_le.1 (h [] le_rfl x hx)).1 (abs_le.1 (h [] le_rfl x hx)).2
  | succ k ih =>
    have h0 : ∫ x in cube d, f x ^ 2 ≤ M ^ 2 :=
      setIntegral_cube_le (hf.continuous.pow 2) fun x hx =>
        sq_le_sq' (abs_le.1 (h [] (Nat.zero_le _) x hx)).1 (abs_le.1 (h [] (Nat.zero_le _) x hx)).2
    have h1 : ∀ i, sob k (pd i f) ≤ ((d : ℝ) + 1) ^ k * M ^ 2 := fun i =>
      ih (contDiff_pd hf i) fun l hl x hx => by
        simpa [pdl_append] using h (l ++ [i]) (by simpa using hl) x hx
    calc sob (k + 1) f ≤ M ^ 2 + ∑ _i : Fin d, ((d : ℝ) + 1) ^ k * M ^ 2 :=
          add_le_add h0 (Finset.sum_le_sum fun i _ => h1 i)
      _ ≤ ((d : ℝ) + 1) ^ (k + 1) * M ^ 2 := by
          have : (1 : ℝ) ≤ ((d : ℝ) + 1) ^ k := one_le_pow₀ (by simp)
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_succ]
          nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg M)]

/-! ### The supremum bound -/

/-- The square of a periodic function of one variable is bounded by its mean square and that of
its derivative. -/
theorem sq_le_integral_periodic {g g' : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (g' t) t)
    (hc : Continuous g') (hp : Function.Periodic g 1) (x : ℝ) :
    g x ^ 2 ≤ 2 * (∫ t in Icc (0 : ℝ) 1, g t ^ 2) + ∫ t in Icc (0 : ℝ) 1, g' t ^ 2 := by
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun t => (hg t).continuousAt
  obtain ⟨z, hz, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
    (hgc.pow 2).continuousOn (s := Icc (0 : ℝ) 1)
  have hgz : g z ^ 2 ≤ ∫ t in Icc (0 : ℝ) 1, g t ^ 2 := by
    have := setIntegral_mono_on (μ := volume) (f := fun _ : ℝ => g z ^ 2)
      (continuous_const.continuousOn.integrableOn_compact isCompact_Icc)
      ((hgc.pow 2).continuousOn.integrableOn_compact isCompact_Icc) measurableSet_Icc
      fun t ht => isMinOn_iff.1 hmin t ht
    simpa [Measure.real] using this
  obtain ⟨y, hy, he⟩ := hp.exists_mem_Ico₀ one_pos x
  rw [he]
  have hftc : ∫ t in z..y, 2 * g t * g' t = g y ^ 2 - g z ^ 2 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => by simpa using (hg t).fun_pow 2)
      (((continuous_const.mul hgc).mul hc).intervalIntegrable _ _)
  have hb : |∫ t in z..y, 2 * g t * g' t| ≤
      ∫ t in Icc (0 : ℝ) 1, (g t ^ 2 + g' t ^ 2) := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm_uIoc).trans ?_
    refine (setIntegral_mono_on ?_ ?_ measurableSet_uIoc fun t _ => ?_).trans
      (setIntegral_mono_set ?_ ?_ ?_)
    · exact (Continuous.norm (by fun_prop)).continuousOn.integrableOn_compact isCompact_uIcc
        |>.mono_set uIoc_subset_uIcc
    · exact (Continuous.continuousOn (by fun_prop)).integrableOn_compact isCompact_uIcc
        |>.mono_set uIoc_subset_uIcc
    · rw [Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith [sq_nonneg (g t - g' t), sq_nonneg (g t + g' t)]
    · exact (Continuous.continuousOn (by fun_prop)).integrableOn_compact isCompact_Icc
    · exact Eventually.of_forall fun t => by positivity
    · exact Eventually.of_forall (uIoc_subset_uIcc.trans (uIcc_subset_Icc hz (Ico_subset_Icc_self hy)))
  rw [integral_add ((Continuous.continuousOn (by fun_prop)).integrableOn_compact isCompact_Icc)
    ((Continuous.continuousOn (by fun_prop)).integrableOn_compact isCompact_Icc)] at hb
  have := le_abs_self (∫ t in z..y, 2 * g t * g' t)
  linarith

/-- A mean square over slices depends continuously on the slice. -/
theorem continuous_sob_slice {f : (Fin (d + 1) → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    (i : Fin (d + 1)) (k : ℕ) :
    Continuous fun s : ℝ => sob k (fun y : Fin d → ℝ => f (i.insertNth s y)) := by
  induction k generalizing f with
  | zero =>
    refine continuous_parametric_integral_of_continuous ?_ isCompact_cube
    exact (hf.continuous.comp (continuous_insertNth i)).pow 2
  | succ k ih =>
    simp only [sob, pd_slice hf]
    refine Continuous.add ?_ (continuous_finsetSum _ fun j _ => ih (contDiff_pd hf _))
    refine continuous_parametric_integral_of_continuous ?_ isCompact_cube
    exact (hf.continuous.comp (continuous_insertNth i)).pow 2

/-- The Sobolev sums of the slices integrate to at most the Sobolev sum. -/
theorem integral_sob_slice_le {f : (Fin (d + 1) → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    (i : Fin (d + 1)) (k : ℕ) :
    ∫ s in Icc (0 : ℝ) 1, sob k (fun y : Fin d → ℝ => f (i.insertNth s y)) ≤ sob k f := by
  induction k generalizing f with
  | zero => exact (setIntegral_cube_succ (hf.continuous.pow 2) i).symm.le
  | succ k ih =>
    simp only [sob, pd_slice hf]
    have hc : Continuous fun s : ℝ => ∫ y in cube d, f (i.insertNth s y) ^ 2 :=
      continuous_parametric_integral_of_continuous
        ((hf.continuous.comp (continuous_insertNth i)).pow 2) isCompact_cube
    have hk : ∀ j : Fin (d + 1), Continuous fun s : ℝ =>
        sob k (fun y : Fin d → ℝ => pd j f (i.insertNth s y)) := fun j =>
      continuous_sob_slice (contDiff_pd hf j) i k
    rw [integral_add (hc.continuousOn.integrableOn_compact isCompact_Icc)
      ((continuous_finsetSum _ fun j _ => hk _).continuousOn.integrableOn_compact isCompact_Icc),
      integral_finsetSum _ fun j _ => (hk _).continuousOn.integrableOn_compact isCompact_Icc]
    refine add_le_add (setIntegral_cube_succ (hf.continuous.pow 2) i).symm.le ?_
    refine (Finset.sum_le_sum fun j _ => ih (contDiff_pd hf (i.succAbove j))).trans ?_
    rw [Fin.sum_univ_succAbove (fun j => sob k (pd j f)) i]
    exact le_add_of_nonneg_left (sob_nonneg _ _)

/-- The supremum of a periodic function is bounded by the Sobolev sum of order `d`. -/
theorem sq_le_sob {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (hp : IsPeriodic f)
    (x : Fin d → ℝ) : f x ^ 2 ≤ 3 ^ d * sob d f := by
  induction d with
  | zero =>
    have : (fun y => f y ^ 2) = fun _ => f x ^ 2 := funext fun y => by rw [Subsingleton.elim y x]
    rw [pow_zero, one_mul, sob, this, setIntegral_cube_const]
  | succ d ih =>
    obtain ⟨s, y, rfl⟩ : ∃ (s : ℝ) (y : Fin d → ℝ), x = (0 : Fin (d + 1)).insertNth s y :=
      ⟨x 0, (0 : Fin (d + 1)).removeNth x, (Fin.insertNth_self_removeNth _ x).symm⟩
    have h1 := sq_le_integral_periodic (fun t => hasDerivAt_insertNth hf 0 y t)
      ((contDiff_pd hf 0).continuous.comp ((continuous_insertNth 0).comp
        (continuous_id.prodMk continuous_const))) (hp.insertNth_periodic 0 y) s
    have h2 : ∀ F : (Fin (d + 1) → ℝ) → ℝ, ContDiff ℝ ∞ F → IsPeriodic F →
        ∫ t in Icc (0 : ℝ) 1, F ((0 : Fin (d + 1)).insertNth t y) ^ 2 ≤ 3 ^ d * sob d F := by
      intro F hF hFp
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (integral_sob_slice_le hF 0 d) (by positivity))
      rw [← integral_const_mul]
      refine setIntegral_mono_on ?_ ?_ measurableSet_Icc fun t _ =>
        ih (contDiff_slice hF 0 t) (hFp.slice 0 t) y
      · exact ((hF.continuous.comp ((continuous_insertNth 0).comp
          (continuous_id.prodMk continuous_const))).pow 2).continuousOn.integrableOn_compact
            isCompact_Icc
      · exact (continuous_const.mul
          (continuous_sob_slice hF 0 d)).continuousOn.integrableOn_compact isCompact_Icc
    have h3 := h2 f hf hp
    have h4 := h2 (pd 0 f) (contDiff_pd hf 0) (hp.pd 0)
    have h5 := sob_le_succ d f
    have h6 := sob_pd_le d f 0
    have h7 : (0 : ℝ) < 3 ^ d := by positivity
    rw [show (3 : ℝ) ^ (d + 1) = 3 ^ d * 3 from pow_succ 3 d]
    nlinarith [mul_le_mul_of_nonneg_left h5 h7.le, mul_le_mul_of_nonneg_left h6 h7.le]

/-- The supremum of a derivative is bounded by the Sobolev sum with `d` more derivatives. -/
theorem sq_pdl_le_sob {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (hp : IsPeriodic f)
    (l : List (Fin d)) (x : Fin d → ℝ) : pdl l f x ^ 2 ≤ 3 ^ d * sob (d + l.length) f :=
  (sq_le_sob (contDiff_pdl hf l) (hp.pdl l) x).trans
    (mul_le_mul_of_nonneg_left (sob_pdl_le d f l) (by positivity))

/-- The supremum of a derivative is bounded by the root of the Sobolev sum with `d` more
derivatives. -/
theorem abs_pdl_le_sqrt_sob {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (hp : IsPeriodic f)
    (l : List (Fin d)) {k : ℕ} (hk : d + l.length ≤ k) (x : Fin d → ℝ) :
    |pdl l f x| ≤ √(3 ^ d * sob k f) := by
  refine Real.abs_le_sqrt ((sq_pdl_le_sob hf hp l x).trans ?_)
  exact mul_le_mul_of_nonneg_left (sob_mono hk f) (by positivity)

/-! ### Interpolation -/

/-- The mean square of a derivative between those of the function and of the second derivative. -/
theorem integral_sq_pd_le {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (hp : IsPeriodic f)
    (i : Fin d) :
    ∫ x in cube d, pd i f x ^ 2 ≤
      √(∫ x in cube d, f x ^ 2) * √(∫ x in cube d, pd i (pd i f) x ^ 2) := by
  have h := integral_pd_mul hf (contDiff_pd hf i) hp (hp.pd i) i
  simp only [← sq] at h
  rw [h]
  exact (neg_le_abs _).trans
    (abs_integral_mul_le hf.continuous (contDiff_pd (contDiff_pd hf i) i).continuous)

/-- Interpolation between neighbouring Sobolev sums. -/
theorem sob_succ_le_sqrt (k : ℕ) {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : IsPeriodic f) :
    sob (k + 1) f ≤ ((d : ℝ) + 1 + k) * √(sob k f * sob (k + 2) f) := by
  induction k generalizing f with
  | zero =>
    have hn := sob_nonneg 0 f
    have h1 : sob 0 f ≤ √(sob 0 f * sob 2 f) :=
      le_trans (by rw [Real.sqrt_mul_self hn])
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (sob_mono (Nat.zero_le 2) f) hn))
    have h2 : ∀ i, sob 0 (pd i f) ≤ √(sob 0 f * sob 2 f) := by
      intro i
      rw [Real.sqrt_mul hn]
      exact (integral_sq_pd_le hf hp i).trans (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (integral_sq_pdl_le f [i, i] le_rfl)) (Real.sqrt_nonneg _))
    calc sob 1 f = sob 0 f + ∑ i, sob 0 (pd i f) := rfl
      _ ≤ √(sob 0 f * sob 2 f) + ∑ _i : Fin d, √(sob 0 f * sob 2 f) :=
          add_le_add h1 (Finset.sum_le_sum fun i _ => h2 i)
      _ = _ := by simp; ring
  | succ k ih =>
    have hC : (0 : ℝ) ≤ (d : ℝ) + 1 + k := by positivity
    have hn : ∀ j g, 0 ≤ sob (d := d) j g := sob_nonneg
    have h0 : ∫ x in cube d, f x ^ 2 ≤ √(sob (k + 1) f * sob (k + 3) f) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [sq]
      exact mul_le_mul (sob_mono (Nat.zero_le (k + 1)) f) (sob_mono (Nat.zero_le (k + 3)) f)
        (hn 0 f) (hn _ f)
    have h1 : ∀ j, ∑ i, sob j (pd i f) ≤ sob (j + 1) f := fun j =>
      le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)
    calc sob (k + 1 + 1) f
        = (∫ x in cube d, f x ^ 2) + ∑ i, sob (k + 1) (pd i f) := rfl
      _ ≤ √(sob (k + 1) f * sob (k + 3) f) +
          ((d : ℝ) + 1 + k) * ∑ i, √(sob k (pd i f)) * √(sob (k + 2) (pd i f)) := by
          refine add_le_add h0 ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← Real.sqrt_mul (hn _ _)]
          exact ih (contDiff_pd hf i) (hp.pd i)
      _ ≤ √(sob (k + 1) f * sob (k + 3) f) +
          ((d : ℝ) + 1 + k) * √(sob (k + 1) f * sob (k + 3) f) := by
          refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hC)
          refine (Real.sum_sqrt_mul_sqrt_le _ (fun i => hn _ _) fun i => hn _ _).trans ?_
          rw [Real.sqrt_mul (hn _ _)]
          exact mul_le_mul (Real.sqrt_le_sqrt (h1 k)) (Real.sqrt_le_sqrt (h1 (k + 2)))
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = _ := by push_cast; ring

/-- Smooth periodic functions bounded in every order and tending to zero in the mean square tend
to zero in every order. -/
theorem tendsto_sob_zero {α : Type*} {L : Filter α} {f : α → (Fin d → ℝ) → ℝ}
    (hf : ∀ a, ContDiff ℝ ∞ (f a)) (hp : ∀ a, IsPeriodic (f a))
    (hbd : ∀ k, ∃ C, ∀ᶠ a in L, sob k (f a) ≤ C)
    (h0 : Tendsto (fun a => sob 0 (f a)) L (𝓝 0)) (k : ℕ) :
    Tendsto (fun a => sob k (f a)) L (𝓝 0) := by
  induction k with
  | zero => exact h0
  | succ k ih =>
    obtain ⟨C, hC⟩ := hbd (k + 2)
    have hlim : Tendsto (fun a => ((d : ℝ) + 1 + k) * √(sob k (f a) * C)) L (𝓝 0) := by
      simpa using ((ih.mul_const C).sqrt).const_mul ((d : ℝ) + 1 + k)
    refine squeeze_zero' (Eventually.of_forall fun a => sob_nonneg _ _) ?_ hlim
    filter_upwards [hC] with a ha
    exact (sob_succ_le_sqrt k (hf a) (hp a)).trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ha (sob_nonneg _ _))) (by positivity))

/-- The interpolation inequality for a first derivative, with Sobolev sums. -/
theorem sob_zero_pd_le {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (hp : IsPeriodic f)
    (i : Fin d) : sob 0 (pd i f) ≤ √(sob 0 f) * √(sob 2 f) :=
  (integral_sq_pd_le hf hp i).trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (integral_sq_pdl_le f [i, i] le_rfl)) (Real.sqrt_nonneg _))

/-! ### Derivatives along fields, the inner products and the jets -/

variable {L : ℕ}

/-- Integration by parts for a derivative along a field. -/
theorem integral_mul_alongField {X : (Fin d → ℝ) → Fin d → ℝ} (hX : ContDiff ℝ ∞ X)
    (hXp : ∀ x p, X (x + Pi.single p 1) = X x) {f h : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hh : ContDiff ℝ ∞ h) (hfp : IsPeriodic f) (hhp : IsPeriodic h) :
    ∫ x in cube d, h x * alongField X f x =
      -∫ x in cube d, (alongField X h x + (∑ p, pd p (fun y => X y p) x) * h x) * f x := by
  have hb : ∀ a, ContDiff ℝ ∞ fun y => X y a := contDiff_pi.1 hX
  have hq := integral_field_mul (b := fun a y => X y a) hb
    (fun a x i => congrFun (hXp x i) a) hf hh hfp hhp
  have c1 : Continuous fun x => f x * alongField X h x :=
    hf.continuous.fun_mul (contDiff_alongField hX hh).continuous
  have c2 : Continuous fun x => f x * h x * ∑ a, pd a (fun y => X y a) x :=
    (hf.continuous.fun_mul hh.continuous).fun_mul
      (continuous_finsetSum _ fun a _ => (contDiff_pd (hb a) a).continuous)
  have hE : ∀ q x, ∑ a, X x a * pd a q x = alongField X q x := fun q x => by
    simp [alongField_eq_sum]
  simp only [hE] at hq
  calc ∫ x in cube d, h x * alongField X f x
      = ∫ x in cube d, alongField X f x * h x := by simp only [mul_comm]
    _ = -((∫ x in cube d, f x * alongField X h x) +
          ∫ x in cube d, f x * h x * ∑ a, pd a (fun y => X y a) x) := by rw [hq]; ring
    _ = _ := by
        rw [← integral_add (integrableOn_cube c1) (integrableOn_cube c2)]
        congr 2; funext x; ring

/-- The inner products are symmetric. -/
theorem ip_symm (k : ℕ) (f h : (Fin d → ℝ) → ℝ) : ip k f h = ip k h f := by
  induction k generalizing f h with
  | zero => simp only [ip, mul_comm]
  | succ k ih => simp only [ip, mul_comm, fun i => ih (pd i f) (pd i h)]

/-- On the diagonal an inner product is the Sobolev sum. -/
theorem ip_self (k : ℕ) (f : (Fin d → ℝ) → ℝ) : ip k f f = sob k f := by
  induction k generalizing f with
  | zero => simp only [ip, sob, sq]
  | succ k ih => simp only [ip, sob, sq, ih]

/-- The Cauchy–Schwarz inequality for the inner products. -/
theorem abs_ip_le (k : ℕ) {f h : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (hh : ContDiff ℝ ∞ h) :
    |ip k f h| ≤ √(sob k f) * √(sob k h) := by
  induction k generalizing f h with
  | zero => exact abs_integral_mul_le hf.continuous hh.continuous
  | succ k ih =>
    have n : ∀ g : (Fin d → ℝ) → ℝ, 0 ≤ ∫ x in cube d, g x ^ 2 := fun g =>
      integral_nonneg fun _ => sq_nonneg _
    calc |ip (k + 1) f h|
        ≤ |∫ x in cube d, f x * h x| + |∑ i, ip k (pd i f) (pd i h)| := abs_add_le _ _
      _ ≤ √(∫ x in cube d, f x ^ 2) * √(∫ x in cube d, h x ^ 2) +
          √(∑ i, sob k (pd i f)) * √(∑ i, sob k (pd i h)) := by
          refine add_le_add (abs_integral_mul_le hf.continuous hh.continuous) ?_
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          refine (Finset.sum_le_sum fun i _ => ih (contDiff_pd hf i) (contDiff_pd hh i)).trans ?_
          exact Real.sum_sqrt_mul_sqrt_le _ (fun i => sob_nonneg _ _) fun i => sob_nonneg _ _
      _ ≤ _ := by
          have := Real.sum_sqrt_mul_sqrt_le (Finset.univ : Finset Bool)
            (f := fun b => bif b then ∫ x in cube d, f x ^ 2 else ∑ i, sob k (pd i f))
            (g := fun b => bif b then ∫ x in cube d, h x ^ 2 else ∑ i, sob k (pd i h))
            (fun b => by cases b <;> simp [n, Finset.sum_nonneg, sob_nonneg])
            (fun b => by cases b <;> simp [n, Finset.sum_nonneg, sob_nonneg])
          simpa [sob, Fintype.sum_bool] using this

/-- The supremum of a jet is bounded by a Sobolev sum with `d` more derivatives. -/
theorem exists_sq_jet_le (d k : ℕ) : ∃ C, 0 ≤ C ∧ ∀ f : (Fin d → ℝ) → ℝ, ContDiff ℝ ∞ f →
    IsPeriodic f → ∀ x, jet k f x ^ 2 ≤ C * sob (k + d) f := by
  have key : ∀ f : (Fin d → ℝ) → ℝ, ContDiff ℝ ∞ f → IsPeriodic f → ∀ x,
      0 ≤ jet k f x ∧ jet k f x ≤ ((d : ℝ) + 1) ^ k * √(3 ^ d * sob (k + d) f) := by
    induction k with
    | zero =>
      intro f hf hp x
      refine ⟨abs_nonneg _, ?_⟩
      rw [pow_zero, one_mul]
      exact abs_pdl_le_sqrt_sob hf hp [] (by simp) x
    | succ k ih =>
      intro f hf hp x
      refine ⟨add_nonneg (abs_nonneg _)
        (Finset.sum_nonneg fun i _ => (ih _ (contDiff_pd hf i) (hp.pd i) x).1), ?_⟩
      set S := √(3 ^ d * sob (k + 1 + d) f)
      have h0 : |f x| ≤ S := abs_pdl_le_sqrt_sob hf hp [] (by simp) x
      have h1 : ∀ i, jet k (pd i f) x ≤ ((d : ℝ) + 1) ^ k * S := fun i => by
        refine (ih _ (contDiff_pd hf i) (hp.pd i) x).2.trans
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_
            (by positivity))) (by positivity))
        rw [show k + 1 + d = k + d + 1 by omega]
        exact sob_pd_le _ _ _
      have h2 : (1 : ℝ) ≤ ((d : ℝ) + 1) ^ k := one_le_pow₀ (by simp)
      calc jet (k + 1) f x ≤ S + ∑ _i : Fin d, ((d : ℝ) + 1) ^ k * S :=
            add_le_add h0 (Finset.sum_le_sum fun i _ => h1 i)
        _ ≤ ((d : ℝ) + 1) ^ (k + 1) * S := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              pow_succ]
            nlinarith [mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg (3 ^ d * sob (k + 1 + d) f))]
  refine ⟨(((d : ℝ) + 1) ^ k) ^ 2 * 3 ^ d, by positivity, fun f hf hp x => ?_⟩
  calc jet k f x ^ 2 ≤ (((d : ℝ) + 1) ^ k * √(3 ^ d * sob (k + d) f)) ^ 2 :=
        pow_le_pow_left₀ (key f hf hp x).1 (key f hf hp x).2 2
    _ = _ := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg (by positivity) (sob_nonneg _ _))]
        ring

/-- The square of a sum of a term and finitely many others, against the sum of the squares. -/
theorem sq_add_sum_le {ι : Type*} [Fintype ι] (a : ℝ) (g : ι → ℝ) :
    (a + ∑ i, g i) ^ 2 ≤ ((Fintype.card ι : ℝ) + 1) * (a ^ 2 + ∑ i, g i ^ 2) := by
  have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Option ι)))
    (f := fun o => o.elim a g)
  simpa [Fintype.sum_option] using this

/-- The mean square of a jet is bounded by the Sobolev sum of its order. -/
theorem exists_integral_sq_jet_le (d k : ℕ) : ∃ C, 0 ≤ C ∧ ∀ f : (Fin d → ℝ) → ℝ,
    ContDiff ℝ ∞ f → ∫ x in cube d, jet k f x ^ 2 ≤ C * sob k f := by
  refine ⟨((d : ℝ) + 1) ^ k, by positivity, ?_⟩
  induction k with
  | zero => intro f hf; simp [jet, sob, sq_abs]
  | succ k ih =>
    intro f hf
    have c0 : Continuous fun x => |f x| ^ 2 := hf.continuous.abs.pow 2
    have cj : ∀ i, Continuous fun x => jet k (pd i f) x ^ 2 := fun i =>
      (continuous_jet k (contDiff_pd hf i)).pow 2
    calc ∫ x in cube d, jet (k + 1) f x ^ 2
        ≤ ∫ x in cube d, ((d : ℝ) + 1) * (|f x| ^ 2 + ∑ i, jet k (pd i f) x ^ 2) := by
          refine setIntegral_mono_on (integrableOn_cube ((continuous_jet _ hf).pow 2))
            (integrableOn_cube ?_) measurableSet_cube fun x _ => ?_
          · exact continuous_const.fun_mul (c0.add (continuous_finsetSum _ fun i _ => cj i))
          · simpa [jet] using sq_add_sum_le |f x| fun i => jet k (pd i f) x
      _ = ((d : ℝ) + 1) *
          ((∫ x in cube d, f x ^ 2) + ∑ i, ∫ x in cube d, jet k (pd i f) x ^ 2) := by
          rw [integral_const_mul, integral_add (integrableOn_cube c0)
            (integrableOn_cube (continuous_finsetSum _ fun i _ => cj i)),
            integral_finsetSum _ fun i _ => integrableOn_cube (cj i)]
          simp only [sq_abs]
      _ ≤ ((d : ℝ) + 1) * (((d : ℝ) + 1) ^ k * sob (k + 1) f) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          simp only [sob, mul_add, Finset.mul_sum]
          exact add_le_add (le_mul_of_one_le_left (integral_nonneg fun _ => sq_nonneg _)
            (one_le_pow₀ (by simp))) (Finset.sum_le_sum fun i _ => ih _ (contDiff_pd hf i))
      _ = _ := by rw [pow_succ]; ring

/-- The mean square of a field jet is bounded by the dissipation of its order. -/
theorem exists_integral_sq_fieldJet_le {X : Fin L → (Fin d → ℝ) → Fin d → ℝ}
    (hX : ∀ a, ContDiff ℝ ∞ (X a)) (k : ℕ) : ∃ C, 0 ≤ C ∧ ∀ f : (Fin d → ℝ) → ℝ,
    ContDiff ℝ ∞ f → ∫ x in cube d, fieldJet X k f x ^ 2 ≤ C * fieldSob X k f := by
  refine ⟨((d : ℝ) + 1) ^ k * ((L : ℝ) + 1) ^ (k + 1), by positivity, ?_⟩
  have hsq : ∀ g : Fin L → ℝ, (∑ a, g a) ^ 2 ≤ ((L : ℝ) + 1) * ∑ a, g a ^ 2 := fun g =>
    (sq_sum_le_card_mul_sum_sq (f := g)).trans (by
      simpa using mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (Finset.sum_nonneg fun a _ => sq_nonneg (g a)))
  induction k with
  | zero =>
    intro f hf
    have ca : ∀ a, Continuous fun x => |alongField (X a) f x| ^ 2 := fun a =>
      (contDiff_alongField (hX a) hf).continuous.abs.pow 2
    calc ∫ x in cube d, fieldJet X 0 f x ^ 2
        ≤ ∫ x in cube d, ((L : ℝ) + 1) * ∑ a, |alongField (X a) f x| ^ 2 :=
          setIntegral_mono_on (integrableOn_cube ((continuous_fieldJet hX 0 hf).pow 2))
            (integrableOn_cube (continuous_const.fun_mul (continuous_finsetSum _ fun a _ => ca a)))
            measurableSet_cube fun x _ => hsq _
      _ = _ := by
          rw [integral_const_mul, integral_finsetSum _ fun a _ => integrableOn_cube (ca a)]
          simp [fieldSob, sq_abs]
  | succ k ih =>
    intro f hf
    have ca : ∀ a, Continuous fun x => |alongField (X a) f x| ^ 2 := fun a =>
      (contDiff_alongField (hX a) hf).continuous.abs.pow 2
    have c0 : Continuous fun x => ((L : ℝ) + 1) * ∑ a, |alongField (X a) f x| ^ 2 :=
      continuous_const.fun_mul (continuous_finsetSum _ fun a _ => ca a)
    have cj : ∀ i, Continuous fun x => fieldJet X k (pd i f) x ^ 2 := fun i =>
      (continuous_fieldJet hX k (contDiff_pd hf i)).pow 2
    calc ∫ x in cube d, fieldJet X (k + 1) f x ^ 2
        ≤ ∫ x in cube d, ((d : ℝ) + 1) * ((((L : ℝ) + 1) * ∑ a, |alongField (X a) f x| ^ 2) +
            ∑ i, fieldJet X k (pd i f) x ^ 2) := by
          refine setIntegral_mono_on (integrableOn_cube ((continuous_fieldJet hX _ hf).pow 2))
            (integrableOn_cube ?_) measurableSet_cube fun x _ => ?_
          · exact continuous_const.fun_mul (c0.add (continuous_finsetSum _ fun i _ => cj i))
          · refine (sq_add_sum_le (∑ a, |alongField (X a) f x|)
              fun i => fieldJet X k (pd i f) x).trans ?_
            simpa using mul_le_mul_of_nonneg_left (add_le_add (hsq fun a => |alongField (X a) f x|) le_rfl)
              (by positivity : (0 : ℝ) ≤ (d : ℝ) + 1)
      _ = ((d : ℝ) + 1) * (((L : ℝ) + 1) * (∑ a, ∫ x in cube d, alongField (X a) f x ^ 2) +
            ∑ i, ∫ x in cube d, fieldJet X k (pd i f) x ^ 2) := by
          rw [integral_const_mul, integral_add (integrableOn_cube c0)
            (integrableOn_cube (continuous_finsetSum _ fun i _ => cj i)),
            integral_finsetSum _ fun i _ => integrableOn_cube (cj i), integral_const_mul,
            integral_finsetSum _ fun a _ => integrableOn_cube (ca a)]
          simp only [sq_abs]
      _ ≤ ((d : ℝ) + 1) * (((d : ℝ) + 1) ^ k * ((L : ℝ) + 1) ^ (k + 2) *
            fieldSob X (k + 1) f) := by
          have h1 : (1 : ℝ) ≤ ((d : ℝ) + 1) ^ k := one_le_pow₀ (by simp)
          have hL : (1 : ℝ) ≤ (L : ℝ) + 1 := by simp
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          simp only [fieldSob, mul_add, Finset.mul_sum]
          refine add_le_add (Finset.sum_le_sum fun a _ => ?_) (Finset.sum_le_sum fun i _ => ?_)
          · refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ => sq_nonneg _)
            calc (L : ℝ) + 1 ≤ ((L : ℝ) + 1) ^ (k + 2) := le_self_pow₀ hL (by omega)
              _ ≤ _ := le_mul_of_one_le_left (by positivity) h1
          · refine (ih _ (contDiff_pd hf i)).trans (mul_le_mul_of_nonneg_right ?_ (fieldSob_nonneg _ _ _))
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by omega)) (by positivity)
      _ = _ := by ring

end Parabolic
