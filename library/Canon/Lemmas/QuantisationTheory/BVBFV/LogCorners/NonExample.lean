/-
Two fields on the circle whose integral against an oscillating kernel is no configuration sum.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.TwoPointKernel
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.PointPushforward
import Mathlib.Analysis.Polynomial.Basic

/-!
# The condition at the corners is a condition

The integral over pairs of distinct points of the circle of the cosine of the reciprocal of
their distance against two fields converges and its form is smooth off the diagonal.  It is no
configuration sum: the kernel would be, as the points meet, a polynomial in the logarithm of
their distance up to an error tending to zero, hence would have a limit.

## Main results

* `QuantisationTheory.BVBFV.isSmooth_oscillatingTerm`: the term is smooth.
* `QuantisationTheory.BVBFV.isConfigurationIntegrable_oscillatingTerm`: its integrals converge.
* `QuantisationTheory.BVBFV.not_isLogSum_oscillatingKernel`: it gives no configuration
  sum.
-/

open MeasureTheory Module Set Function Filter Asymptotics
open FieldTheoryResults.BVBFV BVBFV
open scoped Manifold ContDiff Topology Polynomial

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

/-- The plane has dimension two. -/
local instance : Fact (finrank ℝ ℂ = 1 + 1) :=
  ⟨Complex.finrank_real_complex⟩

/-! ### Two points -/

section Pair

variable {D m : ℕ}

/-- Two renumbered points have the powers of one logarithm as monomials. -/
theorem logarithmicMonomial_comp_two {π : Fin m → Fin 2} (hπ : Injective π)
    (x : Fin 2 → EuclideanSpace ℝ (Fin D))
    (p : Finset (Fin m) → ℕ) :
    logarithmicMonomial (x ∘ π) p = Real.log (clusterScale x Finset.univ) ^
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => 2 ≤ S.card), p S := by
  rw [logarithmicMonomial, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun S hS => ?_
  rw [clusterScale_comp hπ, show S.map ⟨π, hπ⟩ = Finset.univ from Finset.eq_univ_of_card _
    (le_antisymm (S.map ⟨π, hπ⟩).card_le_univ (by simpa using (Finset.mem_filter.1 hS).2))]

/-- The scale of two points is their distance over `√2`. -/
theorem clusterScale_two (x : Fin 2 → EuclideanSpace ℝ (Fin D)) :
    clusterScale x Finset.univ = ‖x 0 - x 1‖ / Real.sqrt 2 := by
  have hsq : clusterScale x Finset.univ ^ 2 = (‖x 0 - x 1‖ / Real.sqrt 2) ^ 2 := by
    rw [← sum_inner_centredPositions, Fin.sum_univ_two, div_pow, Real.sq_sqrt zero_le_two,
      ← real_inner_self_eq_norm_sq]
    simp only [centredPositions, Finset.mem_univ, if_true, Finset.card_univ, Fintype.card_fin,
      Fin.sum_univ_two, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    push_cast
    ring
  exact (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).1 hsq

end Pair

/-! ### Two points meeting on the circle -/

/-- The logarithm of the scale of the points at the angles `0` and `h`. -/
def pathLog (h : ℝ) : ℝ :=
  Real.log (Real.sqrt 2 * Real.sin (h / 2))

/-- Small positive angles. -/
theorem eventually_small_angle : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h ∧ h < 1 := by
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with h hh
  exact ⟨hh.1, hh.2⟩

/-- The scale tends to zero from above. -/
theorem tendsto_pathScale :
    Tendsto (fun h : ℝ => Real.sqrt 2 * Real.sin (h / 2)) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_small_angle.mono fun h hh => ?_⟩
  · have : Continuous fun h : ℝ => Real.sqrt 2 * Real.sin (h / 2) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  · exact mul_pos (Real.sqrt_pos.2 two_pos)
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [hh.1]) (by linarith [Real.pi_gt_three, hh.2]))

/-- The logarithm tends to minus infinity. -/
theorem tendsto_pathLog : Tendsto pathLog (𝓝[>] 0) atBot :=
  Real.tendsto_log_nhdsGT_zero.comp tendsto_pathScale

/-- A power of the logarithm times the angle tends to zero. -/
theorem tendsto_pathLog_pow_mul (p : ℕ) :
    Tendsto (fun h : ℝ => pathLog h ^ p * h) (𝓝[>] 0) (𝓝 0) := by
  have hlim : Tendsto (fun h : ℝ => Real.pi * ((-pathLog h) ^ p * Real.exp (- -pathLog h)))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero p).comp
      (tendsto_neg_atBot_atTop.comp tendsto_pathLog)).const_mul Real.pi
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_small_angle, tendsto_pathScale self_mem_nhdsWithin,
    tendsto_pathLog.eventually_le_atBot 0] with h hh hs hL
  rw [pathLog] at hL ⊢
  rw [neg_neg, Real.exp_log (mem_Ioi.1 hs), norm_mul, norm_pow, Real.norm_of_nonpos hL,
    Real.norm_of_nonneg hh.1.le]
  have hle : h ≤ Real.pi * (Real.sqrt 2 * Real.sin (h / 2)) := by
    have h1 := Real.mul_le_sin (show 0 ≤ h / 2 by linarith [hh.1])
      (by linarith [Real.pi_gt_three, hh.2])
    have h2 : h ≤ Real.pi * Real.sin (h / 2) := by
      calc h = Real.pi * (2 / Real.pi * (h / 2)) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 Real.pi_pos.le
    refine h2.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left ?_ ?_) Real.pi_pos.le)
    · exact le_trans (mul_nonneg (div_nonneg zero_le_two Real.pi_pos.le) (by linarith [hh.1])) h1
    · exact Real.one_le_sqrt.2 one_le_two
  calc (-Real.log (Real.sqrt 2 * Real.sin (h / 2))) ^ p * h
      ≤ (-Real.log (Real.sqrt 2 * Real.sin (h / 2))) ^ p *
          (Real.pi * (Real.sqrt 2 * Real.sin (h / 2))) :=
        mul_le_mul_of_nonneg_left hle (pow_nonneg (neg_nonneg.2 hL) _)
    _ = _ := by ring

/-- The pair of points of the circle at the angles `0` and `h`. -/
def circlePair (h : ℝ) : Fin 2 → Circle :=
  ![1, Circle.exp h]

/-- The circle in the plane. -/
def circleInPlane (y : Circle) : EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr (y : ℂ)

/-- The pair in the plane. -/
theorem circleInPlane_comp_circlePair (h : ℝ) :
    circleInPlane ∘ circlePair h = ![circlePoint 0, circlePoint h] := by
  funext i
  fin_cases i <;> ext j <;> fin_cases j <;>
    simp [circleInPlane, circlePair, circlePoint, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]

/-- The chord of the pair. -/
theorem norm_circlePoint_sub {h : ℝ} (hh : 0 < h) (h1 : h < 1) :
    ‖circlePoint 0 - circlePoint h‖ = 2 * Real.sin (h / 2) := by
  have hs : 0 ≤ Real.sin (h / 2) :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_gt_three])).le
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [norm_circlePoint_sub_sq, zero_sub, neg_div, Real.sin_neg]
  ring

/-- The scale of the pair. -/
theorem log_clusterScale_circlePair {h : ℝ} (hh : 0 < h) (h1 : h < 1) :
    Real.log (clusterScale (circleInPlane ∘ circlePair h) Finset.univ) = pathLog h := by
  rw [circleInPlane_comp_circlePair, clusterScale_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_circlePoint_sub hh h1]
  refine congrArg Real.log ?_
  rw [div_eq_iff (by positivity)]
  have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  linear_combination (-Real.sin (h / 2)) * this

/-- The points of the pair are distinct. -/
theorem injective_circlePair {h : ℝ} (hh : 0 < h) (h1 : h < 1) : Injective (circlePair h) := by
  have hne : circlePair h 0 ≠ circlePair h 1 := fun he => by
    have hc := congrFun (circleInPlane_comp_circlePair h) 0
    rw [comp_apply, he, ← comp_apply (f := circleInPlane), circleInPlane_comp_circlePair] at hc
    have := norm_circlePoint_sub hh h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
    rw [hc, sub_self, norm_zero] at this
    linarith [Real.sin_pos_of_pos_of_lt_pi (show 0 < h / 2 by linarith)
      (by linarith [Real.pi_gt_three])]
  intro a b hab
  fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab hne | exact absurd hab.symm hne

/-- The circle in the plane is smoothly embedded. -/
theorem contMDiff_circleInPlane :
    ContMDiff (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ circleInPlane :=
  Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.contDiff.contMDiff.comp
    contMDiff_coe_sphere

/-- The differential of the circle in the plane is injective. -/
theorem injective_mfderiv_circleInPlane (y : Circle) :
    Injective (mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) circleInPlane y) := by
  let e := Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
  have hs : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) y :=
    ((contMDiff_coe_sphere (E := ℂ) (n := 1) (m := ∞)).mdifferentiable (by simp)) y
  show Injective (mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (e.toContinuousLinearMap ∘ _) y)
  rw [(e.toContinuousLinearMap.hasFDerivAt.hasMFDerivAt.comp y hs.hasMFDerivAt).mfderiv]
  exact e.injective.comp (injective_mvfderiv_subtypeVal_sphere (E := ℂ) (n := 1) y)

/-- **Along two points that meet, a form with logarithmic corners is a polynomial in the
logarithm of the scale** up to an error tending to zero. -/
theorem exists_polynomial_kernel {t : CornerTerm 1 Circle 2}
    (ht : t.HasLogarithmicCorners) {π : Fin t.points → Fin 2} (hπ : Injective π) :
    ∃ P : ℝ[X], Tendsto (fun h => (t.kernel (circlePair h ∘ π) fun _ => 0) - P.eval (pathLog h))
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨J, p, Θ, hΘ, hval⟩ := ht 2 circleInPlane contMDiff_circleInPlane
    (Complex.orthonormalBasisOneI.repr.toHomeomorph.isEmbedding.comp
      Topology.IsEmbedding.subtypeVal) injective_mfderiv_circleInPlane
  let G : Fin J → ℝ → ℝ := fun j h => Θ j (forgetPoints π (pairPath h)) fun _ => 0
  let P : Fin J → ℕ := fun j =>
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin t.points) => 2 ≤ S.card), p j S
  have hG : ∀ j, ContDiff ℝ ∞ (G j) := fun j =>
    ((ContinuousAlternatingMap.apply ℝ (BlowupSpace 2 t.points) ℝ
      (fun _ : Fin t.degree => 0)).contDiff).comp
        ((hΘ j).comp ((forgetPoints π).contDiff.comp contDiff_pairPath))
  refine ⟨∑ j, Polynomial.C (G j 0) * Polynomial.X ^ P j, ?_⟩
  have hlim : Tendsto (fun h => ∑ j, pathLog h ^ P j * (G j h - G j 0)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑ _j : Fin J, 0 := by simp
    rw [h0]
    refine tendsto_finsetSum _ fun j _ => ?_
    rw [← h0]
    have hO := ((((hG j).differentiable (by simp)) 0).hasFDerivAt.isBigO_sub).mono
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    refine ((isBigO_refl (fun h => pathLog h ^ P j) _).mul hO).trans_tendsto ?_
    simpa using tendsto_pathLog_pow_mul (P j)
  refine hlim.congr' (eventually_small_angle.mono fun h ⟨hh, h1⟩ => ?_)
  show _ = (t.kernel (circlePair h ∘ π) fun _ => 0) - _
  rw [hval _ ((injective_circlePair hh h1).comp hπ)]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hmon : logarithmicMonomial (circleInPlane ∘ (circlePair h ∘ π)) (p j) = pathLog h ^ P j := by
    rw [← comp_assoc, logarithmicMonomial_comp_two hπ, log_clusterScale_circlePair hh h1]
  have hpull : blowupPullback (n := 1) circleInPlane (Θ j) (circlePair h ∘ π) (fun _ => 0) =
      G j h := by
    rw [blowupPullback, ← comp_assoc, ← forgetPoints_blowupMap hπ, circleInPlane_comp_circlePair,
      blowupMap_pair hh (by linarith [Real.pi_gt_three])]
    refine congrArg (Θ j _) (funext fun a => ?_)
    refine Eq.trans (congrArg _ (funext fun i => ?_)) (map_zero _)
    exact map_zero _
  rw [hmon, hpull]
  ring

/-- A sum of functions that are polynomials in the logarithm up to a vanishing error is one. -/
theorem exists_polynomial_listSum {A : Type*} (l : List A) (f : A → ℝ → ℝ)
    (hf : ∀ a ∈ l, ∃ P : ℝ[X], Tendsto (fun h => f a h - P.eval (pathLog h)) (𝓝[>] 0) (𝓝 0)) :
    ∃ P : ℝ[X], Tendsto (fun h => (l.map fun a => f a h).sum - P.eval (pathLog h))
      (𝓝[>] 0) (𝓝 0) := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    obtain ⟨P, hP⟩ := hf a (List.mem_cons_self ..)
    obtain ⟨Q, hQ⟩ := ih fun b hb => hf b (List.mem_cons_of_mem a hb)
    refine ⟨P + Q, ?_⟩
    have h := hP.add hQ
    rw [add_zero] at h
    refine h.congr fun h => ?_
    simp only [List.map_cons, List.sum_cons, Polynomial.eval_add]
    ring

/-- The kernel along the pair has no limit. -/
theorem not_tendsto_oscillatingKernel (c : ℝ) :
    ¬ Tendsto (fun h => oscillatingKernel (circlePair h)) (𝓝[>] 0) (𝓝 c) := by
  intro hc
  have key : ∀ h, 0 < h → h < 1 →
      oscillatingKernel (circlePair h) = Real.cos (2 * Real.sin (h / 2))⁻¹ := fun h hh h1 => by
    rw [oscillatingKernel, ← norm_circlePoint_sub hh h1,
      ← (Complex.orthonormalBasisOneI.repr).norm_map, map_sub]
    have := circleInPlane_comp_circlePair h
    rw [← show circleInPlane (circlePair h 0) = circlePoint 0 from congrFun this 0,
      ← show circleInPlane (circlePair h 1) = circlePoint h from congrFun this 1]
    rfl
  -- angles at which the reciprocal chord is a given multiple of `π`
  let a : ℕ → ℝ := fun j => 2 * Real.arcsin (1 / (2 * ((j : ℝ) + 1) * Real.pi))
  have hx : ∀ j : ℕ, 0 < 1 / (2 * ((j : ℝ) + 1) * Real.pi) ∧
      1 / (2 * ((j : ℝ) + 1) * Real.pi) ≤ 1 := fun j => by
    have h0 : (0 : ℝ) ≤ j := j.cast_nonneg
    refine ⟨by positivity, (div_le_one (by positivity)).2 ?_⟩
    nlinarith [Real.pi_gt_three]
  have ha : Tendsto a atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun j =>
      mul_pos two_pos (Real.arcsin_pos.2 (hx j).1)⟩
    have h1 : Tendsto (fun j : ℕ => 1 / (2 * ((j : ℝ) + 1) * Real.pi)) atTop (𝓝 0) := by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / (2 * Real.pi))
      rw [mul_zero] at h
      exact h.congr fun j => by field_simp
    simpa [a] using ((Real.continuous_arcsin.tendsto 0).comp h1).const_mul (2 : ℝ)
  have hev : ∀ᶠ j in atTop, oscillatingKernel (circlePair (a j)) = (-1) ^ (j + 1) := by
    filter_upwards [ha.eventually eventually_small_angle] with j hj
    rw [key _ hj.1 hj.2]
    have hsin : Real.sin (a j / 2) = 1 / (2 * ((j : ℝ) + 1) * Real.pi) := by
      rw [show a j / 2 = Real.arcsin (1 / (2 * ((j : ℝ) + 1) * Real.pi)) by simp [a],
        Real.sin_arcsin (by linarith [(hx j).1]) (hx j).2]
    rw [hsin, ← Real.cos_nat_mul_pi]
    refine congrArg Real.cos ?_
    push_cast
    field_simp
  have hlim : Tendsto (fun j : ℕ => ((-1) ^ (j + 1) : ℝ)) atTop (𝓝 c) :=
    (hc.comp ha).congr' hev
  have h2 := hlim.comp (tendsto_add_atTop_nat 1)
  have h3 : Tendsto (fun j : ℕ => ((-1) ^ (j + 1) : ℝ) + (-1) ^ (j + 1 + 1)) atTop (𝓝 (c + c)) :=
    hlim.add h2
  have h4 : c + c = 0 := tendsto_nhds_unique h3 (tendsto_const_nhds.congr fun j => by
    rw [pow_succ _ (j + 1)]
    ring)
  have h5 : Tendsto (fun j : ℕ => |((-1) ^ (j + 1) : ℝ)|) atTop (𝓝 |c|) := hlim.abs
  have h6 : |c| = 1 := tendsto_nhds_unique h5 (tendsto_const_nhds.congr fun j => by simp)
  rw [show c = 0 by linarith, abs_zero] at h6
  exact zero_ne_one h6

/-! ### The non-example -/

variable (oN : Manifold.Orientation (𝓡 1) Circle)

/-- The form of the oscillating kernel is smooth at distinct points. -/
theorem isSmooth_oscillatingTerm (z : ℂ) :
    (⟨z, 2, id, surjective_id, 0, fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0)
      (oscillatingKernel y)⟩ : CornerTerm 1 Circle 2).IsSmooth := fun e =>
  contDiffOn_constOfIsEmpty_comp (contDiffOn_oscillatingKernel e) _

/-- Its integrals against two fields converge. -/
theorem isConfigurationIntegrable_oscillatingTerm {ι : Type} {aPart : Set Circle} (z : ℂ)
    (c : Fin 2 → FieldKind ι) (β : ∀ a, KindForms 1 Circle aPart (c a)) :
    IsConfigurationIntegrable (emptyOrientation 1) oN
      ((⟨z, 2, id, surjective_id, 0, fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0)
        (oscillatingKernel y)⟩ : CornerTerm 1 Circle 2).integrand c β) :=
  isConfigurationIntegrable_boundedKernel (emptyOrientation 1) oN abs_oscillatingKernel_le
    (fun e => (contDiffOn_oscillatingKernel e).continuousOn) id fun a => (β a).2.1

/-- **An absolutely convergent integral of a form smooth off the diagonal need not be a
configuration sum**: two fields on the circle against the oscillating kernel. -/
theorem not_isLogSum_oscillatingKernel {ι : Type} (I : Fin 2 → {I : List ι // I ≠ []}) :
    ¬ IsLogSum (aPart := (∅ : Set Circle)) oN (fun a => (false, I a)) fun q β =>
      (⟨1, 2, id, surjective_id, 0, fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0)
        (oscillatingKernel y)⟩ : CornerTerm 1 Circle 2).value oN
          (fun a => (false, I a)) q β := by
  intro H
  obtain ⟨ts, hts, a, hsum⟩ := exists_eq_sum_kernel_of_isLogSum I
    (fun e => (contDiffOn_oscillatingKernel e).continuousOn)
    (fun q β => isConfigurationIntegrable_oscillatingTerm oN 1 _ β) H
  obtain ⟨P, hP⟩ := exists_polynomial_listSum ts
    (fun t h => a t * t.kernel (circlePair h ∘ surjInv t.surjective_place) fun _ => 0)
    fun t ht => by
      obtain ⟨Q, hQ⟩ := exists_polynomial_kernel (hts t ht)
        (injective_surjInv t.surjective_place)
      refine ⟨Polynomial.C (a t) * Q, ?_⟩
      have h := hQ.const_mul (a t)
      rw [mul_zero] at h
      refine h.congr fun h => ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_C, mul_sub]
  replace hP : Tendsto (fun h => oscillatingKernel (circlePair h) - P.eval (pathLog h))
      (𝓝[>] 0) (𝓝 0) := hP.congr' (eventually_small_angle.mono fun h hh => by
    simp only [← hsum _ (injective_circlePair hh.1 hh.2)])
  have hdeg : P.degree ≤ 0 := by
    by_contra hlt
    have htop := Polynomial.tendsto_abv_atTop abs P (not_le.1 hlt)
      (z := pathLog) (l := 𝓝[>] 0) (tendsto_abs_atBot_atTop.comp tendsto_pathLog)
    have hsmall : ∀ᶠ h in 𝓝[>] (0 : ℝ), |oscillatingKernel (circlePair h) -
        P.eval (pathLog h)| < 1 := by
      simpa using hP.abs.eventually (eventually_lt_nhds (show |(0 : ℝ)| < 1 by simp))
    obtain ⟨h, hb, hl⟩ := ((htop.eventually_ge_atTop 3).and hsmall).exists
    have h1 := abs_oscillatingKernel_le (circlePair h)
    rw [abs_le] at h1
    rw [abs_lt] at hl
    have h3 : |P.eval (pathLog h)| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  rw [Polynomial.eq_C_of_degree_le_zero hdeg] at hP
  refine not_tendsto_oscillatingKernel (P.coeff 0) ?_
  simpa using hP.add_const (P.coeff 0)

end QuantisationTheory.BVBFV

end
