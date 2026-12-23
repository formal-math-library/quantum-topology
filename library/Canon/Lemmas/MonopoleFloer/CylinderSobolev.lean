/-
The Sobolev inequality in dimension four on the cylinder over the flat torus.
-/
import Canon.Lemmas.Manifold.TorusFrame
import Canon.Lemmas.MonopoleFloer.PathNorm
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fourth powers on the cylinder over the torus

The integral of the fourth power of a function on `[0, 1] × T³` is at most a multiple of the
square of the sum of the integrals of the squares of the function and of its first derivatives.
The value of the cube of the norm at a point is at most its mean along each coordinate segment of
the cube plus the mean of its derivative there, and the inequality of grid lines multiplies the
four estimates.  No support condition and no periodicity in the time is needed.

## Main results

* `MonopoleFloer.integral_pow_four_cube_le`: the inequality on the unit cube of four-space.
* `MonopoleFloer.integral_pow_four_cylinder_le`: the inequality on `[0, 1] × T³`.
-/

open scoped Manifold ContDiff ENNReal RealInnerProductSpace
open Set MeasureTheory Function Manifold Manifold.FlatTorus

noncomputable section

namespace MonopoleFloer

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The cube of the norm at a point of a segment is bounded by integrals over the segment. -/
theorem norm_pow_three_le_integral {γ γ' : ℝ → V} (hγ : ∀ t, HasDerivAt γ (γ' t) t)
    (hc : Continuous γ') {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖γ s‖ ^ 3 ≤ ∫ t in Icc (0 : ℝ) 1, ‖γ t‖ ^ 2 * (‖γ t‖ + 3 * ‖γ' t‖) := by
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγ t).continuousAt
  set h' : ℝ → ℝ := fun t => 3 * ‖γ t‖ * ⟪γ t, γ' t⟫
  have hd : ∀ t, HasDerivAt (fun t => ‖γ t‖ ^ 3) (h' t) t := fun t => by
    have h := (hasFDerivAt_norm_rpow (γ t) (p := (3 : ℕ)) (by norm_num)).comp_hasDerivAt t (hγ t)
    simp only [comp_def, Real.rpow_natCast] at h
    norm_num at h
    exact h
  set m : ℝ → ℝ := fun t => 3 * ‖γ t‖ ^ 2 * ‖γ' t‖
  have hm : ∀ t, |h' t| ≤ m t := fun t => by
    simp only [h', m, abs_mul, abs_of_nonneg (norm_nonneg (γ t)),
      abs_of_nonneg (show (0 : ℝ) ≤ 3 by norm_num), sq]
    refine (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)).trans
      (le_of_eq ?_)
    ring
  have hmc : Continuous m := (continuous_const.mul (hγc.norm.pow 2)).mul hc.norm
  have hcc : Continuous h' := (continuous_const.mul hγc.norm).mul (hγc.inner hc)
  have key : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ s‖ ^ 3 ≤ ‖γ t‖ ^ 3 + ∫ r in Icc (0 : ℝ) 1, m r := by
    intro t ht
    have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
      (hcc.intervalIntegrable t s)
    have hsub : uIoc t s ⊆ Icc (0 : ℝ) 1 := uIoc_subset_uIcc.trans (uIcc_subset_Icc ht hs)
    have h1 := intervalIntegral.norm_integral_le_integral_norm_uIoc
      (f := h') (μ := volume) (a := t) (b := s)
    have h2 : ∫ r in uIoc t s, ‖h' r‖ ≤ ∫ r in Icc (0 : ℝ) 1, m r :=
      (setIntegral_mono_on (hcc.norm.integrableOn_uIoc) hmc.integrableOn_uIoc measurableSet_uIoc
        fun r _ => hm r).trans (setIntegral_mono_set hmc.integrableOn_Icc
          (ae_of_all _ fun r => by positivity) hsub.eventuallyLE)
    rw [hF, Real.norm_eq_abs] at h1
    linarith [le_abs_self (‖γ s‖ ^ 3 - ‖γ t‖ ^ 3)]
  calc ‖γ s‖ ^ 3 = ∫ _ in Icc (0 : ℝ) 1, ‖γ s‖ ^ 3 := by simp
    _ ≤ ∫ t in Icc (0 : ℝ) 1, (‖γ t‖ ^ 3 + ∫ r in Icc (0 : ℝ) 1, m r) :=
        setIntegral_mono_on continuous_const.integrableOn_Icc
          ((hγc.norm.pow 3).add continuous_const).integrableOn_Icc measurableSet_Icc key
    _ = (∫ t in Icc (0 : ℝ) 1, ‖γ t‖ ^ 3) + ∫ r in Icc (0 : ℝ) 1, m r := by
        rw [integral_add (hγc.norm.fun_pow 3).integrableOn_Icc continuous_const.integrableOn_Icc]
        simp
    _ = _ := by
        rw [← integral_add (hγc.norm.fun_pow 3).integrableOn_Icc hmc.integrableOn_Icc]
        refine integral_congr_ae (ae_of_all _ fun t => ?_)
        simp only [m]
        ring

/-- **The inequality on the cube.** -/
theorem integral_pow_four_cube_le {g : (Fin 4 → ℝ) → V} (hg : ContDiff ℝ 1 g) :
    ∫ x in Icc (0 : Fin 4 → ℝ) 1, ‖g x‖ ^ 4 ≤
      (∫ x in Icc (0 : Fin 4 → ℝ) 1,
        (‖g x‖ + 3 * ∑ i, ‖fderiv ℝ g x (Pi.single i 1)‖) ^ 2) ^ 2 := by
  set K : (Fin 4 → ℝ) → ℝ := fun x => ‖g x‖ + 3 * ∑ i, ‖fderiv ℝ g x (Pi.single i 1)‖
  set f : (Fin 4 → ℝ) → ℝ := fun x => ‖g x‖ ^ 2 * K x
  have hd : ∀ i : Fin 4, Continuous fun x => fderiv ℝ g x (Pi.single i 1) := fun i =>
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hK : Continuous K :=
    hg.continuous.norm.add (continuous_const.mul (continuous_finsetSum _ fun i _ => (hd i).norm))
  have hf : Continuous f := (hg.continuous.norm.pow 2).mul hK
  have hf0 : ∀ x, 0 ≤ f x := fun x => by positivity
  set μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have hμ : (volume : Measure (Fin 4 → ℝ)).restrict (Icc 0 1) = Measure.pi fun _ => μ := by
    rw [← pi_univ_Icc, volume_pi, Measure.restrict_pi_pi]
    rfl
  have hint : ∀ {F : (Fin 4 → ℝ) → ℝ}, Continuous F →
      IntegrableOn F (Icc (0 : Fin 4 → ℝ) 1) := fun hF =>
    hF.continuousOn.integrableOn_compact isCompact_Icc
  have hline : ∀ x ∈ Icc (0 : Fin 4 → ℝ) 1, ∀ i, ENNReal.ofReal (‖g x‖ ^ 3) ≤
      ∫⁻ t, ENNReal.ofReal (f (update x i t)) ∂μ := by
    intro x hx i
    have hu : Continuous fun t => update x i t := continuous_const.update i continuous_id
    have hγ : ∀ t, HasDerivAt (fun t => g (update x i t))
        (fderiv ℝ g (update x i t) (Pi.single i 1)) t := fun t =>
      (hg.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_update x i t)
    have h := norm_pow_three_le_integral hγ ((hd i).comp hu) (s := x i) ⟨hx.1 i, hx.2 i⟩
    rw [update_eq_self] at h
    rw [← ofReal_integral_eq_lintegral_ofReal (f := fun t => f (update x i t))
      (hf.comp hu).integrableOn_Icc (ae_of_all _ fun t => hf0 _)]
    refine ENNReal.ofReal_le_ofReal (h.trans (setIntegral_mono_on
      (by fun_prop : Continuous _).integrableOn_Icc (hf.comp hu).integrableOn_Icc measurableSet_Icc
      fun t _ => ?_))
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_
      (by norm_num))) (sq_nonneg _)
    exact Finset.single_le_sum (f := fun j => ‖fderiv ℝ g (update x i t) (Pi.single j 1)‖)
      (fun j _ => norm_nonneg _) (Finset.mem_univ i)
  set Q := ∫ x in Icc (0 : Fin 4 → ℝ) 1, ‖g x‖ ^ 4
  set I := ∫ x in Icc (0 : Fin 4 → ℝ) 1, f x
  set N := ∫ x in Icc (0 : Fin 4 → ℝ) 1, K x ^ 2
  have hI : 0 ≤ I := integral_nonneg hf0
  have hQ : 0 ≤ Q := integral_nonneg fun x => by positivity
  have hN : 0 ≤ N := integral_nonneg fun x => sq_nonneg _
  have hgrid : Q ≤ I ^ (4 / 3 : ℝ) := by
    refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_
    rw [ofReal_integral_eq_lintegral_ofReal (hint (hg.continuous.norm.fun_pow 4))
        (ae_of_all _ fun x => by positivity),
      ← ENNReal.ofReal_rpow_of_nonneg hI (by norm_num),
      ofReal_integral_eq_lintegral_ofReal (hint hf) (ae_of_all _ hf0), hμ]
    have hp : Real.HolderConjugate (Fintype.card (Fin 4)) (4 / 3 : ℝ) := by
      rw [Real.holderConjugate_iff]; norm_num
    refine le_trans ?_ (lintegral_prod_lintegral_pow_le (fun _ : Fin 4 => μ) hp
      (ENNReal.continuous_ofReal.comp hf).measurable)
    rw [← hμ]
    refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Icc).mono fun x hx => ?_)
    calc ENNReal.ofReal (‖g x‖ ^ 4)
        = ∏ _i : Fin 4, ENNReal.ofReal (‖g x‖ ^ 3) ^ ((1 : ℝ) / ((4 : ℕ) - 1)) := by
          rw [Finset.prod_const, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
            Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (by positivity),
            show ((1 : ℝ) / ((4 : ℕ) - 1)) = ((3 : ℕ) : ℝ)⁻¹ by norm_num,
            Real.pow_rpow_inv_natCast (norm_nonneg _) (by norm_num)]
      _ ≤ _ := by
          rw [Fintype.card_fin]
          gcongr with i
          exact hline x hx i
  have hCS : I ^ 2 ≤ Q * N := by
    have hq : ∀ t : ℝ, 0 ≤ Q * (t * t) + -(2 * I) * t + N := by
      intro t
      have h0 : 0 ≤ ∫ x in Icc (0 : Fin 4 → ℝ) 1, (t * ‖g x‖ ^ 2 - K x) ^ 2 :=
        integral_nonneg fun x => sq_nonneg _
      have heq : (fun x => (t * ‖g x‖ ^ 2 - K x) ^ 2) =
          fun x => t * t * ‖g x‖ ^ 4 + (-(2 * t) * f x + K x ^ 2) := funext fun x => by
        simp only [f]; ring
      rw [heq, integral_add ((hint (hg.continuous.norm.fun_pow 4)).const_mul _)
          (((hint hf).const_mul _).fun_add (hint (hK.fun_pow 2))),
        integral_add ((hint hf).const_mul _) (hint (hK.fun_pow 2)), integral_const_mul,
        integral_const_mul] at h0
      linarith
    have := discrim_le_zero hq
    rw [discrim] at this
    linarith
  rcases hQ.eq_or_lt with h | h
  · exact h ▸ sq_nonneg N
  · have h3 : Q ^ 3 ≤ I ^ 4 := by
      refine (pow_le_pow_left₀ hQ hgrid 3).trans (le_of_eq ?_)
      rw [← Real.rpow_natCast, ← Real.rpow_mul hI]
      norm_num
    refine le_of_mul_le_mul_left (h3.trans' (le_of_eq (by ring)) |>.trans ?_) (pow_pos h 2)
    nlinarith [sq_nonneg I]

/-- The projection of four-space to the cylinder over the torus. -/
def cylinderProj (x : Fin 4 → ℝ) : ℝ × FlatTorus 3 :=
  (x 0, proj (WithLp.toLp 2 fun i => x i.succ))

/-- The projection is continuous. -/
theorem continuous_cylinderProj : Continuous cylinderProj :=
  (continuous_apply 0).prodMk (continuous_proj.comp
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_apply _)))

/-- The projection carries the cube to the cylinder. -/
theorem measurePreserving_cylinderProj :
    MeasurePreserving cylinderProj (volume.restrict (Icc (0 : Fin 4 → ℝ) 1))
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (haar 3)) := by
  rw [← pi_univ_Icc, volume_pi, Measure.restrict_pi_pi]
  refine MeasurePreserving.comp (g := Prod.map id fun z : Fin 3 → ℝ => proj (WithLp.toLp 2 z))
    ((MeasurePreserving.id _).prod ?_)
    (measurePreserving_piFinSuccAbove (fun _ : Fin 4 => volume.restrict (Icc (0 : ℝ) 1)) 0)
  refine measurePreserving_pi (fun _ : Fin 3 => volume.restrict (Icc (0 : ℝ) 1))
    (fun _ => AddCircle.haarAddCircle) fun _ => ?_
  have h := UnitAddCircle.measurePreserving_mk 0
  rwa [zero_add, Measure.restrict_congr_set Ioc_ae_eq_Icc, AddCircle.volume_eq_smul_haarAddCircle,
    ENNReal.ofReal_one, one_smul] at h

/-- An integral over the cube of a function of the cylinder. -/
theorem integral_cube_comp_cylinderProj {F : ℝ × FlatTorus 3 → ℝ} (hF : Continuous F) :
    ∫ x in Icc (0 : Fin 4 → ℝ) 1, F (cylinderProj x) =
      ∫ t in Icc (0 : ℝ) 1, ∫ y, F (t, y) ∂haar 3 := by
  have h := measurePreserving_cylinderProj
  rw [← integral_map h.measurable.aemeasurable hF.aestronglyMeasurable, h.map_eq,
    integral_prod]
  rw [← Measure.restrict_univ (μ := haar 3), Measure.prod_restrict]
  exact hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ)

/-- **The inequality on the cylinder.** -/
theorem integral_pow_four_cylinder_le {G : ℝ → FlatTorus 3 → V}
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, V) ∞ fun p : ℝ × FlatTorus 3 => G p.1 p.2) :
    ∫ t in Icc (0 : ℝ) 1, ∫ y, ‖G t y‖ ^ 4 ∂haar 3 ≤
      5184 * (∫ t in Icc (0 : ℝ) 1, ∫ y, ‖G t y‖ ^ 2 + ‖deriv (fun s => G s y) t‖ ^ 2 +
        ∑ j, ‖frameDeriv torusFrame j (G t) y‖ ^ 2 ∂haar 3) ^ 2 := by
  set g : (Fin 4 → ℝ) → V := fun x => G (cylinderProj x).1 (cylinderProj x).2
  have hL : ContDiff ℝ ∞ fun x : Fin 4 → ℝ =>
      (WithLp.toLp 2 fun i => x i.succ : EuclideanSpace ℝ (Fin 3)) := by fun_prop
  have hg : ContDiff ℝ ∞ g := contMDiff_iff_contDiff.1 (hG.comp
    ((show ContDiff ℝ ∞ fun x : Fin 4 → ℝ => x 0 by fun_prop).contMDiff.prodMk
      ((contMDiff_proj _).comp hL.contMDiff)))
  have hdg : Differentiable ℝ g := hg.differentiable (by simp)
  set R : ℝ × FlatTorus 3 → ℝ := fun p => ‖G p.1 p.2‖ ^ 2 +
    ‖deriv (fun s => G s p.2) p.1‖ ^ 2 + ∑ j, ‖frameDeriv torusFrame j (G p.1) p.2‖ ^ 2
  have h0 : ∀ x, deriv (fun s => G s (cylinderProj x).2) (cylinderProj x).1 =
      fderiv ℝ g x (Pi.single 0 1) := fun x => by
    have h := ((hdg _).hasFDerivAt.comp_hasDerivAt (x 0) (hasDerivAt_update x 0 (x 0))).deriv
    rw [update_eq_self] at h
    rw [← h]
    congr 1
  have hj : ∀ x j, frameDeriv torusFrame j (G (cylinderProj x).1) (cylinderProj x).2 =
      fderiv ℝ g x (Pi.single j.succ 1) := fun x j => by
    have hc : DifferentiableAt ℝ (G (x 0) ∘ proj) (WithLp.toLp 2 fun i => x i.succ) :=
      ((contMDiff_iff_contDiff.1 (hG.comp ((contMDiff_const (c := x 0)).prodMk
        (contMDiff_proj _)))).differentiable (by simp)).differentiableAt
    rw [show (cylinderProj x).2 = proj (WithLp.toLp 2 fun i => x i.succ) from rfl,
      frameDeriv_torusFrame_proj, show (cylinderProj x).1 = x 0 from rfl,
      ← hc.lineDeriv_eq_fderiv, ← (hdg x).lineDeriv_eq_fderiv]
    simp only [lineDeriv]
    congr 1
    funext s
    simp only [g, cylinderProj, comp_apply]
    congr 2
    · simp [Fin.succ_ne_zero]
    · refine congrArg (WithLp.toLp 2) (funext fun i => ?_)
      by_cases h : i = j <;> simp [h]
  have hK : ∀ x, (‖g x‖ + 3 * ∑ i, ‖fderiv ℝ g x (Pi.single i 1)‖) ^ 2 ≤
      72 * R (cylinderProj x) := fun x => by
    simp only [R, h0, hj, Fin.sum_univ_four, Fin.sum_univ_three, g,
      show ((0 : Fin 3).succ : Fin 4) = 1 from rfl, show ((1 : Fin 3).succ : Fin 4) = 2 from rfl,
      show ((2 : Fin 3).succ : Fin 4) = 3 from rfl]
    nlinarith [sq_nonneg (‖g x‖ - 3 * (‖fderiv ℝ g x (Pi.single 0 1)‖ +
        ‖fderiv ℝ g x (Pi.single 1 1)‖ + ‖fderiv ℝ g x (Pi.single 2 1)‖ +
        ‖fderiv ℝ g x (Pi.single 3 1)‖)),
      sq_nonneg (‖fderiv ℝ g x (Pi.single 0 1)‖ - ‖fderiv ℝ g x (Pi.single 1 1)‖),
      sq_nonneg (‖fderiv ℝ g x (Pi.single 0 1)‖ - ‖fderiv ℝ g x (Pi.single 2 1)‖),
      sq_nonneg (‖fderiv ℝ g x (Pi.single 0 1)‖ - ‖fderiv ℝ g x (Pi.single 3 1)‖),
      sq_nonneg (‖fderiv ℝ g x (Pi.single 1 1)‖ - ‖fderiv ℝ g x (Pi.single 2 1)‖),
      sq_nonneg (‖fderiv ℝ g x (Pi.single 1 1)‖ - ‖fderiv ℝ g x (Pi.single 3 1)‖),
      sq_nonneg (‖fderiv ℝ g x (Pi.single 2 1)‖ - ‖fderiv ℝ g x (Pi.single 3 1)‖),
      sq_nonneg ‖g x‖]
  have hR : Continuous R := by
    have h1 : Continuous fun p : ℝ × FlatTorus 3 => deriv (fun s => G s p.2) p.1 :=
      (contMDiff_deriv_family hG).continuous
    exact ((hG.continuous.norm.pow 2).add (h1.norm.pow 2)).add
      (continuous_finsetSum _ fun j _ => (SeibergWitten.contMDiff_frameDeriv_family
        (isLocalFrameOn_torusFrame (d := 3)) j hG).continuous.norm.pow 2)
  rw [← integral_cube_comp_cylinderProj (F := fun p => ‖G p.1 p.2‖ ^ 4) (hG.continuous.norm.pow 4),
    ← integral_cube_comp_cylinderProj hR]
  refine (integral_pow_four_cube_le (hg.of_le (by simp))).trans ?_
  have hle : ∫ x in Icc (0 : Fin 4 → ℝ) 1, (‖g x‖ + 3 * ∑ i, ‖fderiv ℝ g x (Pi.single i 1)‖) ^ 2 ≤
      ∫ x in Icc (0 : Fin 4 → ℝ) 1, 72 * R (cylinderProj x) := setIntegral_mono_on (s := Icc (0 : Fin 4 → ℝ) 1)
    ((hg.continuous.norm.add (continuous_const.mul (continuous_finsetSum _ fun i _ =>
      ((hg.continuous_fderiv (by simp)).clm_apply continuous_const).norm))).pow 2
      |>.continuousOn.integrableOn_compact isCompact_Icc)
    ((continuous_const.mul (hR.comp continuous_cylinderProj)).continuousOn
      |>.integrableOn_compact isCompact_Icc) measurableSet_Icc fun x _ => hK x
  simp only [integral_const_mul] at hle
  refine (pow_le_pow_left₀ (integral_nonneg fun x => sq_nonneg _) hle 2).trans (le_of_eq ?_)
  ring

end MonopoleFloer
