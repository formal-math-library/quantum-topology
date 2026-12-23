/-
The map of a conjugation of monopoles far along the ends of a datum.
-/
import Canon.Lemmas.FloerAnalysis.LP.Morrey
import Canon.Lemmas.SeibergWitten.Cylinder.EndSolutions.Conjugate
import Canon.Lemmas.SeibergWitten.Cylinder.NeckBridge.ChangeField
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.EndCoordinates
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Finite.EndOperatorData
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Finite.EndSobolev

/-!
# Conjugations of monopoles tend to one along the ends

Where two fields have the direction of the field of the ends, a conjugation between monopoles of
them is a map to the circle.  Its distance to one is square integrable, since both spinors are
close to that of the reference in square mean, and its derivative is half the difference of the
one-forms, which is of class `L⁴`.  By Morrey's inequality on unit boxes of the coordinates of
the ends its supremum beyond a depth is bounded by integrals over a tail, so it tends to one.
No decay of the monopoles at points is assumed.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.PreData.tendsto_conjugation`: the limit.
-/

open scoped Manifold ContDiff Quaternion Topology ComplexConjugate ENNReal
open Set Filter Quaternion Manifold MeasureTheory Module

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold.PreData

open Cylinder

/-- A unit quaternion in the complex numbers of a unit vector is as far from one as its number. -/
private theorem norm_sub_one_eq {q : ℍ[ℝ]} {z : ℂ} (hq : ‖q‖ = 1) (hz : ‖z‖ = 1)
    (h : q.re = z.re) : ‖q - 1‖ = ‖z - 1‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, norm_sub_sq_real,
    Quaternion.inner_def, Complex.inner]
  simp [hq, hz, h]

/-- Morrey's inequality of exponent four on a unit box of the model space. -/
private theorem norm_le_of_box {u : (Fin 3 → ℝ) → ℂ} (hu : ContDiff ℝ 1 u) (y : Fin 3 → ℝ)
    {Q : ℝ} (hQ₁ : ∫ z in Icc ![y 0 - 1 / 2, y 1 - 1 / 2, y 2 - 1 / 2]
      ![y 0 - 1 / 2 + 1, y 1 - 1 / 2 + 1, y 2 + 1 / 2], ‖u z‖ ^ 4 ≤ Q)
    (hQ₂ : ∫ z in Icc ![y 0 - 1 / 2, y 1 - 1 / 2, y 2 - 1 / 2]
      ![y 0 - 1 / 2 + 1, y 1 - 1 / 2 + 1, y 2 + 1 / 2], ‖fderiv ℝ u z‖ ^ 4 ≤ Q) :
    ‖u y‖ ≤ 5 * Q ^ (1 / 4 : ℝ) := by
  set D := Icc (![y 0 - 1 / 2, y 1 - 1 / 2, y 2 - 1 / 2] : Fin 3 → ℝ)
    ![y 0 - 1 / 2 + 1, y 1 - 1 / 2 + 1, y 2 + 1 / 2]
  have hy : y ∈ D := by
    constructor <;> intro k <;> fin_cases k <;> simp <;> linarith
  have hR : ∀ a ∈ D, ∀ b ∈ D, ‖b - a‖ ≤ 1 := fun a ha b hb => by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => ?_
    rw [Real.norm_eq_abs, Pi.sub_apply, abs_le]
    have h1 := ha.1 k
    have h2 := ha.2 k
    have h3 := hb.1 k
    have h4 := hb.2 k
    fin_cases k <;> simp at h1 h2 h3 h4 ⊢ <;> constructor <;> linarith
  have hvol : (volume : Measure (Fin 3 → ℝ)) D = 1 := by
    rw [Real.volume_Icc_pi]
    refine Finset.prod_eq_one fun k _ => ENNReal.ofReal_eq_one.2 ?_
    fin_cases k <;> simp; ring
  have hint : ∀ F : (Fin 3 → ℝ) → ℝ, Continuous F → (∀ z, 0 ≤ F z) → ∫ z in D, F z ^ 4 ≤ Q →
      (∫⁻ z in D, ENNReal.ofReal (F z) ^ (4 : ℝ)) ≤ ENNReal.ofReal Q := fun F hF hF0 h => by
    refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal h)
    refine (lintegral_congr fun z => ?_).trans
      (ofReal_integral_eq_lintegral_ofReal (f := fun z => F z ^ 4)
        (show IntegrableOn (fun z => F z ^ 4) D from (hF.pow 4).integrableOn_Icc)
        (ae_of_all _ fun z => pow_nonneg (hF0 z) 4)).symm
    rw [ENNReal.ofReal_pow (hF0 z), ← ENNReal.rpow_natCast]
    norm_num
  have h := FloerAnalysis.enorm_le_morrey (μ := (volume : Measure (Fin 3 → ℝ))) (convex_Icc _ _)
    measurableSet_Icc hR (p := 4) (by norm_num) (by simp; norm_num)
    (by rw [hvol]; exact one_ne_zero)
    (fun z _ => ((hu.differentiable one_ne_zero) z).hasFDerivAt.hasFDerivWithinAt)
    (hu.continuous_fderiv one_ne_zero).continuousOn hy
  rw [hvol, ENNReal.one_rpow, one_mul] at h
  simp only [← ofReal_norm] at h
  have h1 := hint _ hu.continuous.norm (fun z => norm_nonneg _) hQ₁
  have h2 := hint _ (hu.continuous_fderiv one_ne_zero).norm (fun z => norm_nonneg _) hQ₂
  have hQ : 0 ≤ Q := (setIntegral_nonneg measurableSet_Icc fun z _ => by positivity).trans hQ₁
  replace h := h.trans (add_le_add (ENNReal.rpow_le_rpow h1 (by norm_num))
    (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow h2 (by norm_num))))
  rw [ENNReal.ofReal_rpow_of_nonneg hQ (by norm_num),
    ← ENNReal.ofReal_mul (by simp; norm_num),
    ← ENNReal.ofReal_add (by positivity) (by simp; positivity),
    ENNReal.ofReal_le_ofReal_iff (by simp; positivity)] at h
  refine h.trans (le_of_eq ?_)
  simp
  ring

variable {P : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ P.H} (d : P.PreData b)

/-- **A conjugation of monopoles tends to one along the ends**, where both fields have the
direction of the field of the ends. -/
theorem tendsto_conjugation {u v : P.Field} {T : ℝ}
    (hu : ∀ x, T < d.exhaustion x → direction d.isFrame u x = direction d.isFrame d.endField x)
    (hv : ∀ x, T < d.exhaustion x → direction d.isFrame v x = direction d.isFrame d.endField x)
    {η η' : (x : P.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ}
    {f h : P.carrier → ℍ[ℝ] × (Fin 3 → ℝ)}
    (hf : IsEndMonopole d.isFrame u η d.reference f)
    (hh : IsEndMonopole d.isFrame v η' d.reference h)
    {g : P.carrier → ℍ[ℝ]} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g) (hg1 : ∀ x, normSq (g x) = 1)
    (hgc : ∀ x, imQ (direction d.isFrame v x) = star (g x) * imQ (direction d.isFrame u x) * g x)
    (hgf : ∀ x, h x = ((f x).1 * g x, (f x).2 + conjugationForm d.isFrame u g x)) :
    Tendsto g (comap d.exhaustion atTop) (𝓝 1) := by
  set ν := frameVolume d.frame
  set m := direction d.isFrame d.endField with hm
  have hmd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m := d.contMDiff_direction_endField
  have hm1 : ∀ x, m x ⬝ᵥ m x = 1 := fun x => by
    simp only [dotProduct, ← pow_two]
    exact sum_sq_direction d.isFrame d.endField (d.isEndField.ne_zero x)
  set U : Set P.carrier := {x | max T 1 < d.exhaustion x}
  have hUo : IsOpen U := isOpen_lt continuous_const d.contMDiff_exhaustion.continuous
  have hgn : ∀ x, ‖g x‖ = 1 := fun x => by
    have h := hg1 x
    rw [normSq_eq_norm_mul_self] at h
    exact (mul_self_eq_one_iff.1 h).resolve_right (by linarith [norm_nonneg (g x)])
  -- the map to the circle
  set γ : P.carrier → ℂ := fun x => ⟨(g x).re, imVec (g x) ⬝ᵥ m x⟩ with hγdef
  have hγ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ γ := by
    have h : γ = fun x => (g x).re • (1 : ℂ) + (imVec (g x) ⬝ᵥ m x) • Complex.I :=
      funext fun x => by apply Complex.ext <;> simp [hγdef]
    have hre : ContDiff ℝ ∞ fun p : ℍ[ℝ] × (Fin 3 → ℝ) =>
        p.1.re • (1 : ℂ) + (imVecCLM p.1 ⬝ᵥ p.2) • Complex.I := by
      have h1 : ContDiff ℝ ∞ fun w : ℍ[ℝ] => w.re := by
        simpa [Quaternion.inner_def] using (innerSL ℝ (1 : ℍ[ℝ])).contDiff (n := ∞)
      simp only [dotProduct, Fin.sum_univ_three]
      fun_prop
    rw [h]
    exact hre.comp_contMDiff (hg.prodMk_space hmd)
  have hphase : ∀ x ∈ U, g x = phaseQ (m x) (γ x) ∧ ‖γ x‖ = 1 := fun x hx => by
    have hT := (le_max_left T 1).trans_lt (show max T 1 < d.exhaustion x from hx)
    have hc := hgc x
    rw [hv x hT, hu x hT] at hc
    have hcomm : g x * imQ (m x) = imQ (m x) * g x := by
      conv_lhs => rw [hc, ← mul_assoc, ← mul_assoc, Quaternion.self_mul_star, hg1,
        Quaternion.coe_one, one_mul]
    obtain ⟨h1, h2⟩ := eq_re_add_smul_imQ_of_commute (hm1 x) hcomm.symm
    exact ⟨h1, by rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_eq_one, ← hg1 x, h2]⟩
  -- its derivative
  have hθ : ∀ x ∈ U, ∀ i, 2 * ‖frameDeriv d.frame i γ x‖ ≤ ‖(h x - f x).2‖ := fun x hx i => by
    have hT := (le_max_left T 1).trans_lt (show max T 1 < d.exhaustion x from hx)
    have hev : g =ᶠ[𝓝 x] fun y => phaseQ (m y) (γ y) := by
      filter_upwards [hUo.mem_nhds hx] with y hy
      exact (hphase y hy).1
    have h1 : (h x - f x).2 i = 2 * (conj (γ x) * frameDeriv d.frame i γ x).im := by
      rw [← conjugationForm_phaseQ hmd hm1 hγ x i, ← conjugationForm_congr hev, hgf x]
      simp [conjugationForm, hu x hT, hm]
    have h2 : (conj (γ x) * frameDeriv d.frame i γ x).re = 0 := by
      have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) γ x := hγ.mdifferentiableAt (by simp)
      have h0 : frameDeriv d.frame i (fun y => innerSL ℝ (γ y) (γ y)) x = 0 := by
        have hev1 : (fun y => innerSL ℝ (γ y) (γ y)) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
          filter_upwards [hUo.mem_nhds hx] with y hy
          simp [(hphase y hy).2]
        rw [frameDeriv, hev1.mfderiv_eq, mfderiv_const]
        rfl
      rw [frameDeriv_fun_bilin d.frame i (innerSL ℝ) hd hd] at h0
      replace h0 : inner ℝ (frameDeriv d.frame i γ x) (γ x) +
          inner ℝ (γ x) (frameDeriv d.frame i γ x) = (0 : ℝ) := h0
      rw [real_inner_comm (γ x), Complex.inner, mul_comm] at h0
      linarith
    have h3 : ‖conj (γ x) * frameDeriv d.frame i γ x‖ = ‖frameDeriv d.frame i γ x‖ := by
      rw [norm_mul, RCLike.norm_conj, (hphase x hx).2, one_mul]
    rw [← h3, ← Complex.abs_im_eq_norm.2 h2]
    calc 2 * |(conj (γ x) * frameDeriv d.frame i γ x).im|
        = |(h x - f x).2 i| := by rw [h1, abs_mul, abs_two]
      _ ≤ ‖(h x - f x).2‖ := norm_le_pi_norm (h x - f x).2 i
  -- the integrand of the tails
  set s := 2 * Real.sqrt d.strength
  have hs : 0 < s := mul_pos two_pos (Real.sqrt_pos.2 d.strength_pos)
  set W : P.carrier → ℝ := fun x => (8 / s ^ 2 + 1) *
    (‖f x - d.reference x‖ ^ 2 + ‖h x - d.reference x‖ ^ 2) + 411 * ‖(h x - f x).2‖ ^ 4
  have hW0 : ∀ x, 0 ≤ W x := fun x => by positivity
  have hclose : ∀ x ∈ U, ‖γ x - 1‖ ^ 4 ≤ W x := fun x hx => by
    have hx1 : 0 < d.exhaustion x :=
      one_pos.trans ((le_max_right T 1).trans_lt (show max T 1 < d.exhaustion x from hx))
    have hR := d.reference_eq hx1
    have h1 : s * ‖γ x - 1‖ ≤ ‖f x - d.reference x‖ + ‖h x - d.reference x‖ := by
      have e : s • (g x - 1) = (h x - d.reference x).1 - (f x - d.reference x).1 * g x := by
        rw [hR, Prod.fst_sub, Prod.fst_sub, sub_mul, Quaternion.coe_mul_eq_smul, hgf x,
          smul_sub, show (s : ℍ[ℝ]) = s • 1 by simp [Algebra.smul_def]]
        abel
      calc s * ‖γ x - 1‖ = ‖(h x - d.reference x).1 - (f x - d.reference x).1 * g x‖ := by
            rw [← norm_sub_one_eq (hgn x) (hphase x hx).2 rfl, ← e, norm_smul,
              Real.norm_of_nonneg hs.le]
        _ ≤ ‖(h x - d.reference x).1‖ + ‖(f x - d.reference x).1‖ := by
            refine (norm_sub_le _ _).trans (le_of_eq ?_)
            rw [norm_mul, hgn, mul_one]
        _ ≤ _ := by
            rw [add_comm]
            exact add_le_add (norm_fst_le _) (norm_fst_le _)
    have h2 : ‖γ x - 1‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by rw [(hphase x hx).2, norm_one]; norm_num)
    have h3 : ‖γ x - 1‖ ^ 4 ≤ 4 * ‖γ x - 1‖ ^ 2 := by
      nlinarith [pow_le_pow_left₀ (norm_nonneg (γ x - 1)) h2 2, sq_nonneg ‖γ x - 1‖]
    have h4 : 4 * ‖γ x - 1‖ ^ 2 ≤
        8 / s ^ 2 * (‖f x - d.reference x‖ ^ 2 + ‖h x - d.reference x‖ ^ 2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith [pow_le_pow_left₀ (by positivity) h1 2,
        sq_nonneg (‖f x - d.reference x‖ - ‖h x - d.reference x‖)]
    have : 0 ≤ 411 * ‖(h x - f x).2‖ ^ 4 := by positivity
    simp only [W]
    nlinarith [sq_nonneg ‖f x - d.reference x‖, sq_nonneg ‖h x - d.reference x‖]
  have hW : Integrable W ν := by
    refine (((hf.memLp_sub.integrable_norm_pow two_ne_zero).add
      (hh.memLp_sub.integrable_norm_pow two_ne_zero)).const_mul _).add (Integrable.const_mul ?_ _)
    have h0 : MemLp (fun x => h x - f x) 2 ν :=
      (hh.memLp_sub.sub hf.memLp_sub).ae_eq (ae_of_all _ fun x => by simp)
    have h1 : ∀ i, MemLp (fun x => frameDeriv d.frame i h x - frameDeriv d.frame i f x) 2 ν :=
      fun i => ((hh.memLp_frameDeriv_sub i).sub (hf.memLp_frameDeriv_sub i)).ae_eq
        (ae_of_all _ fun x => by simp)
    obtain ⟨J, hJ⟩ := exists_jet_of_memLp_sub (he := d.isFrame) hh.contMDiff hf.contMDiff h0 h1
    obtain ⟨S, hS⟩ := d.exists_eLpNorm_four_le_jet (V := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)
    have hc : Continuous fun x => (h x - f x).2 :=
      continuous_snd.comp (hh.contMDiff.continuous.sub hf.contMDiff.continuous)
    have h4 : eLpNorm (fun x => (h x - f x).2) 4 ν < ⊤ := by
      refine lt_of_le_of_lt ((eLpNorm_mono_ae ?_).trans (hS J).1)
        (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top)
      filter_upwards [hJ] with x hx
      rw [hx]
      exact (le_max_left _ _).trans (norm_snd_le (pairToTriple (h x - f x)))
    exact MemLp.integrable_norm_pow (p := 4) ⟨hc.aestronglyMeasurable, h4⟩ (by norm_num)
  -- the tails
  choose N hN using d.exists_nat_endChart
  set K : ℝ := ∑ i, ((N i : ℝ) + 1) ^ 2
  set F : ℝ → ℝ := fun t => 5 * (K * ∫ x in {x | t < d.exhaustion x}, W x ∂ν) ^ (1 / 4 : ℝ)
  have hlim : Tendsto F atTop (𝓝 0) := by
    have h := tendsto_setIntegral_of_antitone (μ := ν) (f := W)
      (s := fun t : ℝ => {x | t < d.exhaustion x})
      (fun t => measurableSet_lt measurable_const d.contMDiff_exhaustion.continuous.measurable)
      (fun a c hac x hx => lt_of_le_of_lt hac hx) ⟨0, hW.integrableOn⟩
    have hI : (⋂ t : ℝ, {x | t < d.exhaustion x}) = ∅ :=
      eq_empty_of_forall_notMem fun x hx => lt_irrefl (d.exhaustion x)
        (mem_iInter.1 hx (d.exhaustion x) :)
    rw [hI, setIntegral_empty] at h
    simpa [F, Real.zero_rpow] using
      ((h.const_mul K).rpow_const (p := (1 / 4 : ℝ)) (Or.inr (by norm_num))).const_mul 5
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun x =>
    norm_nonneg _) ?_ (hlim.comp ((tendsto_atTop_add_const_right _ (-2) tendsto_id).comp
      tendsto_comap)))
  filter_upwards [preimage_mem_comap (Ioi_mem_atTop (max T 1 + 2))] with x hx
  replace hx : max T 1 + 2 < d.exhaustion x := hx
  have hxU : x ∈ U := show max T 1 < d.exhaustion x by linarith
  rw [norm_sub_one_eq (hgn x) (hphase x hxU).2 rfl]
  obtain ⟨i, y, hy, rfl⟩ := d.exists_endChart_eq
    (show 1 < d.exhaustion x by linarith [le_max_right T 1])
  have hτ := d.exhaustion_endChart i hy
  set t : ℝ := d.exhaustion (d.endChart i y) - 2
  have ht : max T 1 < t := by simp only [t]; linarith
  set U' : Set P.carrier := {x | t < d.exhaustion x}
  have hU'o : IsOpen U' := isOpen_lt continuous_const d.contMDiff_exhaustion.continuous
  have hU'U : U' ⊆ U := fun z (hz : t < _) => show max T 1 < d.exhaustion z by linarith
  have hU' := d.isRotatedFlatRegion.mono hU'o
    (fun z (hz : t < _) => show 0 < d.exhaustion z by linarith [le_max_right T 1])
  set O : Set (Fin 3 → ℝ) := {z | t - 1 < z 2}
  have hO : IsOpen O := isOpen_lt continuous_const (continuous_apply 2)
  have hO0 : ∀ z ∈ O, 0 < z 2 := fun z (hz : t - 1 < _) => by linarith [le_max_right T 1]
  have hΦU : MapsTo (d.endChart i) O U' := fun z hz => by
    show t < d.exhaustion _
    rw [d.exhaustion_endChart i (hO0 z hz)]
    linarith [show t - 1 < z 2 from hz]
  have hbox : Icc ![y 0 - 1 / 2, y 1 - 1 / 2, y 2 - 1 / 2]
      ![y 0 - 1 / 2 + 1, y 1 - 1 / 2 + 1, y 2 + 1 / 2] ⊆ O := fun z hz => by
    show t - 1 < z 2
    have h2 := hz.1 2
    simp [t, hτ] at h2 ⊢
    linarith
  have hK : ((N i : ℝ) + 1) ^ 2 ≤ K :=
    Finset.single_le_sum (f := fun i => ((N i : ℝ) + 1) ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)
  have hbound : ∀ G : (Fin 3 → ℝ) → ℝ, (∀ z, 0 ≤ G z) →
      (∀ z ∈ O, G z ≤ W (d.endChart i z)) →
      ∫ z in Icc ![y 0 - 1 / 2, y 1 - 1 / 2, y 2 - 1 / 2]
        ![y 0 - 1 / 2 + 1, y 1 - 1 / 2 + 1, y 2 + 1 / 2], G z ≤ K * ∫ z in U', W z ∂ν :=
    fun G hG0 hG => by
      refine ((integral_mono_of_nonneg (ae_of_all _ hG0) ?_ ?_).trans
        (hU'.setIntegral_box_le hO (d.contMDiff_endChart i).contMDiffOn hΦU
          (fun z hz => d.mfderiv_endChart i (hO0 z hz)) (fun z _ w _ => hN i z w) hbox
          hW.integrableOn fun z _ => hW0 z)).trans
          (mul_le_mul_of_nonneg_right hK (setIntegral_nonneg hU'o.measurableSet fun z _ => hW0 z))
      · have hR := d.contMDiff_reference.continuous
        have hfc := hf.contMDiff.continuous
        have hhc := hh.contMDiff.continuous
        have hWc : Continuous W := by
          simp only [W]
          fun_prop
        exact (hWc.comp (d.contMDiff_endChart i).continuous).integrableOn_Icc
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
        exact hG z (hbox hz)
  set w : (Fin 3 → ℝ) → ℂ := fun z => γ (d.endChart i z) - 1
  have hwd : ContDiff ℝ 1 w :=
    ((contMDiff_iff_contDiff.1 (hγ.comp (d.contMDiff_endChart i))).of_le (by simp)).sub
      contDiff_const
  refine norm_le_of_box hwd y (hbound _ (fun z => by positivity) fun z hz =>
    hclose _ (hU'U (hΦU hz))) (hbound _ (fun z => by positivity) fun z hz => ?_)
  -- the derivative in the coordinates
  have hz0 := hO0 z hz
  have hxz := hU'U (hΦU hz)
  have hd : ∀ k, ‖fderiv ℝ w z (Pi.single k 1)‖ ≤
      3 / 2 * ‖(h (d.endChart i z) - f (d.endChart i z)).2‖ := fun k => by
    have e1 : fderiv ℝ w z = fderiv ℝ (fun z => γ (P.endMap i (d.endCoord i) z))
        (z + Pi.single 2 1) := by
      simp only [w, endChart, fderiv_sub_const]
      exact fderiv_comp_add_right (f := fun z => γ (P.endMap i (d.endCoord i) z))
        (Pi.single 2 1 : Fin 3 → ℝ)
    rw [e1, d.fderiv_comp_endMap i (by simp; linarith) (hγ.mdifferentiableAt (by simp)) k]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun l _ => ?_).trans (le_of_eq
      (?_ : ∑ _l : Fin 3, 1 / 2 * ‖(h (d.endChart i z) - f (d.endChart i z)).2‖ = _)))
    · rw [norm_smul, Real.norm_eq_abs]
      refine (mul_le_of_le_one_left (norm_nonneg _) (d.abs_axisTurn_le _ k l)).trans ?_
      have := hθ _ hxz l
      simp only [endChart] at this ⊢
      linarith
    · simp
      ring
  have hD : ‖fderiv ℝ w z‖ ≤ 9 / 2 * ‖(h (d.endChart i z) - f (d.endChart i z)).2‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a => ?_
    conv_lhs => rw [pi_eq_sum_univ' a]
    simp only [map_sum, map_smul]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => ?_).trans (le_of_eq
      (?_ : ∑ _k : Fin 3, ‖a‖ * (3 / 2 * ‖(h (d.endChart i z) - f (d.endChart i z)).2‖) = _)))
    · rw [norm_smul]
      exact mul_le_mul (norm_le_pi_norm a k) (hd k) (norm_nonneg _) (norm_nonneg _)
    · rw [Fin.sum_univ_three]
      ring
  refine (pow_le_pow_left₀ (norm_nonneg _) hD 4).trans ?_
  simp only [W, mul_pow]
  have h0 : 0 ≤ ‖(h (d.endChart i z) - f (d.endChart i z)).2‖ ^ 4 := by positivity
  have h1 : 0 ≤ (8 / s ^ 2 + 1) * (‖f (d.endChart i z) - d.reference (d.endChart i z)‖ ^ 2 +
      ‖h (d.endChart i z) - d.reference (d.endChart i z)‖ ^ 2) := by positivity
  linarith

end SeibergWitten.TorsionSide.TorusManifold.PreData

end
