/-
Integral estimates on squares.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Wirtinger
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Integral estimates on squares

For a function on a square of side `L` the mean oscillation is at most `L` times the integral of
its two partial derivatives, and its supremum on a line of the square is at most the mean plus
the integral of the derivative along the line.  Averaged over the squares between two sizes this
bounds what the maximum principle needs by integrals over the square.

## Main definitions

* `StableMappingClass.Moduli.centredSquare`: the closed square with given centre and half side.

## Main statements

* `StableMappingClass.Moduli.setIntegral_norm_sub_mean_le`: the inequality of Poincaré.
* `StableMappingClass.Moduli.mul_le_of_le_norm_on_frontier`: the averaged boundary bound.
-/

open Complex MeasureTheory Set Topology
open scoped Interval

noncomputable section

namespace StableMappingClass.Moduli

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The closed square with centre `c` and half side `t`. -/
def centredSquare (c : ℂ) (t : ℝ) : Set ℂ :=
  Icc (c.re - t) (c.re + t) ×ℂ Icc (c.im - t) (c.im + t)

/-- A point with given coordinates lies in a square iff its coordinates lie in the sides. -/
theorem add_mul_I_mem_centredSquare {c : ℂ} {t x y : ℝ} :
    (x : ℂ) + y * I ∈ centredSquare c t ↔
      x ∈ Icc (c.re - t) (c.re + t) ∧ y ∈ Icc (c.im - t) (c.im + t) := by
  simp [centredSquare, mem_reProdIm]

/-- A square is compact. -/
theorem isCompact_centredSquare (c : ℂ) (t : ℝ) : IsCompact (centredSquare c t) :=
  isCompact_Icc.reProdIm isCompact_Icc

/-- The area of a square. -/
theorem volume_real_centredSquare (c : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    volume.real (centredSquare c t) = (2 * t) * (2 * t) := by
  have h : centredSquare c t = measurableEquivRealProd ⁻¹'
      (Icc (c.re - t) (c.re + t) ×ˢ Icc (c.im - t) (c.im + t)) := rfl
  rw [measureReal_def, h, volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_prod, ENNReal.toReal_mul, Real.volume_Icc, Real.volume_Icc,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
  ring

/-- Fubini on a square. -/
theorem setIntegral_centredSquare {g : ℂ → E} {c : ℂ} {t : ℝ}
    (hg : IntegrableOn g (centredSquare c t)) :
    let I₁ := Icc (c.re - t) (c.re + t)
    let I₂ := Icc (c.im - t) (c.im + t)
    (∫ x in I₁, ∫ y in I₂, g (x + y * I) = ∫ z in centredSquare c t, g z) ∧
      (∫ y in I₂, ∫ x in I₁, g (x + y * I) = ∫ z in centredSquare c t, g z) ∧
      IntegrableOn (fun x : ℝ => ∫ y in I₂, g (x + y * I)) I₁ ∧
      IntegrableOn (fun y : ℝ => ∫ x in I₁, g (x + y * I)) I₂ := by
  intro I₁ I₂
  have he : MeasurePreserving measurableEquivRealProd.symm :=
    volume_preserving_equiv_real_prod.symm
  have hpre : measurableEquivRealProd.symm ⁻¹' centredSquare c t = I₁ ×ˢ I₂ := rfl
  have hfun : (fun p : ℝ × ℝ => g (measurableEquivRealProd.symm p)) =
      fun p => g (p.1 + p.2 * I) := by
    funext p
    rw [measurableEquivRealProd_symm_apply, mk_eq_add_mul_I]
  have hi : IntegrableOn (fun p : ℝ × ℝ => g (p.1 + p.2 * I)) (I₁ ×ˢ I₂) := by
    rw [← hfun, ← hpre]
    exact (he.integrableOn_comp_preimage measurableEquivRealProd.symm.measurableEmbedding).2 hg
  have heq : ∫ p in I₁ ×ˢ I₂, g (p.1 + p.2 * I) = ∫ z in centredSquare c t, g z := by
    rw [← hfun, ← hpre]
    exact he.setIntegral_preimage_emb measurableEquivRealProd.symm.measurableEmbedding g _
  rw [Measure.volume_eq_prod] at hi heq
  rw [IntegrableOn, ← Measure.prod_restrict] at hi
  rw [← Measure.prod_restrict] at heq
  exact ⟨(integral_integral hi).trans heq,
    (integral_integral_swap (f := fun x y : ℝ => g (x + y * I)) hi).symm.trans
      ((integral_integral hi).trans heq),
    hi.integral_prod_left, hi.integral_prod_right⟩

/-- Two values on a segment differ by at most the integral of the derivative. -/
theorem norm_sub_le_setIntegral_norm {g g' : ℝ → ℂ} {α β s s' : ℝ}
    (hd : ∀ x ∈ Icc α β, HasDerivAt g (g' x) x) (hc : ContinuousOn g' (Icc α β))
    (hs : s ∈ Icc α β) (hs' : s' ∈ Icc α β) :
    ‖g s - g s'‖ ≤ ∫ x in Icc α β, ‖g' x‖ := by
  have hsub : [[s', s]] ⊆ Icc α β := uIcc_subset_Icc hs' hs
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => hd x (hsub hx))
    (hc.mono hsub).intervalIntegrable]
  exact intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
    (setIntegral_mono_set hc.norm.integrableOn_Icc (ae_of_all _ fun x => norm_nonneg _)
      (uIoc_subset_uIcc.trans hsub).eventuallyLE)

/-- A value on a segment is at most the mean plus the integral of the derivative. -/
theorem norm_le_average_add_setIntegral_norm {g g' : ℝ → ℂ} {α β s : ℝ} (hαβ : α < β)
    (hd : ∀ x ∈ Icc α β, HasDerivAt g (g' x) x) (hc : ContinuousOn g' (Icc α β))
    (hs : s ∈ Icc α β) :
    ‖g s‖ ≤ (β - α)⁻¹ * (∫ x in Icc α β, ‖g x‖) + ∫ x in Icc α β, ‖g' x‖ := by
  set J := ∫ x in Icc α β, ‖g' x‖
  have hg : ContinuousOn g (Icc α β) := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have h : ∀ x ∈ Icc α β, ‖g s‖ ≤ ‖g x‖ + J := fun x hx =>
    (norm_le_norm_add_norm_sub' (g s) (g x)).trans
      (add_le_add le_rfl (norm_sub_le_setIntegral_norm hd hc hs hx))
  have hm : (β - α) * ‖g s‖ ≤ (∫ x in Icc α β, ‖g x‖) + (β - α) * J := by
    have := setIntegral_mono_on ((continuousOn_const (c := ‖g s‖)).integrableOn_Icc (μ := volume))
      ((hg.norm.add (continuousOn_const (c := J))).integrableOn_Icc) measurableSet_Icc h
    simp only [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hαβ.le] at this
    rwa [Pi.add_def, integral_add hg.norm.integrableOn_Icc
      (continuousOn_const (c := J)).integrableOn_Icc, setIntegral_const,
      Real.volume_real_Icc_of_le hαβ.le, smul_eq_mul] at this
  refine le_of_mul_le_mul_left (le_of_le_of_eq hm ?_) (sub_pos.2 hαβ)
  rw [mul_add, mul_inv_cancel_left₀ (sub_pos.2 hαβ).ne']

/-- The derivatives of the restrictions of a function to horizontal and vertical lines. -/
theorem hasDerivAt_comp_lines {u : ℂ → ℂ} {x y : ℝ}
    (hu : DifferentiableAt ℝ u (x + y * I)) :
    HasDerivAt (fun s : ℝ => u (s + y * I)) (fderiv ℝ u (x + y * I) 1) x ∧
      HasDerivAt (fun s : ℝ => u (x + s * I)) (fderiv ℝ u (x + y * I) I) y := by
  constructor
  · exact hu.hasFDerivAt.comp_hasDerivAt x
      (((HasDerivAt.ofReal_comp (hasDerivAt_id x)).add_const _).congr_deriv Complex.ofReal_one)
  · exact hu.hasFDerivAt.comp_hasDerivAt y
      (((HasDerivAt.mul_const (HasDerivAt.ofReal_comp (hasDerivAt_id y)) I).const_add _).congr_deriv
        (by simp))

/-- **The inequality of Poincaré on a square**, for the mean oscillation. -/
theorem setIntegral_norm_sub_mean_le {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f) (c : ℂ) {t : ℝ}
    (ht : 0 < t) :
    ∫ z in centredSquare c t,
        ‖f z - (volume.real (centredSquare c t))⁻¹ • ∫ w in centredSquare c t, f w‖ ≤
      2 * t * ((∫ z in centredSquare c t, ‖fderiv ℝ f z 1‖) +
        ∫ z in centredSquare c t, ‖fderiv ℝ f z I‖) := by
  set Q := centredSquare c t with hQdef
  set I₁ := Icc (c.re - t) (c.re + t)
  set I₂ := Icc (c.im - t) (c.im + t)
  have hQ := isCompact_centredSquare c t
  have hA : volume.real Q = (2 * t) * (2 * t) := volume_real_centredSquare c ht.le
  have hdc : ∀ v, Continuous fun z => fderiv ℝ f z v := fun v =>
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  set X : ℝ → ℝ := fun y => ∫ x in I₁, ‖fderiv ℝ f (x + y * I) 1‖
  set Y : ℝ → ℝ := fun x => ∫ y in I₂, ‖fderiv ℝ f (x + y * I) I‖
  have hXc : Continuous X := continuous_parametric_integral_of_continuous
    (f := fun y x : ℝ => ‖fderiv ℝ f (x + y * I) 1‖)
    (((hdc 1).norm).comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.2 : ℂ) + p.1 * I))
    isCompact_Icc
  have hYc : Continuous Y := continuous_parametric_integral_of_continuous
    (f := fun x y : ℝ => ‖fderiv ℝ f (x + y * I) I‖)
    (((hdc I).norm).comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * I))
    isCompact_Icc
  have hXi : ∫ z in Q, X z.im = 2 * t * ∫ z in Q, ‖fderiv ℝ f z 1‖ := by
    rw [← (setIntegral_centredSquare
      ((hXc.comp' continuous_im).continuousOn.integrableOn_compact hQ)).1,
      ← (setIntegral_centredSquare ((hdc 1).norm.continuousOn.integrableOn_compact hQ)).2.1]
    simp [X, I₁, Real.volume_real_Icc_of_le (show c.re - t ≤ c.re + t by linarith),
      show c.re + t - (c.re - t) = 2 * t by ring]
  have hYi : ∫ z in Q, Y z.re = 2 * t * ∫ z in Q, ‖fderiv ℝ f z I‖ := by
    rw [← (setIntegral_centredSquare
      ((hYc.comp' continuous_re).continuousOn.integrableOn_compact hQ)).2.1,
      ← (setIntegral_centredSquare ((hdc I).norm.continuousOn.integrableOn_compact hQ)).1]
    simp [Y, I₂, Real.volume_real_Icc_of_le (show c.im - t ≤ c.im + t by linarith),
      show c.im + t - (c.im - t) = 2 * t by ring]
  have hpair : ∀ p ∈ Q, ∀ q ∈ Q, ‖f p - f q‖ ≤ X p.im + Y q.re := by
    intro p hp q hq
    have h1 : ‖f p - f (q.re + p.im * I)‖ ≤ X p.im := by
      have := norm_sub_le_setIntegral_norm (g := fun s : ℝ => f (s + p.im * I))
        (fun x _ => (hasDerivAt_comp_lines (hf.differentiable one_ne_zero _)).1)
        (((hdc 1).comp (by fun_prop : Continuous fun s : ℝ => (s : ℂ) + p.im * I)).continuousOn)
        hp.1 hq.1
      rwa [re_add_im] at this
    have h2 : ‖f (q.re + p.im * I) - f q‖ ≤ Y q.re := by
      have := norm_sub_le_setIntegral_norm (g := fun s : ℝ => f (q.re + s * I))
        (fun x _ => (hasDerivAt_comp_lines (hf.differentiable one_ne_zero _)).2)
        (((hdc I).comp (by fun_prop : Continuous fun s : ℝ => (q.re : ℂ) + s * I)).continuousOn)
        hp.2 hq.2
      rwa [re_add_im] at this
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h1 h2)
  have hfi : IntegrableOn f Q := hf.continuous.continuousOn.integrableOn_compact hQ
  have hYq : IntegrableOn (fun q : ℂ => Y q.re) Q :=
    (hYc.comp continuous_re).continuousOn.integrableOn_compact hQ
  have hpoint : ∀ p ∈ Q, ‖f p - (volume.real Q)⁻¹ • ∫ w in Q, f w‖ ≤
      X p.im + (2 * t)⁻¹ * ∫ z in Q, ‖fderiv ℝ f z I‖ := by
    intro p hp
    have hpos : 0 < volume.real Q := by rw [hA]; positivity
    have he : f p - (volume.real Q)⁻¹ • ∫ w in Q, f w =
        (volume.real Q)⁻¹ • ∫ w in Q, (f p - f w) := by
      rw [integral_sub (integrableOn_const (C := f p) hQ.measure_ne_top) hfi, setIntegral_const,
        smul_sub,
        inv_smul_smul₀ hpos.ne']
    rw [he, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le)]
    refine (mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans
      (setIntegral_mono_on ((integrableOn_const (C := f p) hQ.measure_ne_top).sub hfi).norm
        ((integrableOn_const (C := X p.im) hQ.measure_ne_top).add hYq) hQ.measurableSet
        (hpair p hp))) (inv_nonneg.2 hpos.le)).trans_eq ?_
    simp only [Pi.add_apply]
    rw [integral_add (integrableOn_const (C := X p.im) hQ.measure_ne_top) hYq, setIntegral_const,
      hYi,
      smul_eq_mul, hA]
    field_simp
  refine (setIntegral_mono_on
    ((hf.continuous.sub continuous_const).norm.continuousOn.integrableOn_compact hQ)
    (((hXc.comp continuous_im).continuousOn.integrableOn_compact hQ).add
      (integrableOn_const (C := (2 * t)⁻¹ * ∫ z in Q, ‖fderiv ℝ f z I‖) hQ.measure_ne_top))
    hQ.measurableSet hpoint).trans_eq ?_
  simp only [Pi.add_apply, Function.comp_apply]
  rw [integral_add ((hXc.comp' continuous_im).continuousOn.integrableOn_compact hQ)
    (integrableOn_const (C := (2 * t)⁻¹ * ∫ z in Q, ‖fderiv ℝ f z I‖) hQ.measure_ne_top),
    setIntegral_const, hXi, smul_eq_mul, hA]
  field_simp

/-- **The averaged boundary bound.**  If every square about `c` of half side in `[a, 2a]` has on
its frontier a point where `|u|` is at least `m`, then `a m` is at most `a⁻¹ ∫ |u|` plus twice
the integrals of the partial derivatives, all over the square of half side `2a`. -/
theorem mul_le_of_le_norm_on_frontier {u : ℂ → ℂ} {U : Set ℂ} {c : ℂ} {a m : ℝ} (hU : IsOpen U)
    (hu : ContDiffOn ℝ 1 u U) (ha : 0 < a) (hsub : centredSquare c (2 * a) ⊆ U)
    (h : ∀ t ∈ Icc a (2 * a), ∃ w ∈ frontier (centredSquare c t), m ≤ ‖u w‖) :
    a * m ≤ a⁻¹ * (∫ z in centredSquare c (2 * a), ‖u z‖) +
      2 * ((∫ z in centredSquare c (2 * a), ‖fderiv ℝ u z 1‖) +
        ∫ z in centredSquare c (2 * a), ‖fderiv ℝ u z I‖) := by
  set Q := centredSquare c (2 * a)
  set I₁ := Icc (c.re - 2 * a) (c.re + 2 * a)
  set I₂ := Icc (c.im - 2 * a) (c.im + 2 * a)
  have hQ : IsCompact Q := isCompact_centredSquare c _
  have hdc : ∀ v, ContinuousOn (fun z => fderiv ℝ u z v) Q := fun v =>
    ((hu.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const).mono hsub
  have hu0 : ContinuousOn (fun z => ‖u z‖) Q := (hu.continuousOn.mono hsub).norm
  -- bounds on vertical and horizontal lines
  set V : ℝ → ℝ := fun x => (4 * a)⁻¹ * (∫ y in I₂, ‖u (x + y * I)‖) +
    ∫ y in I₂, ‖fderiv ℝ u (x + y * I) I‖
  set H : ℝ → ℝ := fun y => (4 * a)⁻¹ * (∫ x in I₁, ‖u (x + y * I)‖) +
    ∫ x in I₁, ‖fderiv ℝ u (x + y * I) 1‖
  have hdiff : ∀ z ∈ Q, DifferentiableAt ℝ u z := fun z hz =>
    (hu.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hsub hz))
  have hV : ∀ z ∈ Q, ‖u z‖ ≤ V z.re := by
    intro z hz
    have := norm_le_average_add_setIntegral_norm (g := fun s : ℝ => u (z.re + s * I))
      (show c.im - 2 * a < c.im + 2 * a by linarith)
      (fun y hy => (hasDerivAt_comp_lines
        (hdiff _ (add_mul_I_mem_centredSquare.2 ⟨hz.1, hy⟩))).2)
      ((hdc I).comp (by fun_prop) fun y hy => add_mul_I_mem_centredSquare.2 ⟨hz.1, hy⟩) hz.2
    simpa [V, I₂, re_add_im, show c.im + 2 * a - (c.im - 2 * a) = 4 * a by ring] using this
  have hH : ∀ z ∈ Q, ‖u z‖ ≤ H z.im := by
    intro z hz
    have := norm_le_average_add_setIntegral_norm (g := fun s : ℝ => u (s + z.im * I))
      (show c.re - 2 * a < c.re + 2 * a by linarith)
      (fun x hx => (hasDerivAt_comp_lines
        (hdiff _ (add_mul_I_mem_centredSquare.2 ⟨hx, hz.2⟩))).1)
      ((hdc 1).comp (by fun_prop) fun x hx => add_mul_I_mem_centredSquare.2 ⟨hx, hz.2⟩) hz.1
    simpa [H, I₁, re_add_im, show c.re + 2 * a - (c.re - 2 * a) = 4 * a by ring] using this
  have hi : ∀ g : ℂ → ℝ, ContinuousOn g Q → IntegrableOn g Q :=
    fun g hg => hg.integrableOn_compact hQ
  have hF0 := setIntegral_centredSquare (hi _ hu0)
  have hF1 := setIntegral_centredSquare (hi _ (hdc 1).norm)
  have hFI := setIntegral_centredSquare (hi _ (hdc I).norm)
  have hVi : IntegrableOn V I₁ := (hF0.2.2.1.const_mul _).add hFI.2.2.1
  have hHi : IntegrableOn H I₂ := (hF0.2.2.2.const_mul _).add hF1.2.2.2
  have hVs : ∫ x in I₁, V x =
      (4 * a)⁻¹ * (∫ z in Q, ‖u z‖) + ∫ z in Q, ‖fderiv ℝ u z I‖ := by
    simp only [V]
    rw [integral_add (hF0.2.2.1.const_mul _) hFI.2.2.1, integral_const_mul, hF0.1, hFI.1]
  have hHs : ∫ y in I₂, H y =
      (4 * a)⁻¹ * (∫ z in Q, ‖u z‖) + ∫ z in Q, ‖fderiv ℝ u z 1‖ := by
    simp only [H]
    rw [integral_add (hF0.2.2.2.const_mul _) hF1.2.2.2, integral_const_mul, hF0.2.1, hF1.2.1]
  have hVn : ∀ x, 0 ≤ V x := fun x => add_nonneg
    (mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _))
    (integral_nonneg fun _ => norm_nonneg _)
  have hHn : ∀ y, 0 ≤ H y := fun y => add_nonneg
    (mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _))
    (integral_nonneg fun _ => norm_nonneg _)
  set R : ℝ → ℝ := fun t => (V (c.re + t) + V (c.re - t)) + (H (c.im + t) + H (c.im - t))
  have hR : ∀ t ∈ Icc a (2 * a), m ≤ R t := by
    intro t ht
    obtain ⟨w, hw, hm⟩ := h t ht
    have hwt : w ∈ centredSquare c t := (isCompact_centredSquare c t).isClosed.frontier_subset hw
    have hwQ : w ∈ Q := ⟨Icc_subset_Icc (by linarith [ht.2]) (by linarith [ht.2]) hwt.1,
      Icc_subset_Icc (by linarith [ht.2]) (by linarith [ht.2]) hwt.2⟩
    rw [centredSquare, frontier_reProdIm, frontier_Icc (by linarith [ht.1]),
      frontier_Icc (by linarith [ht.1])] at hw
    refine hm.trans ?_
    have n1 := hVn (c.re + t); have n2 := hVn (c.re - t)
    have n3 := hHn (c.im + t); have n4 := hHn (c.im - t)
    rcases hw with ⟨-, hw⟩ | ⟨hw, -⟩
    · rcases hw with hw | hw
      · have := hH w hwQ; rw [hw] at this; simp only [R]; linarith
      · have := hH w hwQ; rw [mem_singleton_iff.1 hw] at this; simp only [R]; linarith
    · rcases hw with hw | hw
      · have := hV w hwQ; rw [hw] at this; simp only [R]; linarith
      · have := hV w hwQ; rw [mem_singleton_iff.1 hw] at this; simp only [R]; linarith
  -- integrate over the half sides
  have hshift : ∀ {G : ℝ → ℝ} {p : ℝ}, IntegrableOn G (Icc (p - 2 * a) (p + 2 * a)) →
      (∀ x, 0 ≤ G x) →
      IntervalIntegrable (fun t => G (p + t)) volume a (2 * a) ∧
      IntervalIntegrable (fun t => G (p - t)) volume a (2 * a) ∧
      (∫ t in a..2 * a, G (p + t)) + (∫ t in a..2 * a, G (p - t)) ≤
        ∫ x in Icc (p - 2 * a) (p + 2 * a), G x := by
    intro G p hG hn
    have hle : p - 2 * a ≤ p + 2 * a := by linarith
    have hII : IntervalIntegrable G volume (p - 2 * a) (p + 2 * a) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hle).2 hG
    have hsub' : ∀ {x y : ℝ}, p - 2 * a ≤ x → x ≤ y → y ≤ p + 2 * a →
        IntervalIntegrable G volume x y := fun hx hxy hy => hII.mono_set (by
      rw [uIcc_of_le hxy, uIcc_of_le hle]; exact Icc_subset_Icc hx hy)
    refine ⟨?_, ?_, ?_⟩
    · have := (hsub' (x := p + a) (y := p + 2 * a) (by linarith) (by linarith)
        le_rfl).comp_add_left p
      simpa using this
    · have := (hsub' (x := p - 2 * a) (y := p - a) le_rfl (by linarith)
        (by linarith)).comp_sub_left p
      simpa using this.symm
    · rw [intervalIntegral.integral_comp_add_left, intervalIntegral.integral_comp_sub_left,
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
        ← intervalIntegral.integral_add_adjacent_intervals
          (hsub' (x := p - 2 * a) (y := p) le_rfl (by linarith) (by linarith))
          (hsub' (x := p) (y := p + 2 * a) (by linarith) (by linarith) le_rfl)]
      have e1 : ∫ x in p - 2 * a..p - a, G x ≤ ∫ x in p - 2 * a..p, G x :=
        intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith)
          (ae_of_all _ hn) (hsub' le_rfl (by linarith) (by linarith))
      have e2 : ∫ x in p + a..p + 2 * a, G x ≤ ∫ x in p..p + 2 * a, G x :=
        intervalIntegral.integral_mono_interval (by linarith) (by linarith) le_rfl
          (ae_of_all _ hn) (hsub' (by linarith) (by linarith) le_rfl)
      linarith
  obtain ⟨v1, v2, v3⟩ := hshift hVi hVn
  obtain ⟨k1, k2, k3⟩ := hshift hHi hHn
  have hint := intervalIntegral.integral_mono_on (show a ≤ 2 * a by linarith)
    (intervalIntegrable_const (c := m)) ((v1.add v2).add (k1.add k2)) hR
  rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_add (v1.add v2)
    (k1.add k2), intervalIntegral.integral_add v1 v2, intervalIntegral.integral_add k1 k2,
    show 2 * a - a = a by ring] at hint
  have e0 : (4 * a)⁻¹ * (∫ z in Q, ‖u z‖) * 2 ≤ a⁻¹ * ∫ z in Q, ‖u z‖ := by
    rw [mul_inv]
    nlinarith [mul_nonneg (inv_nonneg.2 ha.le)
      (integral_nonneg (μ := volume.restrict Q) fun z => norm_nonneg (u z))]
  rw [hVs] at v3
  rw [hHs] at k3
  have p1 : 0 ≤ ∫ z in Q, ‖fderiv ℝ u z 1‖ := integral_nonneg fun z => norm_nonneg _
  have p2 : 0 ≤ ∫ z in Q, ‖fderiv ℝ u z I‖ := integral_nonneg fun z => norm_nonneg _
  linarith

end StableMappingClass.Moduli
