/-
The codifferential as the adjoint of the differential.
-/
import Canon.Lemmas.SpineCalculus.InfinitesimalRigidity.Coordinates
import Canon.Lemmas.SpineCalculus.InfinitesimalRigidity.Equivariant
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Integration by parts in the half-space

The integral of a derivative of a compactly supported function vanishes, so the hyperbolic
pairing of the codifferential of a field of triples with a test map equals the pairing of the
field with the differential of the test map.

## Main results

* `SpineCalculus.InfinitesimalRigidity.integral_fderiv_eq_zero`
* `SpineCalculus.InfinitesimalRigidity.setIntegral_codiff_eq`
-/

noncomputable section

open MeasureTheory Set Filter Topology

namespace SpineCalculus.InfinitesimalRigidity

/-- The integral of a derivative of a compactly supported function of class one vanishes. -/
theorem integral_fderiv_eq_zero {h : ℂ × ℝ → ℝ} (hh : ContDiff ℝ 1 h)
    (hc : HasCompactSupport h) (v : ℂ × ℝ) : ∫ y, fderiv ℝ h y v = 0 := by
  have := isAddHaarMeasure_volume
  have hcd : Continuous fun y => fderiv ℝ h y v :=
    (hh.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcs : HasCompactSupport fun y => fderiv ℝ h y v := hc.fderiv_apply ℝ v
  have hi : Integrable h volume := hh.continuous.integrable_of_hasCompactSupport hc
  have hi' : Integrable (fun y => fderiv ℝ h y v) volume := hcd.integrable_of_hasCompactSupport hcs
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure (ℂ × ℝ)))
    (f := fun _ => (1 : ℝ)) (g := h) (v := v) (by simp) (by simpa using hi') (by simpa using hi)
    (fun _ _ => differentiableAt_const _)
    (fun _ _ => (hh.differentiable one_ne_zero).differentiableAt)
  simpa using this

/-- A function of class one on the half-space that vanishes off a compact subset of it is of
class one and compactly supported. -/
theorem contDiff_of_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {h : ℂ × ℝ → E}
    {K : Set (ℂ × ℝ)} (hK : IsCompact K) (hKU : K ⊆ {y | 0 < y.2}) {n : WithTop ℕ∞}
    (hh : ContDiffOn ℝ n h {y | 0 < y.2}) (h0 : ∀ y ∉ K, h y = 0) :
    ContDiff ℝ n h ∧ HasCompactSupport h := by
  refine ⟨contDiff_iff_contDiffAt.2 fun y => ?_, HasCompactSupport.intro hK h0⟩
  by_cases hy : y ∈ K
  · exact hh.contDiffAt ((isOpen_lt continuous_const continuous_snd).mem_nhds (hKU hy))
  · refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hy] with y' hy'
    exact h0 y' hy'

/-- Conjugate generators act as adjoints. -/
theorem frobInner_bracket_frameGenStar (i : Fin 3) (a u : Fin 3 → ℂ) :
    frobInner (bracket (frameGenStar i) a) u = frobInner a (bracket (frameGen i) u) := by
  fin_cases i <;> simp [frobInner, bracket, frameGen, frameGenStar] <;> ring

/-- The differential in the frame is the scaled derivative of the framed map plus the action of
the generator. -/
theorem hasDerivAt_frameAd_comp {Φ : ℂ × ℝ → Fin 3 → ℂ} {y : ℂ × ℝ} (hy : 0 < y.2)
    (hΦ : DifferentiableAt ℝ Φ y) (i : Fin 3) :
    HasDerivAt (fun s : ℝ => frameAd (y + s • tangentBasis i) (Φ (y + s • tangentBasis i)))
      (y.2⁻¹ • (frameField Φ y i - bracket (frameGen i) (frameAd y (Φ y)))) 0 := by
  set e := tangentBasis i with he
  set c : ℝ → ℂ × ℝ := fun s => y + s • e with hc
  have hc0 : c 0 = y := by simp [hc]
  have hc' : HasDerivAt c e 0 := by
    simpa [hc] using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add y
  have h1 : HasDerivAt (fun s => (c s).1) e.1 0 :=
    (ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc'
  have h2 : HasDerivAt (fun s => ((c s).2 : ℂ)) (e.2 : ℂ) 0 :=
    ((ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc').ofReal_comp
  have hw : ∀ l, HasDerivAt (fun s => Φ (c s) l) (fderiv ℝ Φ y e l) 0 := fun l =>
    hasDerivAt_pi.1 (hΦ.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hc' hc0.symm) l
  have hne : ((y.2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy.ne'
  refine hasDerivAt_pi.2 fun l => ?_
  show HasDerivAt (fun s => frameAd (c s) (Φ (c s)) l) _ 0
  fin_cases l
  · refine ((((hw 0).add ((h1.const_mul 2).mul (hw 1))).sub ((h1.pow 2).mul (hw 2))).div h2
      (by rw [hc0]; exact hne)).congr_deriv ?_
    simp [hc0, frameField, frameTriple, frameForm, frameAd, ← he]
    fin_cases i <;> simp [tangentBasis, he, bracket, frameGen] <;> field_simp <;> ring
  · refine ((hw 1).sub (h1.mul (hw 2))).congr_deriv ?_
    simp [hc0, frameField, frameTriple, frameForm, frameAd, ← he]
    fin_cases i <;> simp [tangentBasis, he, bracket, frameGen] <;> field_simp <;> ring
  · refine (h2.mul (hw 2)).congr_deriv ?_
    simp [hc0, frameField, frameTriple, frameForm, frameAd, ← he]
    fin_cases i <;> simp [tangentBasis, he, bracket, frameGen] <;> field_simp <;> ring

/-- The hyperbolic pairing of the codifferential of a field with a test map is the pairing of the
field with the differential of the test map. -/
theorem setIntegral_codiff_eq {a : ℂ × ℝ → Fin 3 → Fin 3 → ℂ}
    (ha : ContDiffOn ℝ 1 a {y | 0 < y.2}) {Φ : ℂ × ℝ → Fin 3 → ℂ} (hΦ : ContDiff ℝ 1 Φ)
    {K : Set (ℂ × ℝ)} (hK : IsCompact K) (hKU : K ⊆ {y | 0 < y.2}) (hΦ0 : ∀ y ∉ K, Φ y = 0) :
    ∫ y in {y : ℂ × ℝ | 0 < y.2},
        frobInner (codiff (a y) (scaledDeriv a y)) (frameAd y (Φ y)) / y.2 ^ 3 =
      ∫ y in {y : ℂ × ℝ | 0 < y.2}, (∑ i, frobInner (a y i) (frameField Φ y i)) / y.2 ^ 3 := by
  have hU : IsOpen {y : ℂ × ℝ | 0 < y.2} := isOpen_lt continuous_const continuous_snd
  set G : Fin 3 → ℂ × ℝ → ℝ := fun i y => frobInner (a y i) (frameAd y (Φ y)) / y.2 ^ 2
  have hG : ∀ i, ContDiff ℝ 1 (G i) ∧ HasCompactSupport (G i) := by
    intro i
    refine contDiff_of_eq_zero hK hKU ?_ fun y hy => ?_
    · have he : ∀ l, ContDiffOn ℝ 1 (fun y => a y i l) {y | 0 < y.2} := fun l =>
        contDiffOn_pi.1 (contDiffOn_pi.1 ha i) l
      have hΦl : ∀ l, ContDiffOn ℝ 1 (fun y => Φ y l) {y | 0 < y.2} := fun l =>
        (contDiff_pi.1 hΦ l).contDiffOn
      have ht : ContDiffOn ℝ 1 (fun y : ℂ × ℝ => (y.2 : ℂ)) {y | 0 < y.2} :=
        (Complex.ofRealCLM.contDiff.comp contDiff_snd).contDiffOn
      have hz : ContDiffOn ℝ 1 (fun y : ℂ × ℝ => y.1) {y | 0 < y.2} := contDiff_fst.contDiffOn
      have hne : ∀ y ∈ {y : ℂ × ℝ | 0 < y.2}, (y.2 : ℂ) ≠ 0 := fun y hy =>
        Complex.ofReal_ne_zero.2 (ne_of_gt (show (0 : ℝ) < y.2 from hy))
      have hu : ∀ l, ContDiffOn ℝ 1 (fun y => frameAd y (Φ y) l) {y | 0 < y.2} := by
        intro l
        fin_cases l
        · exact (((hΦl 0).add ((contDiffOn_const.mul hz).mul (hΦl 1))).sub
            ((hz.pow 2).mul (hΦl 2))).mul (ht.inv hne)
        · exact (hΦl 1).sub (hz.mul (hΦl 2))
        · exact ht.mul (hΦl 2)
      have hm : ∀ l, ContDiffOn ℝ 1
          (fun y => ((starRingEnd ℂ) (a y i l) * frameAd y (Φ y) l).re) {y | 0 < y.2} := fun l =>
        Complex.reCLM.contDiff.comp_contDiffOn
          ((Complex.conjCLE.contDiff.comp_contDiffOn (he l)).mul (hu l))
      exact (((hm 0).add (contDiffOn_const.mul (hm 1))).add (hm 2)).div
        (contDiff_snd.pow 2).contDiffOn fun y hy =>
          pow_ne_zero 2 (ne_of_gt (show (0 : ℝ) < y.2 from hy))
    · simp [G, hΦ0 y hy, frameAd, frobInner]
  have hpt : ∀ y ∈ {y : ℂ × ℝ | 0 < y.2},
      frobInner (codiff (a y) (scaledDeriv a y)) (frameAd y (Φ y)) / y.2 ^ 3 =
        (∑ i, frobInner (a y i) (frameField Φ y i)) / y.2 ^ 3 -
          ∑ i, fderiv ℝ (G i) y (tangentBasis i) := by
    intro y hy
    have hy' : (0 : ℝ) < y.2 := hy
    have hd : ∀ i, fderiv ℝ (G i) y (tangentBasis i) =
        (frobInner (scaledDeriv a y i i) (frameAd y (Φ y)) + frobInner (a y i)
          (frameField Φ y i - bracket (frameGen i) (frameAd y (Φ y)))) / y.2 ^ 3 -
          2 * (tangentBasis i).2 * frobInner (a y i) (frameAd y (Φ y)) / y.2 ^ 3 := by
      intro i
      set e := tangentBasis i with he
      set c : ℝ → ℂ × ℝ := fun s => y + s • e with hc
      have hc0 : c 0 = y := by simp [hc]
      have hc' : HasDerivAt c e 0 := by
        simpa [hc] using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add y
      have h2 : HasDerivAt (fun s => (c s).2) e.2 0 :=
        (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc'
      have hda : DifferentiableAt ℝ (fun y => a y i) y :=
        differentiableAt_pi.1 ((ha.contDiffAt (hU.mem_nhds hy)).differentiableAt one_ne_zero) i
      have hai : ∀ l, HasDerivAt (fun s => a (c s) i l)
          (fderiv ℝ (fun y => a y i) y e l) 0 := fun l =>
        hasDerivAt_pi.1 (hda.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hc' hc0.symm) l
      have hu := hasDerivAt_pi.1 (hasDerivAt_frameAd_comp hy' (Φ := Φ)
        (hΦ.differentiable one_ne_zero).differentiableAt i)
      have hm : ∀ l, HasDerivAt
          (fun s => ((starRingEnd ℂ) (a (c s) i l) * frameAd (c s) (Φ (c s)) l).re)
          (((starRingEnd ℂ) (fderiv ℝ (fun y => a y i) y e l) * frameAd y (Φ y) l).re +
            ((starRingEnd ℂ) (a y i l) * (y.2⁻¹ • (frameField Φ y i -
              bracket (frameGen i) (frameAd y (Φ y)))) l).re) 0 := fun l => by
        have h := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
          (hai l)).mul (hu l)
        have h' := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
        simpa [Function.comp_def, hc0, hc] using h'
      have hq := (((hm 0).fun_add ((hm 1).const_mul 2)).fun_add (hm 2)).fun_div
        (h2.fun_pow 2) (by simp [hc0, hy'.ne'])
      have hl := ((hG i).1.differentiable one_ne_zero).differentiableAt (x := y)
        |>.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hc' hc0.symm
      rw [hl.unique hq]
      simp [hc0, frobInner, scaledDeriv, ← he]
      field_simp
      ring
    simp only [hd]
    rw [Fin.sum_univ_three, Fin.sum_univ_three, codiff, Fin.sum_univ_three]
    have hs : ∀ u v w : Fin 3 → ℂ, frobInner u (v - w) = frobInner u v - frobInner u w :=
      fun u v w => (frobInnerL u).map_sub v w
    have hs' : ∀ u v w : Fin 3 → ℂ, frobInner (u - v) w = frobInner u w - frobInner v w :=
      fun u v w => congrArg (fun L => L w) (frobInnerL.map_sub u v)
    have h2 : frobInner ((2 : ℂ) • a y 2) (frameAd y (Φ y)) =
        2 * frobInner (a y 2) (frameAd y (Φ y)) := by
      rw [← frobInner_smul_left]
      norm_num [Complex.real_smul, two_smul]
    simp only [frobInner_add_left, hs, hs', h2, frobInner_bracket_frameGenStar]
    simp [tangentBasis]
    field_simp
    ring
  have hint : ∀ i, IntegrableOn (fun y => fderiv ℝ (G i) y (tangentBasis i)) {y | 0 < y.2} :=
    fun i => ((((hG i).1.continuous_fderiv one_ne_zero).clm_apply continuous_const
      ).integrable_of_hasCompactSupport ((hG i).2.fderiv_apply ℝ _)).integrableOn
  have hzero : ∀ i, ∫ y in {y : ℂ × ℝ | 0 < y.2}, fderiv ℝ (G i) y (tangentBasis i) = 0 := by
    intro i
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_]
    · exact integral_fderiv_eq_zero (hG i).1 (hG i).2 _
    · have hyK : y ∉ K := fun h => hy (hKU h)
      rw [fderiv_eq_zero_of_notMem hK.isClosed
        (fun z hz => by simp [G, hΦ0 z hz, frameAd, frobInner]) hyK]
      simp
  have hR : IntegrableOn (fun y => (∑ i, frobInner (a y i) (frameField Φ y i)) / y.2 ^ 3)
      {y | 0 < y.2} := by
    refine IntegrableOn.of_forall_sdiff_eq_zero ?_ hU.measurableSet (t := {y | 0 < y.2})
      (s := K) (fun y hy => ?_)
    · refine ContinuousOn.integrableOn_compact hK ?_
      have hfd := hΦ.continuous_fderiv one_ne_zero
      have hac := ha.continuousOn.mono hKU
      refine ContinuousOn.div (continuousOn_finsetSum _ fun i _ => ?_) (by fun_prop) fun y hy =>
        pow_ne_zero 3 (ne_of_gt (show (0 : ℝ) < y.2 from hKU hy))
      have hai : ∀ l, ContinuousOn (fun y => a y i l) K := fun l => by
        exact continuousOn_pi.1 (continuousOn_pi.1 hac i) l
      have hw : ∀ l, Continuous fun y : ℂ × ℝ => fderiv ℝ Φ y (y.2 • tangentBasis i) l := fun l =>
        (continuous_apply l).comp (hfd.clm_apply (by fun_prop))
      have hne : ∀ y ∈ K, (y.2 : ℂ) ≠ 0 := fun y hy =>
        Complex.ofReal_ne_zero.2 (ne_of_gt (show (0 : ℝ) < y.2 from hKU hy))
      simp only [frobInner, frameField, frameTriple, frameForm, frameAd, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      have h0 := hai 0
      have h1 := hai 1
      have h2 := hai 2
      have w0 := (hw 0).continuousOn (s := K)
      have w1 := (hw 1).continuousOn (s := K)
      have w2 := (hw 2).continuousOn (s := K)
      fun_prop (disch := assumption)
    · have hyK : y ∉ K := hy.2
      have : fderiv ℝ Φ y = 0 := fderiv_eq_zero_of_notMem hK.isClosed hΦ0 hyK
      simp [frameField, frameTriple, frameForm, frameAd, this, frobInner]
  rw [setIntegral_congr_fun hU.measurableSet hpt,
    integral_sub hR (integrable_finsetSum _ fun i _ => hint i),
    integral_finsetSum _ fun i _ => hint i, Finset.sum_eq_zero fun i _ => hzero i, sub_zero]

end SpineCalculus.InfinitesimalRigidity

end
