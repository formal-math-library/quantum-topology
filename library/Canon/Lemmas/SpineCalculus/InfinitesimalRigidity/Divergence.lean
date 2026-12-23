/-
The divergence inequality for the differential of a map into traceless matrices.
-/
import Canon.Lemmas.SpineCalculus.InfinitesimalRigidity.Covariance
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Closedness and the divergence of the flux

The differential of a map into traceless matrices, read in the triangular frame, satisfies the
equations of a closed form, and the divergence of its flux is bounded below by its squared norm.

## Main results

* `SpineCalculus.InfinitesimalRigidity.isClosedJet_frameField`
* `SpineCalculus.InfinitesimalRigidity.normSq_le_div_flux`
-/

noncomputable section

open Filter Topology

namespace SpineCalculus.InfinitesimalRigidity

/-- The scaled derivatives `t ∂ᵢ aⱼ` of a field of triples. -/
def scaledDeriv (a : ℂ × ℝ → Fin 3 → Fin 3 → ℂ) (y : ℂ × ℝ) : Fin 3 → Fin 3 → Fin 3 → ℂ :=
  fun i j => y.2 • fderiv ℝ (fun y' => a y' j) y (tangentBasis i)

/-- The differential of a map, read in the frame. -/
def frameField (f : ℂ × ℝ → Fin 3 → ℂ) (y : ℂ × ℝ) : Fin 3 → Fin 3 → ℂ :=
  frameTriple y (fderiv ℝ f y)

/-- The components of a one-form in the frame at a point, in coordinates. -/
theorem frameTriple_eq (y : ℂ × ℝ) (A : ℂ × ℝ →L[ℝ] Fin 3 → ℂ) (hy : y.2 ≠ 0) (j : Fin 3) :
    frameTriple y A j = ![A (tangentBasis j) 0 + 2 * y.1 * A (tangentBasis j) 1 -
        y.1 ^ 2 * A (tangentBasis j) 2,
      (y.2 : ℂ) * A (tangentBasis j) 1 - (y.2 : ℂ) * y.1 * A (tangentBasis j) 2,
      (y.2 : ℂ) ^ 2 * A (tangentBasis j) 2] := by
  have : (y.2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy
  ext i
  fin_cases i <;> simp [frameTriple, frameForm, frameAd, Complex.real_smul] <;> field_simp

/-- The differential of a map of class two, read in the frame, is a closed jet. -/
theorem isClosedJet_frameField {f : ℂ × ℝ → Fin 3 → ℂ} {y : ℂ × ℝ} (hy : 0 < y.2)
    (hf : ContDiffAt ℝ 2 f y) : IsClosedJet (frameField f y) (scaledDeriv (frameField f) y) := by
  set W := fderiv ℝ f with hW
  have hWd : DifferentiableAt ℝ W y :=
    (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hsymm : ∀ v w, fderiv ℝ W y v w = fderiv ℝ W y w v :=
    hf.isSymmSndFDerivAt (by simp)
  have hdiff : ∀ j, DifferentiableAt ℝ (fun y' => frameField f y' j) y := by
    intro j
    have hev : (fun y' => frameField f y' j) =ᶠ[𝓝 y] fun y' =>
        ![W y' (tangentBasis j) 0 + 2 * y'.1 * W y' (tangentBasis j) 1 -
            y'.1 ^ 2 * W y' (tangentBasis j) 2,
          (y'.2 : ℂ) * W y' (tangentBasis j) 1 - (y'.2 : ℂ) * y'.1 * W y' (tangentBasis j) 2,
          (y'.2 : ℂ) ^ 2 * W y' (tangentBasis j) 2] := by
      filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hy] with y' hy'
      exact frameTriple_eq y' _ (ne_of_gt hy') j
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
    have hw : ∀ i, DifferentiableAt ℝ (fun y' => W y' (tangentBasis j) i) y := fun i =>
      ((differentiableAt_pi.1 (hWd.clm_apply (differentiableAt_const _))) i)
    have ht : DifferentiableAt ℝ (fun y' : ℂ × ℝ => (y'.2 : ℂ)) y :=
      Complex.ofRealCLM.differentiableAt.comp y differentiableAt_snd
    refine differentiableAt_pi.2 fun i => ?_
    fin_cases i
    · exact ((hw 0).add (((differentiableAt_const _).mul differentiableAt_fst).mul (hw 1))).sub
        ((differentiableAt_fst.pow 2).mul (hw 2))
    · exact (ht.mul (hw 1)).sub ((ht.mul differentiableAt_fst).mul (hw 2))
    · exact (ht.pow 2).mul (hw 2)
  have key : ∀ i j, scaledDeriv (frameField f) y i j =
      (y.2 : ℂ) • ![fderiv ℝ W y (tangentBasis i) (tangentBasis j) 0 +
          2 * y.1 * fderiv ℝ W y (tangentBasis i) (tangentBasis j) 1 -
          y.1 ^ 2 * fderiv ℝ W y (tangentBasis i) (tangentBasis j) 2 +
          2 * (tangentBasis i).1 * (W y (tangentBasis j) 1 - y.1 * W y (tangentBasis j) 2),
        (y.2 : ℂ) * fderiv ℝ W y (tangentBasis i) (tangentBasis j) 1 -
          (y.2 : ℂ) * y.1 * fderiv ℝ W y (tangentBasis i) (tangentBasis j) 2 +
          ((tangentBasis i).2 : ℂ) * (W y (tangentBasis j) 1 - y.1 * W y (tangentBasis j) 2) -
          (y.2 : ℂ) * (tangentBasis i).1 * W y (tangentBasis j) 2,
        (y.2 : ℂ) ^ 2 * fderiv ℝ W y (tangentBasis i) (tangentBasis j) 2 +
          2 * (y.2 : ℂ) * ((tangentBasis i).2 : ℂ) * W y (tangentBasis j) 2] := by
    intro i j
    set e := tangentBasis i with he
    set c : ℝ → ℂ × ℝ := fun s => y + s • e with hc
    have hc0 : c 0 = y := by simp [hc]
    have hc' : HasDerivAt c e 0 := by
      simpa [hc] using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add y
    have h1 : HasDerivAt (fun s => (c s).1) e.1 0 :=
      (ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc'
    have h2 : HasDerivAt (fun s => ((c s).2 : ℂ)) (e.2 : ℂ) 0 :=
      ((ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc').ofReal_comp
    have hw : ∀ l, HasDerivAt (fun s => W (c s) (tangentBasis j) l)
        (fderiv ℝ W y e (tangentBasis j) l) 0 := fun l => by
      have hd : HasDerivAt (fun s => W (c s)) (fderiv ℝ W y e) 0 :=
        hWd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hc' hc0.symm
      have := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ) l).comp
        (ContinuousLinearMap.apply ℝ (Fin 3 → ℂ) (tangentBasis j))).hasFDerivAt.comp_hasDerivAt
          (0 : ℝ) hd
      simpa [Function.comp_def] using this
    have hev : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < (c s).2 := by
      have : Tendsto (fun s => (c s).2) (𝓝 (0 : ℝ)) (𝓝 y.2) := by
        have := ((continuous_snd.comp (continuous_const.add
          (continuous_id.smul continuous_const))) : Continuous fun s => (c s).2).tendsto 0
        simpa [hc, Function.comp_def] using this
      exact this.eventually (lt_mem_nhds hy)
    have hleft : HasDerivAt (fun s => frameField f (c s) j)
        (fderiv ℝ (fun y' => frameField f y' j) y e) 0 :=
      (hdiff j).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hc' hc0.symm
    refine funext fun l => ?_
    have hl : HasDerivAt (fun s => frameField f (c s) j l)
        (fderiv ℝ (fun y' => frameField f y' j) y e l) 0 := hasDerivAt_pi.1 hleft l
    simp only [scaledDeriv, Pi.smul_apply, Complex.real_smul, smul_eq_mul, ← he]
    refine congrArg _ (hl.unique (HasDerivAt.congr_of_eventuallyEq ?_
      (hev.mono fun s hs => congrFun (frameTriple_eq (c s) _ (ne_of_gt hs) j) l)))
    fin_cases l
    · refine (((hw 0).add ((h1.const_mul 2).mul (hw 1))).sub ((h1.pow 2).mul (hw 2))).congr_deriv ?_
      simp [hc0]
      ring
    · refine ((h2.mul (hw 1)).sub ((h2.mul h1).mul (hw 2))).congr_deriv ?_
      simp [hc0]
      ring
    · refine ((h2.pow 2).mul (hw 2)).congr_deriv ?_
      simp [hc0]
      ring
  simp only [IsClosedJet, key, frameField, frameTriple_eq y _ hy.ne', ← hW,
    (bracket_frameGen _).1, (bracket_frameGen _).2.1, (bracket_frameGen _).2.2,
    hsymm (tangentBasis 1) (tangentBasis 0), hsymm (tangentBasis 2) (tangentBasis 0),
    hsymm (tangentBasis 2) (tangentBasis 1)]
  refine ⟨?_, ?_, ?_⟩ <;> ext l <;> fin_cases l <;> simp [tangentBasis] <;> ring

/-- The component of the flux field of a triple in a direction, divided by `t²`. -/
def fluxField (a : ℂ × ℝ → Fin 3 → Fin 3 → ℂ) (i : Fin 3) (y : ℂ × ℝ) : ℝ :=
  flux (a y) (a y) i / y.2 ^ 2

/-- The Euclidean divergence of the flux field of a closed jet is bounded below. -/
theorem normSq_le_div_flux {a : ℂ × ℝ → Fin 3 → Fin 3 → ℂ} {y : ℂ × ℝ} (hy : 0 < y.2)
    (ha : DifferentiableAt ℝ a y) (hcl : IsClosedJet (a y) (scaledDeriv a y)) :
    ((∑ j, frobInner (a y j) (a y j)) -
        frobInner (codiff (a y) (scaledDeriv a y)) (symTrace (a y))) / y.2 ^ 3 ≤
      ∑ i, fderiv ℝ (fluxField a i) y (tangentBasis i) := by
  have haj : ∀ j, DifferentiableAt ℝ (fun y' => a y' j) y := differentiableAt_pi.1 ha
  have hflux : ∀ i, fderiv ℝ (fluxField a i) y (tangentBasis i) =
      (flux (scaledDeriv a y i) (a y) i + flux (a y) (scaledDeriv a y i) i) / y.2 ^ 3 -
        2 * (tangentBasis i).2 * flux (a y) (a y) i / y.2 ^ 3 := by
    intro i
    set e := tangentBasis i with he
    set c : ℝ → ℂ × ℝ := fun s => y + s • e with hc
    have hc0 : c 0 = y := by simp [hc]
    have hc' : HasDerivAt c e 0 := by
      simpa [hc] using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add y
    have h2 : HasDerivAt (fun s => (c s).2) e.2 0 :=
      (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc'
    have hent : ∀ j l, HasDerivAt (fun s => a (c s) j l)
        (fderiv ℝ (fun y' => a y' j) y e l) 0 := fun j l =>
      hasDerivAt_pi.1 ((haj j).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hc' hc0.symm) l
    set Dv : Fin 3 → Fin 3 → ℂ := fun j => fderiv ℝ (fun y' => a y' j) y e
    have hin : ∀ {u v : ℝ → Fin 3 → ℂ} {u' v' : Fin 3 → ℂ},
        (∀ l, HasDerivAt (fun s => u s l) (u' l) 0) → (∀ l, HasDerivAt (fun s => v s l) (v' l) 0) →
        HasDerivAt (fun s => frobInner (u s) (v s))
          (frobInner u' (v 0) + frobInner (u 0) v') 0 := by
      intro u v u' v' hu hv
      have hm : ∀ l, HasDerivAt (fun s => ((starRingEnd ℂ) (u s l) * v s l).re)
          (((starRingEnd ℂ) (u' l) * v 0 l).re + ((starRingEnd ℂ) (u 0 l) * v' l).re) 0 :=
        fun l => by
        have h := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
          (hu l)).mul (hv l)
        have h' := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
        simpa [Function.comp_def] using h'
      refine (((hm 0).fun_add ((hm 1).const_mul 2)).fun_add (hm 2)).congr_deriv ?_
      simp only [frobInner]
      ring
    have hsym : ∀ (v : ℂ × ℝ) j l, HasDerivAt (fun s => symAct v (a (c s) j) l)
        (symAct v (Dv j) l) 0 := by
      intro v j l
      have hd := (LinearMap.toContinuousLinearMap (symActL v)).hasFDerivAt.comp_hasDerivAt
        (0 : ℝ) (hasDerivAt_pi.2 (hent j))
      exact hasDerivAt_pi.1 hd l
    have htr : ∀ l, HasDerivAt (fun s => symTrace (a (c s)) l) (symTrace Dv l) 0 := fun l => by
      simp only [symTrace, Finset.sum_apply]
      exact HasDerivAt.fun_sum fun j _ => hsym _ j l
    have hfl : HasDerivAt (fun s => flux (a (c s)) (a (c s)) i)
        (flux Dv (a y) i + flux (a y) Dv i) 0 := by
      refine ((hin (hent i) htr).sub ((HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
        hin (hsym (tangentBasis i) j) (hent j)).const_mul (1 / 2))).congr_deriv ?_
      simp only [hc0, flux, fluxForm, Finset.sum_add_distrib]
      ring
    have hsd : scaledDeriv a y i = fun j => y.2 • Dv j := rfl
    have hlin : flux (scaledDeriv a y i) (a y) i + flux (a y) (scaledDeriv a y i) i =
        y.2 * (flux Dv (a y) i + flux (a y) Dv i) := by
      have e1 : symTrace (scaledDeriv a y i) = y.2 • symTrace Dv := by
        simp only [symTrace, hsd, (symAct_smul _ _ _).2, Finset.smul_sum]
      simp only [flux, fluxForm, e1]
      simp only [hsd, (symAct_smul _ _ _).2, frobInner_smul_left, frobInner_smul_right,
        ← Finset.mul_sum]
      ring
    have hdiffF : DifferentiableAt ℝ (fluxField a i) y := by
      have he' : ∀ j l, DifferentiableAt ℝ (fun y' => a y' j l) y := fun j =>
        differentiableAt_pi.1 (haj j)
      have hpow : DifferentiableAt ℝ (fun y' : ℂ × ℝ => y'.2 ^ 2) y := differentiableAt_snd.pow 2
      show DifferentiableAt ℝ (fun y' => flux (a y') (a y') i * (y'.2 ^ 2)⁻¹) y
      refine DifferentiableAt.fun_mul ?_ (hpow.fun_inv (pow_ne_zero 2 hy.ne'))
      have hfb : ∀ {u v : ℂ × ℝ → Fin 3 → ℂ}, DifferentiableAt ℝ u y → DifferentiableAt ℝ v y →
          DifferentiableAt ℝ (fun y' => frobInner (u y') (v y')) y := by
        intro u v hu hv
        have hm : ∀ l, DifferentiableAt ℝ
            (fun y' => ((starRingEnd ℂ) (u y' l) * v y' l).re) y := fun l =>
          Complex.reCLM.differentiableAt.comp y
            ((Complex.conjCLE.differentiableAt.comp y (differentiableAt_pi.1 hu l)).mul
              (differentiableAt_pi.1 hv l))
        exact ((hm 0).add ((hm 1).const_mul 2)).add (hm 2)
      have hsa : ∀ (v : ℂ × ℝ) j, DifferentiableAt ℝ (fun y' => symAct v (a y' j)) y :=
        fun v j => (LinearMap.toContinuousLinearMap (symActL v)).differentiableAt.comp y (haj j)
      exact (hfb (haj i) (DifferentiableAt.fun_sum fun j _ => hsa _ j)).sub
        ((DifferentiableAt.fun_sum (u := Finset.univ) fun j _ => hfb (hsa _ j) (haj j)).const_mul _)
    have hq := hfl.div (h2.pow 2) (by simp [hc0, hy.ne'])
    have := (hdiffF.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hc' hc0.symm).unique hq
    rw [this, hlin]
    simp [hc0]
    field_simp
  have hP := normSq_le_fluxDivergence hcl
  rw [Finset.sum_congr rfl fun i _ => hflux i]
  have hsum : ∑ i, ((flux (scaledDeriv a y i) (a y) i + flux (a y) (scaledDeriv a y i) i) /
      y.2 ^ 3 - 2 * (tangentBasis i).2 * flux (a y) (a y) i / y.2 ^ 3) =
        fluxDivergence (a y) (scaledDeriv a y) / y.2 ^ 3 := by
    simp [fluxDivergence, Fin.sum_univ_three, tangentBasis]
    ring
  rw [hsum]
  exact div_le_div_of_nonneg_right (by linarith) (pow_nonneg hy.le 3)

end SpineCalculus.InfinitesimalRigidity

end
