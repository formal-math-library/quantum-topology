/-
Moser's vector field between two symplectic forms.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Forms.PoincarePrimitive
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Moser's argument

Let `ω` be a family of closed two-forms on the fibres of a product, `ω₀` a constant symplectic
form and `α` a fibrewise primitive of `ω - ω₀`. Moser's field is the fibre vector `v` with
`(ω₀ + t (ω - ω₀)) (v, ·) = - α`. Along an integral curve of it, with the solution `A` of the
variational equation, the value of `ω₀ + t (ω - ω₀)` on `A u`, `A w` does not depend on `t`. So
the time-one flow pulls `ω` back to `ω₀`.

## Main definitions

* `FarTopology.SkeinFloer.moserForm`
* `FarTopology.SkeinFloer.moserField`

## Main results

* `FarTopology.SkeinFloer.moserForm_moserField`
* `FarTopology.SkeinFloer.analyticAt_moserField`
* `FarTopology.SkeinFloer.fderiv_moserField_eq_zero`
* `FarTopology.SkeinFloer.moser_pullback_eq`
-/

open Set Filter Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FarTopology.SkeinFloer

variable {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] [NormedAddCommGroup F]
  [NormedSpace ℂ F]

/-- The linear interpolation from `ω₀` to `ω`. -/
def moserForm (ω₀ : F →L[ℂ] F →L[ℂ] ℂ) (ω : P × F → F →L[ℂ] F →L[ℂ] ℂ) (q : ℂ × (P × F)) :
    F →L[ℂ] F →L[ℂ] ℂ :=
  ω₀ + q.1 • (ω q.2 - ω₀)

/-- Moser's vector field, for the identification `J` of the fibre with its dual by `ω₀`. -/
def moserField (J : F ≃L[ℂ] (F →L[ℂ] ℂ)) (ω : P × F → F →L[ℂ] F →L[ℂ] ℂ)
    (α : P × F → F →L[ℂ] ℂ) (q : ℂ × (P × F)) : F :=
  -(Ring.inverse ((J.symm : (F →L[ℂ] ℂ) →L[ℂ] F).comp (moserForm J ω q)) (J.symm (α q.2)))

variable {J : F ≃L[ℂ] (F →L[ℂ] ℂ)} {ω : P × F → F →L[ℂ] F →L[ℂ] ℂ}
  {α : P × F → F →L[ℂ] ℂ}

omit [NormedAddCommGroup P] [NormedSpace ℂ P] in
/-- The defining equation of Moser's field, where the interpolated form is nondegenerate. -/
theorem moserForm_moserField {q : ℂ × (P × F)}
    (hq : IsUnit ((J.symm : (F →L[ℂ] ℂ) →L[ℂ] F).comp (moserForm J ω q))) :
    moserForm J ω q (moserField J ω α q) = -α q.2 := by
  set M := (J.symm : (F →L[ℂ] ℂ) →L[ℂ] F).comp (moserForm J ω q) with hM
  have h := congrArg (fun f : F →L[ℂ] F => f (J.symm (α q.2))) (Ring.mul_inverse_cancel M hq)
  have h' : J.symm (moserForm J ω q (Ring.inverse M (J.symm (α q.2)))) = J.symm (α q.2) := h
  rw [moserField, map_neg, J.symm.injective h']

omit [NormedAddCommGroup P] [NormedSpace ℂ P] in
/-- Where `α` vanishes Moser's field vanishes. -/
theorem moserField_eq_zero {q : ℂ × (P × F)} (hq : α q.2 = 0) : moserField J ω α q = 0 := by
  simp [moserField, hq]

omit [NormedAddCommGroup P] [NormedSpace ℂ P] in
/-- Where `ω = ω₀` the interpolated form is `ω₀`, hence nondegenerate. -/
theorem isUnit_moserForm_of_eq {q : ℂ × (P × F)} (hq : ω q.2 = J) :
    IsUnit ((J.symm : (F →L[ℂ] ℂ) →L[ℂ] F).comp (moserForm J ω q)) := by
  have h : (J.symm : (F →L[ℂ] ℂ) →L[ℂ] F).comp (moserForm J ω q) = 1 := by
    ext z
    simp [moserForm, hq]
  rw [h]
  exact isUnit_one

variable [FiniteDimensional ℂ F]

/-- Moser's field is analytic where the interpolated form is nondegenerate. -/
theorem analyticAt_moserField {q : ℂ × (P × F)}
    (hq : IsUnit ((J.symm : (F →L[ℂ] ℂ) →L[ℂ] F).comp (moserForm J ω q)))
    (hω : AnalyticAt ℂ ω q.2) (hα : AnalyticAt ℂ α q.2) :
    AnalyticAt ℂ (moserField J ω α) q := by
  have := FiniteDimensional.complete ℂ F
  have hform : AnalyticAt ℂ (moserForm J ω) q :=
    analyticAt_const.add (analyticAt_fst.smul
      (((hω.comp (x := q) analyticAt_snd).sub analyticAt_const)))
  have hM : AnalyticAt ℂ (fun p => (J.symm : (F →L[ℂ] ℂ) →L[ℂ] F).comp (moserForm J ω p)) q :=
    ((ContinuousLinearMap.compL ℂ F (F →L[ℂ] ℂ) F (J.symm : (F →L[ℂ] ℂ) →L[ℂ] F)).analyticAt
      _).comp (x := q) hform
  obtain ⟨unit, hunit⟩ := hq
  have hinv : AnalyticAt ℂ
      (fun p => Ring.inverse ((J.symm : (F →L[ℂ] ℂ) →L[ℂ] F).comp (moserForm J ω p))) q :=
    AnalyticAt.comp (g := Ring.inverse) (hunit ▸ analyticAt_inverse (𝕜 := ℂ) unit) hM
  have hJα : AnalyticAt ℂ (fun p : ℂ × (P × F) => J.symm (α p.2)) q :=
    ((J.symm : (F →L[ℂ] ℂ) →L[ℂ] F).analyticAt _).comp (x := q) (hα.comp analyticAt_snd)
  exact (((ContinuousLinearMap.id ℂ (F →L[ℂ] F)).analyticAt_bilinear _).comp₂ hinv hJα).neg

/-- Where `α` vanishes to second order, so does Moser's field. -/
theorem fderiv_moserField_eq_zero {t : ℂ} {x : P × F} (hω : AnalyticAt ℂ ω x)
    (hα : AnalyticAt ℂ α x) (h0 : α x = 0) (hd : fderiv ℂ α x = 0) (hx : ω x = J) :
    fderiv ℂ (fun y => moserField J ω α (t, y)) x = 0 := by
  have := FiniteDimensional.complete ℂ F
  have hu := isUnit_moserForm_of_eq (J := J) (q := (t, x)) hx
  obtain ⟨unit, hunit⟩ := hu
  have hform : DifferentiableAt ℂ (fun y => (J.symm : (F →L[ℂ] ℂ) →L[ℂ] F).comp
      (moserForm J ω (t, y))) x :=
    (differentiableAt_const _).clm_comp
      ((differentiableAt_const _).add ((hω.differentiableAt.sub
        (differentiableAt_const _)).const_smul t))
  have hR : DifferentiableAt ℂ (fun y => Ring.inverse ((J.symm : (F →L[ℂ] ℂ) →L[ℂ] F).comp
      (moserForm J ω (t, y)))) x :=
    DifferentiableAt.comp (g := Ring.inverse) x
      (hunit ▸ (analyticAt_inverse (𝕜 := ℂ) unit).differentiableAt) hform
  have hJα : HasFDerivAt (fun y => J.symm (α y)) (0 : (P × F) →L[ℂ] F) x := by
    have h := ((J.symm : (F →L[ℂ] ℂ) →L[ℂ] F).hasFDerivAt (x := α x)).comp x
      hα.differentiableAt.hasFDerivAt
    rw [hd, ContinuousLinearMap.comp_zero] at h
    exact h
  have h := (hR.hasFDerivAt.clm_apply hJα).neg
  refine h.fderiv.trans ?_
  ext c <;> simp [h0]

/-- The derivative of a complex differentiable function along a real curve. -/
theorem hasDerivWithinAt_comp_of_complex {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    [NormedAddCommGroup H] [NormedSpace ℂ H] {f : G → H} {u : ℝ → G} {u' : G} {s : Set ℝ} {t : ℝ}
    (hf : DifferentiableAt ℂ f (u t)) (hu : HasDerivWithinAt u u' s t) :
    HasDerivWithinAt (fun r => f (u r)) (fderiv ℂ f (u t) u') s t :=
  (hf.hasFDerivAt.restrictScalars ℝ).comp_hasDerivWithinAt t hu

/-- The derivative of a complex linear map applied to a vector, both depending on a real
parameter. -/
theorem hasDerivWithinAt_clm_apply {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    [NormedAddCommGroup H] [NormedSpace ℂ H] {c : ℝ → G →L[ℂ] H} {c' : G →L[ℂ] H} {u : ℝ → G}
    {u' : G} {s : Set ℝ} {t : ℝ} (hc : HasDerivWithinAt c c' s t)
    (hu : HasDerivWithinAt u u' s t) :
    HasDerivWithinAt (fun r => c r (u r)) (c' (u t) + c t u') s t :=
  ((ContinuousLinearMap.restrictScalarsL ℂ G H ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
    hc).clm_apply hu

omit [FiniteDimensional ℂ F] in
/-- **Moser's identity.** Along an integral curve of a field solving Moser's equation, with the
solution of the variational equation, the interpolated form of two transported vectors is
constant; at time one it is the pull-back of `ω`. -/
theorem moser_pullback_eq {U : Set (P × F)} (hU : IsOpen U) (ω₀ : F →L[ℂ] F →L[ℂ] ℂ)
    (hω₀ : ∀ u w, ω₀ u w = -ω₀ w u) (hω : ∀ x ∈ U, DifferentiableAt ℂ ω x)
    (hskew : ∀ x ∈ U, ∀ u w, ω x u w = -ω x w u)
    (hclosed : ∀ x ∈ U, ∀ u v w : F,
      fderiv ℂ ω x (0, u) v w + fderiv ℂ ω x (0, v) w u + fderiv ℂ ω x (0, w) u v = 0)
    (hα : ∀ x ∈ U, DifferentiableAt ℂ α x)
    (hprim : ∀ x ∈ U, ∀ u w : F,
      fderiv ℂ α x (0, u) w - fderiv ℂ α x (0, w) u = ω x u w - ω₀ u w)
    {v : ℂ × (P × F) → F}
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ U, moserForm ω₀ ω ((t : ℂ), x) (v (t, x)) = -α x)
    (hvd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ U, DifferentiableAt ℂ (fun y => v ((t : ℂ), y)) x)
    {b : P} {z : ℝ → F} {A : ℝ → F →L[ℂ] F} (hzU : ∀ t ∈ Icc (0 : ℝ) 1, (b, z t) ∈ U)
    (hz : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt z (v ((t : ℂ), (b, z t))) (Icc 0 1) t)
    (hA : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c : F, HasDerivWithinAt (fun s => A s c)
      (fderiv ℂ (fun y => v ((t : ℂ), y)) (b, z t) (0, A t c)) (Icc 0 1) t)
    (hA0 : A 0 = ContinuousLinearMap.id ℂ F) (u w : F) :
    ω (b, z 1) (A 1 u) (A 1 w) = ω₀ u w := by
  let φ : ℝ → ℂ := fun t => moserForm ω₀ ω ((t : ℂ), (b, z t)) (A t u) (A t w)
  suffices hconst : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt φ 0 (Icc 0 1) t by
    have h := constant_of_has_deriv_right_zero (f := φ) (a := 0) (b := 1)
      (fun t ht => (hconst t ht).continuousWithinAt) (fun t ht =>
        (hconst t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
      1 (right_mem_Icc.2 zero_le_one)
    simpa [φ, moserForm, hA0] using h
  intro t ht
  set x : P × F := (b, z t) with hx
  have hxU : x ∈ U := hzU t ht
  -- the derivative of the interpolated form along the curve
  have hzb : HasDerivWithinAt (fun s => (b, z s)) ((0 : P), v ((t : ℂ), x)) (Icc 0 1) t :=
    (hasDerivWithinAt_const t _ b).prodMk (hz t ht)
  have hωt : HasDerivWithinAt (fun s => ω (b, z s)) (fderiv ℂ ω x (0, v ((t : ℂ), x)))
      (Icc 0 1) t :=
    hasDerivWithinAt_comp_of_complex (f := ω) (hω x hxU) hzb
  have hform : HasDerivWithinAt (fun s : ℝ => moserForm ω₀ ω ((s : ℂ), (b, z s)))
      ((1 : ℂ) • (ω x - ω₀) + (t : ℂ) • fderiv ℂ ω x (0, v ((t : ℂ), x))) (Icc 0 1) t := by
    refine (((hasDerivAt_id t).ofReal_comp.hasDerivWithinAt.smul (hωt.sub_const ω₀)).const_add
      ω₀).congr_deriv ?_
    simp [hx, add_comm]
  set L : F →L[ℂ] F := (fderiv ℂ (fun y => v ((t : ℂ), y)) x).comp
    (ContinuousLinearMap.inr ℂ P F) with hL
  have happ : ∀ c : F, HasDerivWithinAt (fun s => A s c) (L (A t c)) (Icc 0 1) t :=
    hA t ht
  have hev := hasDerivWithinAt_clm_apply (hasDerivWithinAt_clm_apply hform (happ u)) (happ w)
  refine hev.congr_deriv ?_
  -- differentiate the equation of the field in the point
  have heq : ∀ c d : F, (t : ℂ) * fderiv ℂ ω x (0, c) (v ((t : ℂ), x)) d +
      moserForm ω₀ ω ((t : ℂ), x) (L c) d = -fderiv ℂ α x (0, c) d := by
    intro c d
    have e1 : HasFDerivAt (fun y => moserForm ω₀ ω ((t : ℂ), y) (v ((t : ℂ), y)))
        ((moserForm ω₀ ω ((t : ℂ), x)).comp (fderiv ℂ (fun y => v ((t : ℂ), y)) x) +
          ((t : ℂ) • fderiv ℂ ω x).flip (v ((t : ℂ), x))) x := by
      have h1 : HasFDerivAt (fun y => moserForm ω₀ ω ((t : ℂ), y)) ((t : ℂ) • fderiv ℂ ω x) x :=
        (((hω x hxU).hasFDerivAt.sub_const ω₀).const_smul (t : ℂ)).const_add ω₀
      exact h1.clm_apply (hvd t ht x hxU).hasFDerivAt
    have e2 : HasFDerivAt (fun y => moserForm ω₀ ω ((t : ℂ), y) (v ((t : ℂ), y)))
        (-fderiv ℂ α x) x :=
      (hα x hxU).hasFDerivAt.neg.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hU.mem_nhds hxU) fun y hy => hv t ht y hy)
    have e := congrArg (fun M : (P × F) →L[ℂ] F →L[ℂ] ℂ => M (0, c) d) (e1.unique e2)
    simpa [hL, add_comm] using e
  have hsk : ∀ c d : F, moserForm ω₀ ω ((t : ℂ), x) c d =
      -moserForm ω₀ ω ((t : ℂ), x) d c := by
    intro c d
    simp only [moserForm, _root_.add_apply, _root_.smul_apply, _root_.sub_apply, smul_eq_mul,
      hω₀ c d, hskew x hxU c d]
    ring
  have hdsk : ∀ b' : P × F, ∀ c d : F, fderiv ℂ ω x b' c d = -fderiv ℂ ω x b' d c := by
    intro b' c d
    have e1 := ((hω x hxU).hasFDerivAt.clm_apply (hasFDerivAt_const c x)).clm_apply
      (hasFDerivAt_const d x)
    have e2 := (((hω x hxU).hasFDerivAt.clm_apply (hasFDerivAt_const d x)).clm_apply
      (hasFDerivAt_const c x)).neg
    have e := congrArg (fun M : (P × F) →L[ℂ] ℂ => M b') (e1.unique (e2.congr_of_eventuallyEq
      (Filter.eventually_of_mem (hU.mem_nhds hxU) fun y hy => hskew y hy c d)))
    simpa using e
  simp only [_root_.add_apply, _root_.smul_apply, _root_.sub_apply, smul_eq_mul, one_mul]
  rw [hsk (A t u) (L (A t w))]
  linear_combination heq (A t u) (A t w) - heq (A t w) (A t u) - hprim x hxU (A t u) (A t w) +
    (t : ℂ) * hclosed x hxU (v ((t : ℂ), x)) (A t u) (A t w) -
    (t : ℂ) * hdsk (0, A t u) (A t w) (v ((t : ℂ), x))

end FarTopology.SkeinFloer
