import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopyExtension
import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.ExteriorChart

/-!
# Curves beside the round circle, in the coordinates of its exterior

A curve off the round circle is given by its angle about the circle and its point of the disc.
The point may pass the centre of the disc, except at the angle zero, which is infinity. Families of
such systems of curves are followed by ambient isotopies that carry the circle onto itself.

## Main definitions

* `Canon.chartPoint`, `Canon.chartCurve`: the points, the curves;
* `Canon.IsChartSystem`: disjoint embedded curves;
* `Canon.ChartIsotopic`: related by an ambient isotopy keeping the circle as a set.

## Main results

* `Canon.toSphereThree_chartPoint`;
* `Canon.chartIsotopic_of_family`.
-/

noncomputable section

open Set Function Complex
open scoped ContDiff Real

namespace Canon

/-- The point with angle `π φ` about the round circle over the point `w` of the disc. -/
def chartPoint (p : ℝ × ℂ) : EuclideanSpace ℝ (Fin 3) :=
  exteriorChart (Circle.exp (π * p.1), p.2)

/-- The points of the disc and the angles that are not at infinity. -/
def axisDomain : Set (ℝ × ℂ) :=
  {p | ‖p.2‖ < 1 ∧ (p.2 = 0 → Circle.exp (π * p.1) ≠ 1)}

variable {p q : ℝ × ℂ}

theorem one_sub_fibreHeight_mul_cos_pos (hp : p ∈ axisDomain) :
    0 < 1 - fibreHeight p.2 * Real.cos (π * p.1) := by
  have h1 := Real.cos_le_one (π * p.1)
  rcases eq_or_ne p.2 0 with h | h
  · have hne := hp.2 h
    have : Real.cos (π * p.1) ≠ 1 := fun hc => hne (Circle.ext (by
      rw [Circle.coe_exp, Circle.coe_one]
      have hs : Real.sin (π * p.1) = 0 := by
        nlinarith [Real.sin_sq_add_cos_sq (π * p.1)]
      apply Complex.ext <;>
        simp only [exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, hc, hs, one_re, one_im]))
    simp [fibreHeight, h, lt_of_le_of_ne h1 this]
  · nlinarith [fibreHeight_lt_one h hp.1, fibreHeight_nonneg p.2]

theorem chartPoint_apply (p : ℝ × ℂ) :
    chartPoint p = (1 - fibreHeight p.2 * Real.cos (π * p.1))⁻¹ •
      !₂[p.2.re, p.2.im, -(fibreHeight p.2 * Real.sin (π * p.1))] := by
  simp only [chartPoint, exteriorChart, Circle.coe_exp, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]

theorem sqLength_chartPoint (hp : p ∈ axisDomain) :
    sqLength (chartPoint p) + 1 = 2 / (1 - fibreHeight p.2 * Real.cos (π * p.1)) := by
  have hd := (one_sub_fibreHeight_mul_cos_pos hp).ne'
  have hs := sq_fibreHeight hp.1
  have hz := Real.sin_sq_add_cos_sq (π * p.1)
  have hn : ‖p.2‖ ^ 2 = p.2.re ^ 2 + p.2.im ^ 2 := by rw [Complex.sq_norm, normSq_apply]; ring
  simp only [sqLength, chartPoint_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val]
  field_simp
  linear_combination (fibreHeight p.2) ^ 2 * hz + hs - hn

/-- In the sphere a point has the point of the disc for the first coordinate and the angle, turned
by a quarter, at the height of that point for the second. -/
theorem toSphereThree_chartPoint (hp : p ∈ axisDomain) :
    SphereThree.firstCoord (toSphereThree (chartPoint p)) = p.2 ∧
      SphereThree.secondCoord (toSphereThree (chartPoint p)) =
        (fibreHeight p.2 : ℂ) * (I * Circle.exp (π * p.1)) := by
  have hd := (one_sub_fibreHeight_mul_cos_pos hp).ne'
  have hl := sqLength_chartPoint hp
  refine ⟨?_, ?_⟩ <;> apply Complex.ext <;>
    simp only [SphereThree.firstCoord, SphereThree.secondCoord, toSphereThree, SphereThree.mk',
      hl, Matrix.cons_val, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, Circle.coe_exp,
      exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
  · simp only [chartPoint_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val]; field_simp
  · simp only [chartPoint_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val]; field_simp
  · simp only [chartPoint_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val]; field_simp; ring
  · rw [show sqLength (chartPoint p) =
      2 / (1 - fibreHeight p.2 * Real.cos (π * p.1)) - 1 by linarith]
    field_simp
    ring

/-- Equal points have equal points of the disc and equal angles. -/
theorem eq_of_chartPoint_eq (hp : p ∈ axisDomain) (hq : q ∈ axisDomain)
    (h : chartPoint p = chartPoint q) :
    p.2 = q.2 ∧ Circle.exp (π * p.1) = Circle.exp (π * q.1) := by
  obtain ⟨a1, a2⟩ := toSphereThree_chartPoint hp
  obtain ⟨b1, b2⟩ := toSphereThree_chartPoint hq
  rw [h, b1] at a1
  rw [h, b2, ← a1] at a2
  exact ⟨a1.symm, (Circle.ext (mul_left_cancel₀ I_ne_zero
    (mul_left_cancel₀ (ofReal_ne_zero.2 (fibreHeight_pos hq.1).ne') a2))).symm⟩

/-- The points are smooth in their coordinates. -/
theorem contDiffAt_chartPoint (hp : p ∈ axisDomain) : ContDiffAt ℝ ∞ chartPoint p := by
  have e : chartPoint = fun p : ℝ × ℂ => (1 - fibreHeight p.2 * Real.cos (π * p.1))⁻¹ •
      !₂[p.2.re, p.2.im, -(fibreHeight p.2 * Real.sin (π * p.1))] := funext chartPoint_apply
  rw [e]
  have hh : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => fibreHeight p.2) p :=
    (contDiffAt_const.sub (contDiffAt_snd.norm_sq ℝ)).sqrt
      (by have := hp.1; nlinarith [norm_nonneg p.2])
  have ha : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => π * p.1) p := contDiffAt_const.mul contDiffAt_fst
  refine ((contDiffAt_const.sub (hh.mul ha.cos)).inv
    (one_sub_fibreHeight_mul_cos_pos hp).ne').smul (contDiffAt_piLp' 2 fun i => ?_)
  fin_cases i <;> simp
  · exact reCLM.contDiff.contDiffAt.comp _ contDiffAt_snd
  · exact imCLM.contDiff.contDiffAt.comp _ contDiffAt_snd
  · exact (hh.mul ha.sin).neg

/-- The curve with the given coordinates. -/
def chartCurve (P : ℝ → ℝ × ℂ) : ℝ → EuclideanSpace ℝ (Fin 3) := chartPoint ∘ P

/-- The derivative of the curve vanishes only where that of the coordinates does. -/
theorem deriv_chartCurve_ne_zero {P : ℝ → ℝ × ℂ} (hP : ContDiff ℝ ∞ P)
    (hd : ∀ t, P t ∈ axisDomain) {t : ℝ} (h : deriv P t ≠ 0) : deriv (chartCurve P) t ≠ 0 := by
  intro h0
  refine h ?_
  have hPd := (hP.differentiable (by simp) t).hasDerivAt
  have hC : HasDerivAt (chartCurve P) 0 t := h0 ▸
    (((contDiffAt_chartPoint (hd t)).differentiableAt (by simp)).comp t
      (hP.differentiable (by simp) t)).hasDerivAt
  have hF : ∀ {g : EuclideanSpace ℝ (Fin 3) → ℂ}, ContDiff ℝ ∞ g →
      HasDerivAt (fun u => g (chartCurve P u)) 0 t := fun hg => by
    simpa [Function.comp_def] using
      (hg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hC
  have hne : ∀ x : EuclideanSpace ℝ (Fin 3), x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + 1 ≠ 0 := fun x => by
    positivity
  have hco : ∀ a b : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ ∞ a → ContDiff ℝ ∞ b →
      ContDiff ℝ ∞ fun x => equivRealProdCLM.symm (a x / (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + 1),
        b x / (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + 1)) := fun a b ha hb =>
    equivRealProdCLM.symm.contDiff.comp ((ha.div (by fun_prop) hne).prodMk
      (hb.div (by fun_prop) hne))
  have h1 : HasDerivAt (fun u => (P u).2) 0 t := by
    refine (hF (hco (fun x => 2 * x 0) (fun x => 2 * x 1) (by fun_prop) (by fun_prop)))
      |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => ?_)
    show (P u).2 = equivRealProdCLM.symm _
    rw [← (toSphereThree_chartPoint (hd u)).1]
    apply Complex.ext <;>
      simp [chartCurve, SphereThree.firstCoord, toSphereThree, SphereThree.mk', sqLength]
  have h2 : HasDerivAt
      (fun u => (fibreHeight (P u).2 : ℂ) * (I * Circle.exp (π * (P u).1))) 0 t := by
    refine (hF (hco (fun x => 2 * x 2) (fun x => x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 - 1) (by fun_prop)
      (by fun_prop))) |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => ?_)
    show (fibreHeight (P u).2 : ℂ) * (I * Circle.exp (π * (P u).1)) = equivRealProdCLM.symm _
    rw [← (toSphereThree_chartPoint (hd u)).2]
    apply Complex.ext <;>
      simp [chartCurve, SphereThree.secondCoord, toSphereThree, SphereThree.mk', sqLength]
  have hw : (deriv P t).2 = 0 := ((ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt t
    hPd).unique h1
  refine Prod.ext ?_ hw
  have hh : HasDerivAt (fun u => (fibreHeight (P u).2 : ℂ)) 0 t := by
    have hn : DifferentiableAt ℝ (fun w : ℂ => fibreHeight w) (P t).2 :=
      ((contDiffAt_const.sub (contDiffAt_id.norm_sq ℝ)).sqrt (n := ∞)
        (by have := (hd t).1; simp only [id]; nlinarith [norm_nonneg (P t).2])).differentiableAt
          (by simp)
    have := (ofRealCLM.hasFDerivAt.comp _ hn.hasFDerivAt).comp_hasDerivAt t h1
    simpa [Function.comp_def] using this
  have hθ : HasDerivAt (fun u => π * (P u).1) (π * (deriv P t).1) t :=
    ((ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt t hPd).const_mul π
  have he : HasDerivAt (fun u => ((Circle.exp (π * (P u).1) : Circle) : ℂ))
      (Complex.exp ((π * (P t).1 : ℝ) * I) * ((π * (deriv P t).1 : ℝ) * I)) t := by
    simp only [Circle.coe_exp]
    exact ((hθ.ofReal_comp).mul_const I).cexp
  have h3 := (hh.mul (he.const_mul I)).unique h2
  simp only [zero_mul, zero_add, mul_eq_zero, ofReal_eq_zero, I_ne_zero, Complex.exp_ne_zero,
    (fibreHeight_pos (hd t).1).ne', false_or, or_false, Real.pi_ne_zero] at h3
  exact h3

variable {n : ℕ}

/-- Closed curves beside the circle, embedded and disjoint. -/
structure IsChartSystem (P : Fin n → ℝ → ℝ × ℂ) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (P i)
  periodic : ∀ i, Periodic (P i) 1
  mem : ∀ i t, P i t ∈ axisDomain
  deriv_ne_zero : ∀ i t, deriv (P i) t ≠ 0
  separated : ∀ i j s t, (P i s).2 = (P j t).2 →
    Circle.exp (π * (P i s).1) = Circle.exp (π * (P j t).1) → i = j ∧ ∃ k : ℤ, t = s + k

/-- The round circle. -/
def roundCircle (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.cos (2 * π * t), Real.sin (2 * π * t), 0]

theorem contDiff_roundCircle : ContDiff ℝ ∞ roundCircle := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [roundCircle] <;> fun_prop

theorem norm_firstCoord_roundCircle (t : ℝ) :
    ‖SphereThree.firstCoord (toSphereThree (roundCircle t))‖ = 1 := by
  have hl : sqLength (roundCircle t) + 1 = 2 := by
    simp only [sqLength, roundCircle, Matrix.cons_val]
    linear_combination Real.cos_sq_add_sin_sq (2 * π * t)
  have e : SphereThree.firstCoord (toSphereThree (roundCircle t)) =
      Complex.exp ((2 * π * t : ℝ) * I) := by
    apply Complex.ext <;>
      simp only [SphereThree.firstCoord, toSphereThree, SphereThree.mk', hl, Matrix.cons_val,
        exp_ofReal_mul_I_re, exp_ofReal_mul_I_im] <;>
      simp [roundCircle]
  rw [e, norm_exp_ofReal_mul_I]

/-- The system with the circle in front is a link. -/
theorem IsChartSystem.exists_link {P : Fin n → ℝ → ℝ × ℂ} (h : IsChartSystem P) :
    ∃ (L : Link) (e : Fin (n + 1) ≃ Fin L.numComponents),
      ∀ i, L.curve (e i) = Fin.cons (α := fun _ => ℝ → EuclideanSpace ℝ (Fin 3)) roundCircle
        (fun i => chartCurve (P i)) i := by
  have hne : ∀ i s t, roundCircle s ≠ chartCurve (P i) t := fun i s t e => by
    have h1 := norm_firstCoord_roundCircle s
    rw [e, chartCurve, comp_apply, (toSphereThree_chartPoint (h.mem i t)).1] at h1
    exact (h.mem i t).1.ne h1
  refine ⟨⟨n + 1, Fin.cons (α := fun _ => ℝ → EuclideanSpace ℝ (Fin 3)) roundCircle
    (fun i => chartCurve (P i)), fun i => ?_, fun i => ?_, fun i t => ?_, fun i j s t e => ?_⟩,
    Equiv.refl _, fun i => rfl⟩
  · cases i using Fin.cases with
    | zero => simpa using contDiff_roundCircle
    | succ i =>
      simp only [Fin.cons_succ]
      exact contDiff_iff_contDiffAt.2 fun t =>
        (contDiffAt_chartPoint (h.mem i t)).comp t (h.smooth i).contDiffAt
  · cases i using Fin.cases with
    | zero =>
      intro t
      simp [roundCircle, show 2 * π * (t + 1) = 2 * π * t + 2 * π by ring]
    | succ i => intro t; simp [chartCurve, h.periodic i t]
  · cases i using Fin.cases with
    | succ i =>
      simpa using deriv_chartCurve_ne_zero (h.smooth i) (h.mem i) (h.deriv_ne_zero i t)
    | zero =>
      simp only [Fin.cons_zero]
      intro e
      have hd := ((contDiff_roundCircle.differentiable (by simp)) t).hasDerivAt
      rw [e] at hd
      have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hd
      have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hd
      have hu : HasDerivAt (fun u : ℝ => 2 * π * u) (2 * π) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * π)
      have e0 := hu.cos.unique (h0.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun u => by simp [roundCircle]))
      have e1 := hu.sin.unique (h1.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun u => by simp [roundCircle]))
      simp only [map_zero, neg_mul, neg_eq_zero, mul_eq_zero, Real.pi_ne_zero, or_false,
        OfNat.ofNat_ne_zero] at e0 e1
      have := Real.sin_sq_add_cos_sq (2 * π * t)
      rw [e0, e1] at this
      norm_num at this
  · cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero =>
        refine ⟨rfl, ?_⟩
        simp only [Fin.cons_zero] at e
        have e0 := congrArg (· 0) e
        have e1 := congrArg (· 1) e
        simp [roundCircle] at e0 e1
        obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
          (Real.Angle.cos_sin_inj e0 e1)
        refine ⟨-k, ?_⟩
        push_cast
        field_simp at hk
        nlinarith [Real.pi_pos]
      | succ j => exact absurd (by simpa using e) (hne j s t)
    | succ i =>
      cases j using Fin.cases with
      | zero => exact absurd (by simpa using e.symm) (hne i t s)
      | succ j =>
        simp only [Fin.cons_succ, chartCurve, comp_apply] at e
        obtain ⟨h1, h2⟩ := eq_of_chartPoint_eq (h.mem i s) (h.mem j t) e
        obtain ⟨rfl, hk⟩ := h.separated i j s t h1 h2
        exact ⟨rfl, hk⟩

/-- An ambient isotopy keeps the circle as a set and carries one system onto the other. -/
def ChartIsotopic (P Q : Fin n → ℝ → ℝ × ℂ) : Prop :=
  ∃ ψ : AmbientIsotopy, ψ.toFun 1 '' range roundCircle = range roundCircle ∧
    ∀ i, ψ.toFun 1 '' range (chartCurve (P i)) = range (chartCurve (Q i))

theorem ChartIsotopic.trans {P Q R : Fin n → ℝ → ℝ × ℂ} (h : ChartIsotopic P Q)
    (h' : ChartIsotopic Q R) : ChartIsotopic P R := by
  obtain ⟨ψ, hO, hψ⟩ := h
  obtain ⟨φ, hO', hφ⟩ := h'
  refine ⟨ψ.trans φ, ?_, fun i => ?_⟩
  · show (φ.toFun 1 ∘ ψ.toFun 1) '' _ = _
    rw [image_comp, hO, hO']
  · show (φ.toFun 1 ∘ ψ.toFun 1) '' _ = _
    rw [image_comp, hψ, hφ]

/-- The ends of a smooth family of systems are related by an ambient isotopy. -/
theorem chartIsotopic_of_family (P : ℝ → Fin n → ℝ → ℝ × ℂ)
    (hP : ∀ i, ContDiff ℝ ∞ (uncurry fun u => P u i))
    (hfam : ∀ u ∈ Icc (0 : ℝ) 1, IsChartSystem (P u)) : ChartIsotopic (P 0) (P 1) := by
  let S : ℝ → ℝ := Real.smoothTransition
  have hS : ∀ u, S u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  let H : Fin (n + 1) → ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun i u =>
    Fin.cons (α := fun _ => ℝ → EuclideanSpace ℝ (Fin 3)) roundCircle
      (fun i => chartCurve (P (S u) i)) i
  have hH : ∀ i, ContDiff ℝ ∞ (uncurry (H i)) := fun i => by
    cases i using Fin.cases with
      | zero => exact contDiff_roundCircle.comp contDiff_snd
      | succ i =>
        refine contDiff_iff_contDiffAt.2 fun q => ?_
        simp only [H, Fin.cons_succ]
        exact (contDiffAt_chartPoint ((hfam _ (hS q.1)).mem i q.2)).comp q
          ((hP i).comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk
            contDiff_snd)).contDiffAt
  obtain ⟨ψ, hψ⟩ := Link.exists_ambientIsotopy_of_family hH (a := 0) (b := 1)
    fun u _ => (hfam _ (hS u)).exists_link
  have hpt : ∀ i t, ψ.toFun 1 (H i 0 t) = H i 1 t := hψ
  refine ⟨ψ, ?_, fun i => ?_⟩
  · rw [← range_comp]
    exact congrArg range (funext fun t => by simpa [H] using hpt 0 t)
  · rw [← range_comp]
    exact congrArg range (funext fun t => by
      simpa [H, S, Real.smoothTransition.zero, Real.smoothTransition.one] using hpt i.succ t)

end Canon

end
