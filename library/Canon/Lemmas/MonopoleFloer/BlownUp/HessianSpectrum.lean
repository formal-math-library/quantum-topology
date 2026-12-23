/-
The derivative of the vector field on the blow-up at its critical points.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.DecayingVariations
import Canon.Lemmas.MonopoleFloer.BlownUp.Rate
import Canon.Lemmas.MonopoleFloer.BlownUp.TestPaths
import Canon.Lemmas.MonopoleFloer.BlownUp.VelocityBound
import Canon.Lemmas.MonopoleFloer.Reducible.Nondegenerate
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.ImaginaryEigenvalue

/-!
# The spectrum of the Hessian on the blow-up

At a critical point the derivative of the vector field on the blow-up keeps the tangent space, and
its eigenvalues are real.  If the critical point is non-degenerate, then the variations which belong
to imaginary eigenvalues modulo gauge are gauge directions.

## Main results

* `MonopoleFloer.IsCriticalPoint.isTangent_hessian`: the tangent space.
* `MonopoleFloer.IsCriticalPoint.eq_zero_of_hessian`: the eigenvalues are real.
* `MonopoleFloer.IsNondegenerate.exists_eq_gaugeDirection`: imaginary eigenvalues modulo gauge.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory FurtherProofs.MonopoleKnot
open SeibergWitten (direction spinorSMul contMDiff_direction)

noncomputable section

namespace MonopoleFloer

/-- The variation of pairs below a multiple. -/
theorem pushTangent_smul {Y : Type*} (c : BlownUp Y) (r : ℝ) (v : Tangent Y) :
    pushTangent c (r • v) = r • pushTangent c v :=
  Prod.ext rfl (by simp [pushTangent, smul_smul, mul_comm r])

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  {c : BlownUp Y} {v v' : Tangent Y}

include hu hu0 hq

/-- The component of the vector field in the direction of the spinor. -/
theorem integral_spinor_blownGradient (hc : IsSmoothField (c.form, c.spinor)) :
    ∫ y, ⟪c.spinor y, (blownGradient he u q c).2.2 y⟫ ∂frameVolume e =
      rate he u q c * (1 - ∫ y, ⟪c.spinor y, c.spinor y⟫ ∂frameVolume e) := by
  have h1 := integrable_frameVolume he
    (hc.2.continuous.inner (contMDiff_spinorGradient_of_isTame hu hu0 hq hc).continuous)
  have h2 := integrable_frameVolume he (hc.2.continuous.inner hc.2.continuous)
  simp only [blownGradient, inner_sub_right, real_inner_smul_right]
  rw [integral_sub h1 (h2.const_mul _), integral_const_mul, mul_sub, mul_one]
  rfl

/-- **The derivative of the vector field at a critical point keeps the tangent space.** -/
theorem IsCriticalPoint.isTangent_hessian (hc : IsCriticalPoint he u q c) (hv : IsTangent e c v) :
    IsTangent e c (hessian he u q c v) := by
  have hz := isSmoothFamily_add_smul hc.1.1 hv.1
  have hr : ContDiff ℝ ∞ fun s => c.radius + s * v.2.1 := by fun_prop
  have hG := (isSmoothFamily_blownGradient hu hu0 hq hz hr).1
  have hd := isSmoothField_slice (isSmoothFamily_timeDeriv hG 1) 0
  have hΛ := contDiff_rate hu hu0 hq (γ := fun s => c.move s v) ⟨hz, hr⟩
  rw [timeDeriv_one] at hd
  refine ⟨⟨hd.1.congr fun y => ?_, hd.2⟩, ?_⟩
  · exact (deriv_pi fun k => (contDiff_pi.1 (contDiff_of_isSmoothFamily hG y).1 k).differentiable
      (by simp) 0).symm
  · have h1 (a b : Y → ℍ[ℝ]) : fieldInner e (0, a) (0, b) = ∫ y, ⟪a y, b y⟫ ∂frameVolume e := by
      simp [fieldInner]
    have h2 : timeDeriv 1 (fun s => ((0, c.spinor + s • v.2.2) : Field Y)) 0 = (0, v.2.2) := by
      rw [timeDeriv_one]
      refine Prod.ext (funext fun y => deriv_const _ _) (funext fun y => ?_)
      exact ((((hasDerivAt_id (0 : ℝ)).smul_const (v.2.2 y)).const_add (c.spinor y)).congr_deriv
        (one_smul ℝ _)).deriv
    have h3 : timeDeriv 1 (fun s => ((0, (blownGradient he u q (c.move s v)).2.2) : Field Y)) 0 =
        (0, (hessian he u q c v).2.2) := by
      rw [timeDeriv_one]
      exact Prod.ext (funext fun y => deriv_const _ _) rfl
    have h4 := hasDerivAt_fieldInner_path he (z := fun s => ((0, c.spinor + s • v.2.2) : Field Y))
      (w := fun s => (0, (blownGradient he u q (c.move s v)).2.2)) ⟨contMDiff_const, hz.2⟩
        ⟨contMDiff_const, hG.2⟩ 0
    have h5 := hasDerivAt_fieldInner_path he (z := fun s => ((0, c.spinor + s • v.2.2) : Field Y))
      (w := fun s => ((0, c.spinor + s • v.2.2) : Field Y)) ⟨contMDiff_const, hz.2⟩
        ⟨contMDiff_const, hz.2⟩ 0
    have h6 (s : ℝ) := integral_spinor_blownGradient hu hu0 hq
      (isSmoothField_slice (z := fun s => ((c.move s v).form, (c.move s v).spinor)) hz s)
    rw [h2] at h5 h4
    rw [h3] at h4
    simp only [h1] at h4 h5
    have h7 := h4.unique ((((hΛ.differentiable (by simp) 0).hasDerivAt.mul
      (h5.const_sub 1)).congr_of_eventuallyEq (.of_forall h6)))
    simpa [hc.2, hc.1.2.2, hv.2, real_inner_comm (c.spinor _)] using h7

omit [T2Space Y] hu hu0 hq in
/-- A symmetric operator has real eigenvalues: two fields `x` and `x'` are zero if it takes them to
`m x - τ x'` and `m x' + τ x`. -/
private theorem eq_zero_of_fieldInner_eq
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {x x' : Field Y}
    (hx : IsSmoothField x) (hx' : IsSmoothField x') {m τ : ℝ} (hτ : τ ≠ 0)
    (h : fieldInner e (m • x + -τ • x') x' = fieldInner e (m • x' + τ • x) x) : x = 0 ∧ x' = 0 := by
  rw [fieldInner_add_left he (isSmoothField_smul hx _) (isSmoothField_smul hx' _) hx',
    fieldInner_add_left he (isSmoothField_smul hx' _) (isSmoothField_smul hx _) hx,
    fieldInner_smul_left, fieldInner_smul_left, fieldInner_smul_left, fieldInner_smul_left,
    fieldInner_comm x' x] at h
  have h1 : fieldInner e x x + fieldInner e x' x' = 0 :=
    (mul_eq_zero.1 (by linear_combination -h : τ * _ = 0)).resolve_left hτ
  obtain ⟨h2, h3⟩ := (add_eq_zero_iff_of_nonneg (fieldInner_self_nonneg _ e)
    (fieldInner_self_nonneg _ e)).1 h1
  exact ⟨eq_zero_of_fieldInner_self he hx h2, eq_zero_of_fieldInner_self he hx' h3⟩

/-- **The eigenvalues are real**, for the derivative of the vector field at a critical point: two
tangent vectors `v` and `v'` are zero if `v + i v'` has the eigenvalue `m + i τ` with `τ ≠ 0`. -/
theorem IsCriticalPoint.eq_zero_of_hessian (hc : IsCriticalPoint he u q c) (hv : IsTangent e c v)
    (hv' : IsTangent e c v') {m τ : ℝ} (hτ : τ ≠ 0) (h : hessian he u q c v = m • v - τ • v')
    (h' : hessian he u q c v' = m • v' + τ • v) : v = 0 ∧ v' = 0 := by
  rw [sub_eq_add_neg, ← neg_smul] at h
  have hn := contMDiff_direction he u hu hu0
  have hg := isSmoothMap_gradient (he := he) hn hq.smooth
  obtain ⟨L, hL⟩ := exists_isGradientOf_gradient hu hu0 hq
  by_cases hr : c.radius = 0
  · obtain ⟨a, r, φ⟩ := c
    obtain rfl : r = 0 := hr
    obtain ⟨b, t, η⟩ := v
    obtain ⟨b', t', η'⟩ := v'
    have hx : IsSmoothField ((a, 0) : Field Y) := ⟨hc.1.1.1, contMDiff_const⟩
    have hb : IsSmoothField ((b, 0) : Field Y) := ⟨hv.1.1, contMDiff_const⟩
    have hb' : IsSmoothField ((b', 0) : Field Y) := ⟨hv'.1.1, contMDiff_const⟩
    have hη : IsSmoothField ((0, η) : Field Y) := ⟨contMDiff_const, hv.1.2⟩
    have hη' : IsSmoothField ((0, η') : Field Y) := ⟨contMDiff_const, hv'.1.2⟩
    have hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ := hc.1.1.2
    have hK := hc.reducibleDirac_eq
    rw [hessian_reducible hu hu0 hq hx.1 hb.1 hφ hη.2 hK hv.2] at h
    rw [hessian_reducible hu hu0 hq hx.1 hb'.1 hφ hη'.2 hK hv'.2] at h'
    set Λ := rate he u q ⟨a, 0, φ⟩
    have h2 {x y : Field Y} {b : Y → Fin 3 → ℝ} (h : x.1 = y.1) :
        fieldInner e x (b, 0) = fieldInner e y (b, 0) := by
      simp [fieldInner, h]
    obtain ⟨h3, h4⟩ := eq_zero_of_fieldInner_eq he hb hb' hτ
      ((h2 (congrArg (fun v : Tangent Y => v.1) h).symm).trans
        ((hL.fieldInner_fieldDerivative he hg hx hb hb').trans
          (h2 (congrArg (fun v : Tangent Y => v.1) h'))))
    obtain rfl : b = 0 := congrArg Prod.fst h3
    obtain rfl : b' = 0 := congrArg Prod.fst h4
    have h5 : Λ * t = m * t + -τ * t' := congrArg (fun v : Tangent Y => v.2.1) h
    have h6 : Λ * t' = m * t' + τ * t := congrArg (fun v : Tangent Y => v.2.1) h'
    have h7 {η η' : Y → ℍ[ℝ]} {r : ℝ} (h : (fun y => diracVariation he u q a 0 φ y +
        reducibleDirac he u q a η y - Λ • η y - (∫ y, ⟪φ y, diracVariation he u q a 0 φ y⟫
          ∂frameVolume e) • φ y) = m • η + r • η') :
        ((0, reducibleDirac he u q a η) : Field Y) = (m + Λ) • (0, η) + r • (0, η') := by
      refine Prod.ext (by simp) (funext fun y => ?_)
      simpa [diracVariation, sub_eq_iff_eq_add, add_smul, add_right_comm] using congrFun h y
    have h8 := hL.fieldInner_fieldDerivative he hg hx hη hη'
    rw [fieldDerivative_reducible_spinor hu hu0 hq hx.1 hη.2,
      fieldDerivative_reducible_spinor hu hu0 hq hx.1 hη'.2,
      h7 (congrArg (fun v : Tangent Y => v.2.2) h), h7 (congrArg (fun v : Tangent Y => v.2.2) h')]
      at h8
    obtain ⟨h9, h10⟩ := eq_zero_of_fieldInner_eq he hη hη' hτ h8
    have h11 : t ^ 2 + t' ^ 2 = 0 := (mul_eq_zero.1
      (by linear_combination t' * h5 - t * h6 : τ * _ = 0)).resolve_left hτ
    obtain rfl : t = 0 := by nlinarith [sq_nonneg t']
    obtain rfl : t' = 0 := by simpa using h11
    exact ⟨congrArg (fun x : Field Y => (0, 0, x.2)) h9,
      congrArg (fun x : Field Y => (0, 0, x.2)) h10⟩
  · have hx : IsSmoothField c.blowDown :=
      ⟨hc.1.1.1, (c.radius • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hc.1.1.2⟩
    have key {w w₁ w₂ : Tangent Y} (hw : IsTangent e c w) {r s : ℝ}
        (h : hessian he u q c w = r • w₁ + s • w₂) :
        fieldDerivative (gradient he u q) ![pushTangent c w] c.blowDown =
          r • pushTangent c w₁ + s • pushTangent c w₂ := by
      rw [← pushTangent_hessian hn hq.smooth hc.1.1 hr hw.1, hc.2, h, pushTangent_add,
        pushTangent_smul, pushTangent_smul]
      simp
    have hp := isSmoothField_pushTangent hc.1.1 hv.1
    have hp' := isSmoothField_pushTangent hc.1.1 hv'.1
    have h1 := hL.fieldInner_fieldDerivative he hg hx hp hp'
    rw [key hv h, key hv' h'] at h1
    obtain ⟨h2, h3⟩ := eq_zero_of_fieldInner_eq he hp hp' hτ h1
    have h4 {w : Tangent Y} (hw : IsTangent e c w) (h : pushTangent c w = 0) : w = 0 := by
      rw [← liftTangent_pushTangent he hc.1 hr hw.1.2.continuous hw.2, h]
      simp [liftTangent]
    exact ⟨h4 hv h2, h4 hv' h3⟩

omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] hu hu0 hq in
/-- Gauge directions are homogeneous. -/
theorem gaugeDirection_smul (c : BlownUp Y) (r : ℝ) {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
    gaugeDirection (e := e) he u c (r • f) = r • gaugeDirection (e := e) he u c f := by
  refine Prod.ext (funext fun y => funext fun k => ?_)
    (Prod.ext (mul_zero r).symm (funext fun y => mul_smul _ _ _))
  simp only [gaugeDirection, frameDeriv_const_smul k r (hf.mdifferentiableAt (by simp))]
  exact mul_left_comm _ _ _

/-- **Imaginary eigenvalues modulo gauge** of the derivative of the vector field at a non-degenerate
critical point come from gauge directions. -/
theorem IsNondegenerate.exists_eq_gaugeDirection [ConnectedSpace Y] (hc : IsNondegenerate he u q c)
    (hv : IsTangent e c v) (hv' : IsTangent e c v') {g g' : Y → ℝ}
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) (hg' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g') {τ : ℝ}
    (h : hessian he u q c v + gaugeDirection (e := e) he u c g = -τ • v')
    (h' : hessian he u q c v' + gaugeDirection (e := e) he u c g' = τ • v) :
    ∃ f f' : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f' ∧
      v = gaugeDirection (e := e) he u c f ∧ v' = gaugeDirection (e := e) he u c f' ∧
        g = -τ • f' ∧ g' = τ • f := by
  have hn := contMDiff_direction he u hu hu0
  have hsmul (r : ℝ) {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (r • f) := (r • ContinuousLinearMap.id ℝ ℝ).contMDiff.comp hf
  have h0 {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
      hessian he u q c (gaugeDirection (e := e) he u c f) = 0 := by
    rw [hessian_gaugeDirection hu hu0 hq hc.1.1.1 hf, hc.1.2]
    exact Prod.ext rfl (Prod.ext rfl (funext fun y => by simp [spinorSMul]))
  by_cases hτ : τ = 0
  · have key {w : Tangent Y} {g : Y → ℝ} (hw : IsTangent e c w) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g)
        (h : hessian he u q c w + gaugeDirection (e := e) he u c g = 0) : ∃ f : Y → ℝ,
          ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ w = gaugeDirection (e := e) he u c f ∧ g = 0 := by
      obtain ⟨f, hf, rfl⟩ := hc.2 w hw ⟨(-1 : ℝ) • g, hsmul _ hg, by
        rw [gaugeDirection_smul c _ hg, neg_one_smul]
        exact eq_neg_of_add_eq_zero_left h⟩
      rw [h0 hf, zero_add] at h
      exact ⟨f, hf, rfl, eq_zero_of_orbitDirection_eq_zero (x := (c.form, c.spinor)) hu0
        (spinor_ne_zero hc.1.1) hg (Prod.ext (congrArg (fun v : Tangent Y => v.1) h)
          (congrArg (fun v : Tangent Y => v.2.2) h))⟩
    obtain ⟨f, hf, h1, h2⟩ := key hv hg (by simpa [hτ] using h)
    obtain ⟨f', hf', h1', h2'⟩ := key hv' hg' (by simpa [hτ] using h')
    exact ⟨f, f', hf, hf', h1, h1', by simpa [hτ] using h2, by simpa [hτ] using h2'⟩
  · have hS {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
        IsTangent e c (gaugeDirection (e := e) he u c f) :=
      ⟨isSmoothField_gaugeDirection he hn hc.1.1.1 hf, integral_inner_gaugeDirection c f⟩
    have h1 (r : ℝ) {w : Tangent Y} {f : Y → ℝ} (hw : IsTangent e c w)
        (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
        hessian he u q c (w + r • gaugeDirection (e := e) he u c f) = hessian he u q c w := by
      rw [hessian_add hu hu0 hq hc.1.1.1 hw.1 (isSmoothField_smul (hS hf).1 r), hessian_smul, h0 hf,
        smul_zero, add_zero]
    obtain ⟨h2, h3⟩ := hc.1.eq_zero_of_hessian hu hu0 hq
      (isTangent_add_smul he hc.1.1 hv (hS hg') (-τ⁻¹))
      (isTangent_add_smul he hc.1.1 hv' (hS hg) τ⁻¹) (m := 0) hτ (by
        rw [h1 _ hv hg', eq_sub_of_add_eq h, zero_smul, zero_sub, smul_add, smul_smul,
          mul_inv_cancel₀ hτ]
        module) (by
        rw [h1 _ hv' hg, eq_sub_of_add_eq h', zero_smul, zero_add, smul_add, smul_smul, mul_neg,
          mul_inv_cancel₀ hτ]
        module)
    refine ⟨τ⁻¹ • g', -τ⁻¹ • g, hsmul _ hg', hsmul _ hg, ?_, ?_, ?_, ?_⟩
    · rw [gaugeDirection_smul c _ hg', eq_neg_of_add_eq_zero_left h2, neg_smul, neg_neg]
    · rw [gaugeDirection_smul c _ hg, eq_neg_of_add_eq_zero_left h3, neg_smul]
    · rw [smul_smul, neg_mul_neg, mul_inv_cancel₀ hτ, one_smul]
    · rw [smul_smul, mul_inv_cancel₀ hτ, one_smul]

end MonopoleFloer
