/-
Non-degenerate critical points are hyperbolic rest points of the flow in Coulomb gauge.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombEigenvector
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombSymmetry
import Canon.Lemmas.MonopoleFloer.BlownUp.HessianSpectrum
import Canon.Lemmas.MonopoleFloer.BlownUp.PairPoint

/-!
# Hyperbolic rest points of the flow on the blow-up

The imaginary eigenvalues of the linearised flow in Coulomb gauge at a critical point are those of
the derivative of the vector field on the blow-up, modulo gauge.  So at a non-degenerate critical
point they belong to gauge directions.  By the gauge condition these are the gauge directions of
constant functions, where there is no such eigenvalue.

## Main results

* `MonopoleFloer.IsNondegenerate.eq_zero_of_coulombDerivative`: there is no imaginary eigenvalue.
* `MonopoleFloer.IsCoulombFlow.isHyperbolicAt`: non-degenerate critical points are hyperbolic.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory UniformSpace
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction spinorSMul contMDiff_direction)
open SemilinearFlow (IsHyperbolicAt)
open FurtherProofs.InstantonKnot (IsDiagonal)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

/-- Multiplication by a positive number is not a rotation. -/
private theorem eq_zero_of_mul_eq {a τ x y : ℝ} (ha : 0 < a) (h : a * x = -τ * y)
    (h' : a * y = τ * x) : x = 0 ∧ y = 0 := by
  have h1 : x = 0 := (mul_eq_zero.1 (by linear_combination a * h - τ * h' :
    (a ^ 2 + τ ^ 2) * x = 0)).resolve_left (by positivity)
  exact ⟨h1, (mul_eq_zero.1 (by rw [h', h1, mul_zero])).resolve_left ha.ne'⟩

section Triples

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}

/-- The functions for which the divergence of the gauge direction is a negative multiple of them, up
to a constant, are constant. -/
private theorem exists_eq_const_of_orbitAdjoint
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) {x : Field Y} (hx : IsSmoothField x)
    {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) {m C : ℝ} (hm : 0 ≤ m)
    (h : ∀ y, orbitAdjoint he u 0 (orbitDirection he u x f) y + m * f y = C) :
    ∃ r, f = fun _ => r := by
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  have h0 : IsSmoothField (0 : Field Y) := ⟨contMDiff_const, contMDiff_const⟩
  set r := ⨍ y, f y ∂frameVolume e
  have hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => f y - r := hf.sub contMDiff_const
  have h1 := fieldInner_orbitDirection hn h0 (isSmoothField_orbitDirection hf hn hx) hg
  have h2 : fieldInner e (orbitDirection he u 0 fun y => f y - r) (orbitDirection he u x f) =
      fieldInner e (orbitDirection he u 0 f) (orbitDirection he u 0 f) := by
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have h2 (k : Fin 3) : frameDeriv e k (fun y => f y - r) y = frameDeriv e k f y := by
      refine (frameDeriv_fun_add e k (g := fun _ => -r) (hf.mdifferentiableAt (by simp))
        mdifferentiableAt_const).trans ?_
      rw [FrameHodge.frameDeriv_constant, add_zero]
    simp [orbitDirection, spinorSMul, h2]
  have h3 : ∫ y, (f y - r) * orbitAdjoint he u 0 (orbitDirection he u x f) y ∂frameVolume e =
      -(m * ∫ y, (f y - r) ^ 2 ∂frameVolume e) := by
    have i1 := integrable_frameVolume he hg.continuous
    have i2 : Integrable (fun y => (f y - r) ^ 2) (frameVolume e) :=
      integrable_frameVolume he (hg.continuous.pow 2)
    have h3 (y : Y) : (f y - r) * orbitAdjoint he u 0 (orbitDirection he u x f) y =
        (C - m * r) * (f y - r) - m * (f y - r) ^ 2 := by
      rw [eq_sub_of_add_eq (h y)]
      ring
    simp only [h3]
    rw [integral_sub (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
      integral_sub_average, mul_zero, zero_sub]
  have h4 : 0 ≤ ∫ y, (f y - r) ^ 2 ∂frameVolume e := integral_nonneg fun y => sq_nonneg _
  refine exists_eq_const he hf (congrArg Prod.fst (eq_zero_of_fieldInner_self he
    (isSmoothField_orbitDirection hf hn h0) ((fieldInner_self_nonneg _ e).antisymm' ?_)))
  rw [← h2, h1, h3]
  exact neg_nonpos.2 (mul_nonneg hm h4)

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  {c d : BlownUp Y} {s : ℝ} (hs : s = 1 ∨ s = 0 ∧ c.radius = 0)

include hs

omit [T2Space Y] [ConnectedSpace Y] in
/-- The derivative of the vector field on triples at a critical point, in terms of the variations of
the point. -/
private theorem coulombDerivative_toPair (hc : IsCriticalPoint he u q c)
    (hd : d = ⟨c.form, 1 + c.radius, c.spinor⟩) {v : Tangent Y} (hv : IsTangent e c v) {ξ : Y → ℝ}
    (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ξ) (κ : ℝ) :
    coulombDerivative he u s q (0, c.toPair) (ξ, pushTangent d v) +
        κ • (0, orbitDirection he u c.toPair 1) =
      (fun y => orbitAdjoint he u 0 (pushTangent d v) y + ∫ z, ξ z ∂frameVolume e,
        pushTangent d (((hessian he u q c v).1, s * (hessian he u q c v).2.1 + (1 - s) * v.2.1,
          (hessian he u q c v).2.2) + gaugeDirection (e := e) he u c (ξ + κ • 1))) := by
  have h0 : 0 < 1 + c.radius := by linarith [hc.1.2.1]
  have hd' : IsConfiguration e d := hd ▸ ⟨hc.1.1, h0.le, hc.1.2.2⟩
  have h1 : blowUp e c.toPair = d := by
    subst hd
    exact blowUp_blowDown hd' h0.ne'
  have h2 : (1 - s) * c.radius = 0 := by
    rcases hs with rfl | ⟨-, h⟩
    · simp
    · simp [h]
  have h3 : liftTangent e d (pushTangent d v) = v := by
    subst hd
    exact liftTangent_pushTangent he hd' h0.ne' hv.1.2.continuous hv.2
  have h4 (f : Y → ℝ) : pushTangent d (gaugeDirection (e := e) he u c f) =
      orbitDirection he u c.toPair f := by
    subst hd
    exact pushTangent_gaugeDirection _ f
  have hκ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (κ • (1 : Y → ℝ)) := contMDiff_const (c := κ • (1 : ℝ))
  simp only [coulombDerivative, h1, pairPoint_toPair hc.1, hc.2, h3]
  rw [gaugeDirection_add c hξ hκ, gaugeDirection_smul c κ contMDiff_one, pushTangent_add,
    pushTangent_add, pushTangent_smul, h4, h4, hd]
  refine Prod.ext (by simp) (Prod.ext ?_ (funext fun y => ?_))
  · simp [pushTangent, add_assoc]
  · simp [pushTangent, h2]
    module

include hu hu0 hq

/-- **There is no imaginary eigenvalue** of the linearised flow in Coulomb gauge at a non-degenerate
critical point. -/
theorem IsNondegenerate.eq_zero_of_coulombDerivative (hc : IsNondegenerate he u q c)
    {w w' : Extended Y} (hw : IsSmoothExtended w) (hw' : IsSmoothExtended w') {K κ κ' τ : ℝ}
    (hK : 0 < K)
    (hκ : ∀ t r : ℝ, w = (fun _ => t, r • orbitDirection he u c.toPair 1) → κ = r * K)
    (hκ' : ∀ t r : ℝ, w' = (fun _ => t, r • orbitDirection he u c.toPair 1) → κ' = r * K)
    (h : coulombDerivative he u s q (0, c.toPair) w + κ • (0, orbitDirection he u c.toPair 1) =
      -τ • w')
    (h' : coulombDerivative he u s q (0, c.toPair) w' + κ' • (0, orbitDirection he u c.toPair 1) =
      τ • w) : w = 0 ∧ w' = 0 := by
  have hn := contMDiff_direction he u hu hu0
  have h0 : 0 < 1 + c.radius := by linarith [hc.1.1.2.1]
  obtain ⟨d, hd⟩ : ∃ d : BlownUp Y, d = ⟨c.form, 1 + c.radius, c.spinor⟩ := ⟨_, rfl⟩
  have hd' : IsConfiguration e d := hd ▸ ⟨hc.1.1.1, h0.le, hc.1.1.2.2⟩
  have hr : d.radius ≠ 0 := hd ▸ h0.ne'
  have hdc (v : Tangent Y) : IsTangent e d v ↔ IsTangent e c v := by
    rw [hd]
    rfl
  have hpush {x : Field Y} (hx : IsSmoothField x) : ∃ v, IsTangent e c v ∧ pushTangent d v = x :=
    ⟨liftTangent e d x, (hdc _).1 (isTangent_liftTangent he hd' hx), pushTangent_liftTangent hr x⟩
  have hinj {v v' : Tangent Y} (hv : IsTangent e c v) (hv' : IsTangent e c v')
      (h : pushTangent d v = pushTangent d v') : v = v' := by
    rw [← hdc] at hv hv'
    rw [← liftTangent_pushTangent he hd' hr hv.1.2.continuous hv.2, h,
      liftTangent_pushTangent he hd' hr hv'.1.2.continuous hv'.2]
  obtain ⟨ξ, x⟩ := w
  obtain ⟨ξ', x'⟩ := w'
  obtain ⟨v, hv, rfl⟩ := hpush hw.2
  obtain ⟨v', hv', rfl⟩ := hpush hw'.2
  rw [coulombDerivative_toPair hs hc.1 hd hv hw.1] at h
  rw [coulombDerivative_toPair hs hc.1 hd hv' hw'.1] at h'
  have hS {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
      IsTangent e c (gaugeDirection (e := e) he u c f) :=
    ⟨isSmoothField_gaugeDirection he hn hc.1.1.1 hf, integral_inner_gaugeDirection c f⟩
  have key {v v' : Tangent Y} (hv : IsTangent e c v) (hv' : IsTangent e c v') {g : Y → ℝ}
      (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) {τ : ℝ}
      (h : pushTangent d (((hessian he u q c v).1, s * (hessian he u q c v).2.1 + (1 - s) * v.2.1,
        (hessian he u q c v).2.2) + gaugeDirection (e := e) he u c g) = τ • pushTangent d v') :
      ((hessian he u q c v).1, s * (hessian he u q c v).2.1 + (1 - s) * v.2.1,
        (hessian he u q c v).2.2) + gaugeDirection (e := e) he u c g = τ • v' := by
    refine hinj ?_ ⟨isSmoothField_smul hv'.1 τ, ?_⟩ (h.trans (pushTangent_smul d τ v').symm)
    · have h1 := isTangent_add_smul he hc.1.1 (v := ((hessian he u q c v).1,
        s * (hessian he u q c v).2.1 + (1 - s) * v.2.1, (hessian he u q c v).2.2))
          (hc.1.isTangent_hessian hu hu0 hq hv) (hS hg) 1
      rwa [one_smul] at h1
    · simp [real_inner_smul_right, integral_const_mul, hv'.2]
  have hκs (κ : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (κ • (1 : Y → ℝ)) :=
    contMDiff_const (c := κ • (1 : ℝ))
  have h1 := key hv hv' (hw.1.add (hκs κ)) (congrArg Prod.snd h)
  have h1' := key hv' hv (hw'.1.add (hκs κ')) (congrArg Prod.snd h')
  have h2 : hessian he u q c v + gaugeDirection (e := e) he u c (ξ + κ • 1) = -τ • v' ∧
      hessian he u q c v' + gaugeDirection (e := e) he u c (ξ' + κ' • 1) = τ • v := by
    rcases hs with rfl | ⟨rfl, hr0⟩
    · simp only [one_mul, sub_self, zero_mul, add_zero] at h1 h1'
      exact ⟨h1, h1'⟩
    · have h3 : 0 * (hessian he u q c v).2.1 + (1 - 0) * v.2.1 + 0 = -τ * v'.2.1 :=
        congrArg (fun v : Tangent Y => v.2.1) h1
      have h3' : 0 * (hessian he u q c v').2.1 + (1 - 0) * v'.2.1 + 0 = τ * v.2.1 :=
        congrArg (fun v : Tangent Y => v.2.1) h1'
      obtain ⟨h4, h4'⟩ := eq_zero_of_mul_eq (a := 1) one_pos (x := v.2.1) (y := v'.2.1) (τ := τ)
        (by linarith) (by linarith)
      have h5 {w : Tangent Y} (hw : IsTangent e c w) (h : w.2.1 = 0) :
          ((hessian he u q c w).1, 0 * (hessian he u q c w).2.1 + (1 - 0) * w.2.1,
            (hessian he u q c w).2.2) = hessian he u q c w := by
        have h5 := hessian_boundary hu hu0 hq hc.1.1.1.1 hw.1.1 hc.1.1.1.2 hw.1.2 w.2.1
        have h6 : (hessian he u q ⟨c.form, 0, c.spinor⟩ w).2.1 = _ :=
          congrArg (fun v : Tangent Y => v.2.1) h5
        rw [← show c = ⟨c.form, 0, c.spinor⟩ from BlownUp.ext rfl hr0 rfl, h, mul_zero] at h6
        exact Prod.ext rfl (Prod.ext (by simp [h6, h]) rfl)
      rw [h5 hv h4] at h1
      rw [h5 hv' h4'] at h1'
      exact ⟨h1, h1'⟩
  obtain ⟨f, f', hf, hf', rfl, rfl, hg, hg'⟩ := hc.exists_eq_gaugeDirection hu hu0 hq hv hv'
    (hw.1.add (hκs κ)) (hw'.1.add (hκs κ')) h2.1 h2.2
  have h3 (f : Y → ℝ) : pushTangent d (gaugeDirection (e := e) he u c f) =
      orbitDirection he u c.toPair f := by
    rw [hd]
    exact pushTangent_gaugeDirection _ f
  have h4 (r : ℝ) : orbitDirection he u c.toPair (fun _ => r) =
      r • orbitDirection he u c.toPair 1 := by
    rw [← h3, ← h3, ← pushTangent_smul, ← gaugeDirection_smul c r contMDiff_one]
    exact congrArg (fun f => pushTangent d (gaugeDirection (e := e) he u c f))
      (funext fun _ => (mul_one r).symm)
  have hx : IsSmoothField c.toPair :=
    ⟨hc.1.1.1.1, ((1 + c.radius) • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hc.1.1.1.2⟩
  simp only [h3] at h h' hκ hκ' ⊢
  have h5 (y : Y) : ξ y = -τ * f' y - κ := by
    simpa [eq_sub_iff_add_eq] using congrFun hg y
  have h5' (y : Y) : ξ' y = τ * f y - κ' := by
    simpa [eq_sub_iff_add_eq] using congrFun hg' y
  have h6 (y : Y) : orbitAdjoint he u 0 (orbitDirection he u c.toPair f) y +
      ∫ z, ξ z ∂frameVolume e = -τ * ξ' y := congrFun (congrArg Prod.fst h) y
  have h6' (y : Y) : orbitAdjoint he u 0 (orbitDirection he u c.toPair f') y +
      ∫ z, ξ' z ∂frameVolume e = τ * ξ y := congrFun (congrArg Prod.fst h') y
  obtain ⟨r, rfl⟩ := exists_eq_const_of_orbitAdjoint hn hx hf (sq_nonneg τ)
    (C := τ * κ' - ∫ z, ξ z ∂frameVolume e) fun y => by linear_combination h6 y - τ * h5' y
  obtain ⟨r', rfl⟩ := exists_eq_const_of_orbitAdjoint hn hx hf' (sq_nonneg τ)
    (C := -τ * κ - ∫ z, ξ' z ∂frameVolume e) fun y => by linear_combination h6' y + τ * h5 y
  obtain rfl : ξ = fun _ => -τ * r' - κ := funext h5
  obtain rfl : ξ' = fun _ => τ * r - κ' := funext h5'
  have h7 (r : ℝ) (y : Y) :
      orbitAdjoint he u 0 (orbitDirection he u c.toPair fun _ => r) y = 0 := by
    have h (k : Fin 3) : frameDeriv e k (fun _ : Y => (0 : ℝ)) y = 0 :=
      FrameHodge.frameDeriv_constant _ _ _
    simp [orbitAdjoint, orbitDirection, FrameHodge.frameDeriv_constant, spinorSMul, h]
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  have := isOpenPosMeasure_frameVolume he
  obtain ⟨y⟩ : Nonempty Y := inferInstance
  have h8 := h6 y
  have h8' := h6' y
  simp only [h7, integral_const, smul_eq_mul, zero_add] at h8 h8'
  obtain ⟨h9, h9'⟩ := eq_zero_of_mul_eq measureReal_univ_pos h8 h8'
  have h10 := hκ _ r (by rw [h4])
  have h10' := hκ' _ r' (by rw [h4])
  obtain ⟨rfl, rfl⟩ := eq_zero_of_mul_eq hK (x := r) (y := r') (τ := τ) (by linarith) (by linarith)
  rw [h9, h9', h4, zero_smul]
  exact ⟨rfl, rfl⟩

end Triples

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}
  {J : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
    Completion (FrameFields e.isFrame SpinorPair)}
  {ι P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {b : HilbertBasis ι ℝ (Completion (FrameFields e.isFrame SpinorPair))} {lam : ι → ℝ} {s : ℝ}
  {q : P → Field Y → Field Y}
  {N : ℕ → P → Completion (FrameFields e.isFrame SpinorPair) →
    Completion (FrameFields e.isFrame SpinorPair)} (h : IsCoulombFlow hT b lam J s q N)
  (hq : ∀ ε, IsTame e.isFrame u (q ε)) {ε : P}

include hu hu0 h hq

/-- **Non-degenerate critical points are hyperbolic** modulo the circle, if they satisfy the gauge
condition. -/
theorem IsCoulombFlow.isHyperbolicAt {c : BlownUp Y} (hc : IsNondegenerate e.isFrame u (q ε) c)
    (hs : s = 1 ∨ s = 0 ∧ c.radius = 0) {x : FrameFields e.isFrame SpinorPair}
    (hx : ⇑x = extendedSection (0, c.toPair))
    (hd : IsDiagonal b lam (hT.embed 2 x) (-N 0 ε (hT.embed 2 x))) :
    IsHyperbolicAt b lam J (N 0 ε) (hT.embed 2 x) := by
  have hx' : extendedSection.symm ⇑x = (0, c.toPair) := by rw [hx, LinearEquiv.symm_apply_apply]
  have hx0 : (extendedSection.symm ⇑x).2.2 ≠ 0 := by
    rw [hx']
    exact smul_ne_zero (by linarith [hc.1.1.2.1]) (spinor_ne_zero hc.1.1)
  have hJ : J (hT.embed 2 x) ≠ 0 := mt (h.apply_embed_eq_zero_iff hu0 2 x).1 hx0
  refine ⟨hd, hJ, fun τ hτ => ?_⟩
  obtain ⟨v, w, hvw, h1, h2⟩ := h.exists_smooth_eigenvector hu hu0 (hq ε) hx0 hτ
  rw [hx', zero_smul, zero_sub, ← neg_smul] at h1
  rw [hx', zero_smul, zero_add] at h2
  have hκ (v : FrameFields e.isFrame SpinorPair) (t r : ℝ) (hv : extendedSection.symm ⇑v =
      (fun _ => t, r • orbitDirection e.isFrame u c.toPair 1)) :
      ⟪J (hT.embed 2 x), hT.embed 2 v⟫ = r * ‖J (hT.embed 2 x)‖ ^ 2 := by
    obtain ⟨j, hj, hJj⟩ := h.exists_phase x
    have h3 : J (hT.embed 2 (v - r • j)) = 0 := by
      refine (h.apply_embed_eq_zero_iff hu0 2 _).2 ?_
      rw [FrameFields.coe_sub, FrameFields.coe_smul, map_sub, map_smul, hj,
        LinearEquiv.symm_apply_apply, hv, hx']
      simp
    have h4 := (h.isCircleAction_phase hu0).inner_left (hT.embed 2 x) (hT.embed 2 (v - r • j))
    rw [h3, inner_zero_right, neg_zero, map_sub, map_smul, ← hJj, inner_sub_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, sub_eq_zero] at h4
    exact h4
  obtain ⟨h3, h4⟩ := hc.eq_zero_of_coulombDerivative hu hu0 (hq ε) hs
    (isSmoothExtended_symm v.contMDiff) (isSmoothExtended_symm w.contMDiff)
      (pow_pos (norm_pos_iff.2 hJ) 2) (hκ v) (hκ w) h1 h2
  refine hvw ⟨FrameFields.ext' ?_, FrameFields.ext' ?_⟩
  · exact extendedSection.symm.injective (h3.trans (map_zero _).symm)
  · exact extendedSection.symm.injective (h4.trans (map_zero _).symm)

end MonopoleFloer
