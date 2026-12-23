/-
The operator that orients a critical point on the boundary of the blow-up, on sections.
-/
import Canon.Lemmas.MonopoleFloer.Reducible.Nondegenerate
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.EndTerm
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.DualEstimate

/-!
# The operator of a reducible critical point

The extended Hessian of a critical point `(a, 0, φ)` on the boundary of the blow-up is that of the
pair `(a, 0)` up to terms of order zero: the derivative of the Dirac operator along one-forms, which
is applied to `φ`, and maps of finite rank.  These terms have formal adjoints, and they are bounded
in every order of the scale of the free operator, as are their adjoints.

## Main definition

* `MonopoleFloer.formProduct ψ`: the product of the quaternion of a section with the spinor `ψ`.

## Main results

* `MonopoleFloer.extendedHessian_reducible`: the extended Hessian.
* `MonopoleFloer.exists_variationTerm`: the derivative of the Dirac operator is a term of order
  zero.
* `MonopoleFloer.extendedSection_extendedHessian_reducible`: the extended Hessian on sections.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory Module FurtherProofs.MonopoleKnot
open SeibergWitten (direction spinorSMul contMDiff_direction imQ)
open FarTopology.InstantonClosed
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)

noncomputable section

namespace MonopoleFloer

section Frame

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  {a b : Y → Fin 3 → ℝ} {φ : Y → ℍ[ℝ]}

/-- The Dirac operators along a line of one-forms. -/
theorem diracOperator_add_smul (s : ℝ) (y : Y) : diracOperator he u (a + s • b) φ y =
    diracOperator he u a φ y +
      s • (1 / 2 : ℝ) • (imQ (b y) * (φ y * imQ (direction he u y))) := by
  simp only [diracOperator, SeibergWitten.dirac, SeibergWitten.spinorDeriv, SeibergWitten.clifford,
    Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h : imQ (b y) = ∑ i, b y i • imQ (Pi.single i 1) := by
    rw [Fin.sum_univ_three]
    ext <;> simp [SeibergWitten.imQ_re, SeibergWitten.imQ_imI, SeibergWitten.imQ_imJ,
      SeibergWitten.imQ_imK]
  rw [h, Fin.sum_univ_three]
  simp only [add_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm]
  module

/-- **The derivative of the Dirac operator** along a one-form. -/
theorem diracVariation_eq (hq : IsSmoothMap q) (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a)
    (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ) (y : Y) :
    diracVariation he u q a b φ y =
      (1 / 2 : ℝ) • (imQ (b y) * (φ y * imQ (direction he u y))) +
        (fieldDerivative (fun x => fieldDerivative q ![((0, φ) : Field Y)] x) ![(b, 0)] (a, 0)).2
          y := by
  have hQ : IsSmoothMap fun x => fieldDerivative q ![((0, φ) : Field Y)] x :=
    hq.fieldDerivative fun i => by
      fin_cases i
      exact ⟨contMDiff_const, hφ⟩
  have h1 := (hQ.hasDerivAt_line (x := (a, 0)) (h := (b, 0)) ⟨ha, contMDiff_const⟩
    ⟨hb, contMDiff_const⟩ y).2
  have h2 (s : ℝ) : reducibleDirac he u q (a + s • b) φ y = diracOperator he u a φ y +
      s • (1 / 2 : ℝ) • (imQ (b y) * (φ y * imQ (direction he u y))) +
        (fieldDerivative q ![((0, φ) : Field Y)] ((a, 0) + s • (b, 0))).2 y := by
    rw [reducibleDirac, diracOperator_add_smul]
    simp [fieldDerivative]
  refine HasDerivAt.deriv (HasDerivAt.congr_of_eventuallyEq ?_ (.of_forall h2))
  refine (((hasDerivAt_id (0 : ℝ)).smul_const _).const_add _).add h1 |>.congr_deriv ?_
  rw [one_smul]

variable [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- **The operator of a reducible critical point** is the extended Hessian of the pair below it and
terms of order zero. -/
theorem extendedHessian_reducible
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
    (hc : IsCriticalPoint he u q ⟨a, 0, φ⟩) {w : Extended Y}
    (hw : IsSmoothExtended w) : extendedHessian he u q ⟨a, 0, φ⟩ w =
      pairHessian he u q (a, 0) w +
        (fun y => ‖φ y‖ ^ 2 *
            ∫ z, ⟪spinorSMul (direction he u z) Complex.I (φ z), w.2.2 z⟫ ∂frameVolume e,
          0, fun y => diracVariation he u q a w.2.1 φ y -
            (∫ z, ⟪φ z, diracVariation he u q a w.2.1 φ z⟫ ∂frameVolume e) • φ y -
              rate he u q ⟨a, 0, φ⟩ •
                (w.2.2 y - (∫ z, ⟪φ z, w.2.2 z⟫ ∂frameVolume e) • φ y) +
                  w.1 y • spinorSMul (direction he u y) Complex.I (φ y)) := by
  have ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a := hc.1.1.1
  have hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ := hc.1.1.2
  have hK := hc.reducibleDirac_eq
  have hv := isTangent_toTangent he hc.1 hw.2
  have h1 := hessian_reducible hu hu0 hq ha hv.1.1 hφ hv.1.2 hK hv.2
    (toTangent e ⟨a, 0, φ⟩ w.2).2.1
  have h2 := fieldDerivative_reducible hu hu0 hq ha hw.2.1 hw.2.2
  set t := ∫ z, ⟪φ z, w.2.2 z⟫ ∂frameVolume e
  have h3 : reducibleDirac he u q a (w.2.2 + (-t) • φ) =
      reducibleDirac he u q a w.2.2 + (-t) • rate he u q ⟨a, 0, φ⟩ • φ := by
    have h4 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ((-t) • φ) :=
      ((-t) • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hφ
    rw [reducibleDirac_add hu hu0 hq ha hw.2.2 h4, reducibleDirac_smul hu hu0 hq ha hφ, hK]
  have h4 : toTangent e ⟨a, 0, φ⟩ w.2 = (w.2.1, t, w.2.2 + (-t) • φ) :=
    Prod.ext rfl (Prod.ext rfl (funext fun y => by simp [toTangent, t, sub_eq_add_neg]))
  rw [h4] at h1
  refine Prod.ext (funext fun y => ?_) (Prod.ext (funext fun y => ?_) (funext fun y => ?_))
  · simp [extendedHessian, gaugeFixing, pairHessian, orbitAdjoint, spinorSMul]
  · simp only [extendedHessian, pairHessian, h4, h1]
    simp [h2, gaugeDirection, orbitDirection]
  · simp only [extendedHessian, pairHessian, h4, h1, h3, hc.2]
    simp only [h2, gaugeDirection, orbitDirection, Prod.snd_add, Prod.fst_add, Pi.add_apply,
      Pi.smul_apply, Prod.snd_zero, Pi.zero_apply]
    simp only [spinorSMul, zero_mul, smul_zero]
    module

end Frame

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {a : Y → Fin 3 → ℝ}
  {φ : Y → ℍ[ℝ]}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)) (hq : IsTame e.isFrame u q)
  (hT : SolvableOperator (freeOperator (he := e.isFrame) hn)) {x k : Field Y}

include hu hu0 hq in
/-- **The second derivative of a tame perturbation** along a fixed variation is a term of order
zero. -/
theorem perturbationOperator_fieldDerivative_mem_adjointableTerms (hx : IsSmoothField x)
    (hk : IsSmoothField k) (hQ : IsSmoothMap fun x => fieldDerivative q ![k] x) :
    perturbationOperator (he := e.isFrame) hQ hx ∈ adjointableTerms hT := by
  have h := isJetScale_freeOperator hu hu0 hn hT
  obtain ⟨L, -, hL⟩ := hq.exists_gradient
  have hL' : IsGradientOf e.toFun L q := hL
  have h1 : IsGradientOf e.toFun (fun x => fieldInner e.toFun (q x) k)
      fun x => fieldDerivative q ![k] x := fun x h hx hh => by
    have := hasDerivAt_fieldInner e.isFrame hq.smooth hx hh hk
    rwa [hL'.fieldInner_fieldDerivative e.isFrame hq.smooth hx hh hk] at this
  have hb (j : ℕ) : hT.IsScaleBounded j j (perturbationOperator (he := e.isFrame) hQ hx) := by
    refine isScaleBounded_of_jetNorm h ?_
    obtain ⟨A, hA⟩ := exists_jetNorm_extendedSection_le e.isFrame j
    obtain ⟨C, hC⟩ := exists_fieldNorm_symm_le e.isFrame j
    obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ h, IsSmoothField h →
        fieldNorm e.toFun j (fieldDerivative (fun x => fieldDerivative q ![k] x) ![h] x) ≤
          B * fieldNorm e.toFun j h := by
      obtain ⟨C, hC⟩ := (hq.derivative_sobolev (max 2 j) (le_max_left _ _) j (le_max_right _ _) 1).1
        (fun _ => x) (isSmoothFamily_const hx)
      refine ⟨C * fieldNorm e.toFun (max 2 j) k, fun h hh => ?_⟩
      have h2 := hC ![fun _ => h, fun _ => k] fun i => by
        fin_cases i
        exacts [isSmoothFamily_const hh, isSmoothFamily_const hk]
      have h3 : slicewiseDerivative q ![fun _ => h, fun _ => k] (fun _ => x) =
          fun _ => fieldDerivative (fun x => fieldDerivative q ![k] x) ![h] x := by
        funext t
        have h4 : (fun i => (![fun _ => h, fun _ => k] : Fin 2 → ℝ → Field Y) i t) = ![h, k] := by
          funext i
          fin_cases i <;> rfl
        rw [slicewiseDerivative, h4]
        rfl
      rw [h3, Fin.prod_univ_two, pathNormNat_const] at h2
      refine h2.trans_eq ?_
      show C * (pathNormNat e.toFun j (fun _ => h) * pathNormNat e.toFun (max 2 j) fun _ => k) = _
      rw [pathNormNat_const, pathNormNat_const]
      ring
    refine ⟨|A| * (|B| * C), fun v => ?_⟩
    have hv := (isSmoothExtended_symm v.contMDiff).2
    have h0 : ∀ h, 0 ≤ fieldNorm e.toFun j h := fun h => Real.sqrt_nonneg _
    refine (hA _ (isSmoothField_fieldDerivative hQ hx hv)).trans ?_
    rw [mul_assoc, mul_assoc]
    refine (mul_le_mul_of_nonneg_right (le_abs_self A) (h0 _)).trans
      (mul_le_mul_of_nonneg_left ?_ (abs_nonneg A))
    exact (hB _ hv).trans ((mul_le_mul_of_nonneg_right (le_abs_self B) (h0 _)).trans
      (mul_le_mul_of_nonneg_left (hC _ v.contMDiff) (abs_nonneg B)))
  exact ⟨_, fun n => ⟨hb n, hb n⟩, isSymmetric_perturbationOperator hQ hx h1⟩

/-- The product of the quaternion of a section with the spinor `ψ`. -/
def formProduct (ψ : ℍ[ℝ]) : SpinorPair →L[ℝ] SpinorPair :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm : ℍ[ℝ] × ℍ[ℝ] →L[ℝ] SpinorPair) ∘L
    ContinuousLinearMap.inr ℝ ℍ[ℝ] ℍ[ℝ] ∘L (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip ψ ∘L
      WithLp.fstL 2 ℝ ℍ[ℝ] ℍ[ℝ]

/-- The value of the product. -/
theorem formProduct_apply (ψ v w : ℍ[ℝ]) :
    formProduct ψ (WithLp.toLp 2 (v, w)) = WithLp.toLp 2 (0, v * ψ) :=
  rfl

include hu hu0 hq in
/-- **The derivative of the Dirac operator** is a term of order zero. -/
theorem exists_variationTerm (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a)
    (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ) : ∃ T ∈ adjointableTerms hT,
    ∀ (w : Extended Y) (v : FrameFields e.isFrame SpinorPair), extendedSection w = ⇑v →
      extendedSection (0, 0, fun y => diracVariation e.isFrame u q a w.2.1 φ y +
        w.1 y • spinorSMul (direction e.isFrame u y) Complex.I (φ y)) = ⇑(T v) := by
  have hQ : IsSmoothMap fun x => fieldDerivative q ![((0, φ) : Field Y)] x :=
    hq.isSmoothMap.fieldDerivative fun i => by
      fin_cases i
      exact ⟨contMDiff_const, hφ⟩
  have hx : IsSmoothField ((a, 0) : Field Y) := ⟨ha, contMDiff_const⟩
  have h := isJetScale_freeOperator hu hu0 hn hT
  have hI := contMDiff_spinorSMul (he := e.isFrame) (u := u) hn
    (contMDiff_const (c := Complex.I)) hφ
  have hZ : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞
      fun y => formProduct (-spinorSMul (direction e.isFrame u y) Complex.I (φ y)) :=
    contMDiff_clm_of_apply fun p => ((WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm :
      ℍ[ℝ] × ℍ[ℝ] →L[ℝ] SpinorPair).contMDiff.comp (contMDiff_const.prodMk_space
        ((ContinuousLinearMap.mul ℝ ℍ[ℝ] p.fst).contMDiff.comp hI.neg))
  set P : End ℝ (FrameFields e.isFrame SpinorPair) :=
    fieldMul e (contMDiff_const (c := sectionSpinor)) with hPdef
  have hP : P ∈ adjointableTerms hT := fieldMul_mem_adjointableTerms h _
  refine ⟨fieldMul e hZ + P * perturbationOperator hQ hx * (1 - P),
    add_mem (fieldMul_mem_adjointableTerms h _) (mul_mem (mul_mem hP
      (perturbationOperator_fieldDerivative_mem_adjointableTerms hu hu0 hn hq hT hx
        ⟨contMDiff_const, hφ⟩ hQ)) (sub_mem (one_mem _) hP)), fun w v hv => funext fun y => ?_⟩
  have hw : IsSmoothExtended w := by
    rw [← extendedSection.symm_apply_apply w, hv]
    exact isSmoothExtended_symm v.contMDiff
  have h1 : extendedSection (w.1, w.2.1, 0) = ⇑((1 - P) v) := by
    funext z
    rw [LinearMap.sub_apply, FrameFields.coe_sub, Pi.sub_apply, hPdef, fieldMul_apply,
      Module.End.one_apply, ← hv, extendedSection_apply, extendedSection_apply, sectionSpinor_apply]
    exact (WithLp.ofLp_injective 2) (Prod.ext (sub_zero _).symm (sub_self _).symm)
  have h2 : ⇑(perturbationOperator hQ hx ((1 - P) v)) = extendedSection
      (0, fieldDerivative (fun x => fieldDerivative q ![((0, φ) : Field Y)] x) ![(w.2.1, 0)]
        (a, 0)) := by
    show extendedSection (0, fieldDerivative _ ![(extendedSection.symm ⇑((1 - P) v)).2] (a, 0)) = _
    rw [← h1, LinearEquiv.symm_apply_apply]
  rw [LinearMap.add_apply, FrameFields.coe_add, Pi.add_apply, Module.End.mul_apply,
    Module.End.mul_apply, fieldMul_apply, fieldMul_apply, h2, ← hv]
  simp only [extendedSection_apply, diracVariation_eq hq.isSmoothMap ha hw.2.1 hφ,
    formProduct_apply, sectionSpinor_apply]
  have h0 : imQ (0 : Fin 3 → ℝ) = 0 := by simpa using SeibergWitten.imQ_smul 0 0
  refine (WithLp.ofLp_injective 2) (Prod.ext (by simp [h0]) ?_)
  show _ = ((1 / 2 : ℝ) • imQ (w.2.1 y) - (w.1 y : ℍ[ℝ])) *
    -spinorSMul (direction e.isFrame u y) Complex.I (φ y) + (fieldDerivative
      (fun x => fieldDerivative q ![((0, φ) : Field Y)] x) ![(w.2.1, 0)] (a, 0)).2 y
  rw [SeibergWitten.spinorSMul_I, neg_neg, sub_mul, smul_mul_assoc, Quaternion.coe_mul_eq_smul,
    smul_neg]
  module

omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The spinor part of a triple as a section. -/
theorem extendedSection_spinor {w : Extended Y} {v : FrameFields e.isFrame SpinorPair}
    (hv : extendedSection w = ⇑v) : extendedSection (0, 0, w.2.2) =
      ⇑(fieldMul e (contMDiff_const (c := sectionSpinor)) v) := funext fun y => by
  have h0 : imQ (0 : Fin 3 → ℝ) = 0 := by simpa using SeibergWitten.imQ_smul 0 0
  rw [fieldMul_apply, ← hv, extendedSection_apply, extendedSection_apply, sectionSpinor_apply]
  simp [h0]

include hu hu0 in
/-- **The operator of a reducible critical point** on sections. -/
theorem extendedSection_extendedHessian_reducible (hc : IsCriticalPoint e.isFrame u q ⟨a, 0, φ⟩)
    {T : End ℝ (FrameFields e.isFrame SpinorPair)} {w : Extended Y}
    {v : FrameFields e.isFrame SpinorPair} (hT : extendedSection
      (0, 0, fun y => diracVariation e.isFrame u q a w.2.1 φ y +
        w.1 y • spinorSMul (direction e.isFrame u y) Complex.I (φ y)) = ⇑(T v))
    (hv : extendedSection w = ⇑v) :
    extendedSection (extendedHessian e.isFrame u q ⟨a, 0, φ⟩ w) =
      ⇑(sliceOperator hn hq.isSmoothMap (x := (a, 0)) ⟨hc.1.1.1, contMDiff_const⟩ v +
        orbitTerm hn hc.1 v +
          (T v - ⟪spinorField e hc.1.1.2, T v⟫ • spinorField e hc.1.1.2) -
            rate e.isFrame u q ⟨a, 0, φ⟩ • (fieldMul e (contMDiff_const (c := sectionSpinor)) v -
              ⟪spinorField e hc.1.1.2, v⟫ • spinorField e hc.1.1.2)) := by
  have hw : IsSmoothExtended w := by
    rw [← extendedSection.symm_apply_apply w, hv]
    exact isSmoothExtended_symm v.contMDiff
  have hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ := hc.1.1.2
  have h1 {ψ : Y → ℍ[ℝ]} (h : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ) {w : Extended Y}
      {v : FrameFields e.isFrame SpinorPair} (hv : extendedSection w = ⇑v) :
      ⟪spinorField e h, v⟫ = ∫ z, ⟪ψ z, w.2.2 z⟫ ∂frameVolume e.toFun := by
    have h5 := inner_tripleField (e := e) ⟨contMDiff_const, contMDiff_const, h⟩ v
    rwa [← hv, LinearEquiv.symm_apply_apply] at h5
  have h2 : ⟪spinorField e hc.1.1.2, T v⟫ =
      ∫ z, ⟪φ z, diracVariation e.isFrame u q a w.2.1 φ z⟫ ∂frameVolume e.toFun := by
    rw [h1 hφ hT]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp [inner_add_right, real_inner_smul_right, inner_spinorSMul_I]
  have h3 : ⇑(sliceOperator hn hq.isSmoothMap (x := (a, 0)) ⟨hc.1.1.1, contMDiff_const⟩ v) =
      extendedSection (pairHessian e.isFrame u q (a, 0) w) :=
    congrArg (fun w => extendedSection (pairHessian e.isFrame u q (a, 0) w))
      ((congrArg extendedSection.symm hv).symm.trans (extendedSection.symm_apply_apply w))
  set t := ∫ z, ⟪spinorSMul (direction e.isFrame u z) Complex.I (φ z), w.2.2 z⟫
    ∂frameVolume e.toFun with ht
  have h5 : ⇑(orbitTerm hn hc.1 v) = t • extendedSection (fun y => ‖φ y‖ ^ 2, 0) :=
    congrArg (· • extendedSection ((fun y => ‖φ y‖ ^ 2, 0) : Extended Y))
      (h1 (contMDiff_spinorSMul hn contMDiff_const hφ) hv)
  have h6 : ⇑(spinorField e hc.1.1.2) = extendedSection (0, 0, φ) := rfl
  rw [extendedHessian_reducible hu hu0 hq hc hw, map_add, h2, h1 hφ hv]
  simp only [FrameFields.coe_add, FrameFields.coe_sub, FrameFields.coe_smul, h3, h5, h6, ← hT,
    ← extendedSection_spinor hv, ← map_smul, ← map_sub, ← map_add]
  refine congrArg extendedSection (Prod.ext (funext fun y => ?_) (Prod.ext (funext fun y => ?_)
    (funext fun y => ?_)))
  · simp [mul_comm, ht]
  · simp
  · simp
    module

end MonopoleFloer
