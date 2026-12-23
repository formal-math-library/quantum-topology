/-
The perturbation on the blow-up as a mean of derivatives in all orders.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.ScaleMean
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.MixedTerm

/-!
# The perturbation on the blow-up

A tame perturbation is a smooth map of the pair in every order from the second, with symmetric
derivatives.  Its spinor part vanishes at the pairs without a spinor.  So at a point `(a, r, φ)` of
the blow-up the perturbation is the spinor part of `M φ`, with `M` the mean of the derivatives on
the segment from `(a, 0)` to `(a, r φ)`.  This holds on the boundary as well, and so it gives the
derivative of the perturbation on the blow-up along all variations.

## Main definitions

* `MonopoleFloer.spinorPart e`: the spinor part of sections.
* `MonopoleFloer.sectionMap hq`: a map of pairs as a map of sections.

## Main results

* `MonopoleFloer.exists_isMeanTerm`: the means in all orders.
* `MonopoleFloer.extendedSection_blownPerturbation`: the perturbation on the blow-up.
* `MonopoleFloer.hasDerivAt_blownPerturbation`: its derivative.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory UniformSpace Module
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open FurtherProofs.InstantonKnot (HasSmoothCore)
open FurtherProofs.MonopoleKnot
open SeibergWitten (direction imQ)

noncomputable section

set_option maxSynthPendingDepth 3

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}

variable (e) in
/-- The spinor part of a section. -/
def spinorPart : End ℝ (FrameFields e.isFrame SpinorPair) :=
  fieldMul e (contMDiff_const (c := sectionSpinor))

/-- The spinor part of a triple. -/
theorem spinorPart_eq {w : Extended Y} {v : FrameFields e.isFrame SpinorPair}
    (h : ⇑v = extendedSection w) : ⇑(spinorPart e v) = extendedSection (0, 0, w.2.2) := by
  have h0 : imQ (0 : Fin 3 → ℝ) = 0 := by simpa using SeibergWitten.imQ_smul 0 0
  funext y
  rw [spinorPart, fieldMul_apply, h, extendedSection_apply, extendedSection_apply,
    sectionSpinor_apply]
  simp [h0]

/-- A smooth map of pairs as a map of sections. -/
def sectionMap (hq : IsSmoothMap q) (v : FrameFields e.isFrame SpinorPair) :
    FrameFields e.isFrame SpinorPair :=
  pairSection e.isFrame (isSmoothField_apply hq (isSmoothExtended_symm v.contMDiff).2)

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]

/-- Taking the spinor part is symmetric. -/
theorem isSymmetric_spinorPart : (spinorPart e).IsSymmetric := fun v w => by
  rw [FrameFields.inner_def, FrameFields.inner_def]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [spinorPart, fieldMul_apply]
  obtain ⟨a, b⟩ := v y
  obtain ⟨c, d⟩ := w y
  simp [sectionSpinor_apply]

variable [T2Space Y] {T : End ℝ (FrameFields e.isFrame SpinorPair)}
  {hT : SolvableOperator T}

/-- **The means of the derivative of a tame perturbation.** -/
theorem exists_isMeanTerm (h : IsJetScale hT) (hc : HasSmoothCore hT) (hq : IsTame e.isFrame u q) :
    ∃ M N N', IsMeanTerm hT (spinorPart e) (sectionMap hq.isSmoothMap) M N N' := by
  obtain ⟨_, h1, -⟩ := fieldMul_mem_adjointableTerms h (contMDiff_const (c := sectionSpinor))
  obtain ⟨L, -, hL⟩ := hq.exists_gradient
  refine IsSmoothGradient.exists_isMeanTerm (D := fun x => perturbationOperator hq.isSmoothMap
    (isSmoothExtended_symm x.contMDiff).2) ⟨fun x => isSymmetric_perturbationOperator _ _ hL,
      fun n hn => ?_⟩ hc (fun n => (h1 n).1) isSymmetric_spinorPart
  obtain ⟨Q, hQ, hv, hd⟩ := exists_contDiff_pairMap h hq hn
  exact ⟨Q, hQ, fun v => hv v _ rfl, hd⟩

variable {M : FrameFields e.isFrame SpinorPair → End ℝ (FrameFields e.isFrame SpinorPair)}
  {N N' : FrameFields e.isFrame SpinorPair → FrameFields e.isFrame SpinorPair →
    End ℝ (FrameFields e.isFrame SpinorPair)} (hq : IsTame e.isFrame u q)
  (hM : IsMeanTerm hT (spinorPart e) (sectionMap hq.isSmoothMap) M N N') (hu0 : ∀ x, u x ≠ 0)
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)) {c : BlownUp Y}
  (hc : IsSmoothField (c.form, c.spinor))

include hM hu0 hn

/-- **The perturbation on the blow-up** is the spinor part of a mean of derivatives applied to the
spinor. -/
theorem extendedSection_blownPerturbation (h : IsJetScale hT) :
    extendedSection (0, 0, blownPerturbation q c) = ⇑(spinorPart e (M (pairSection e.isFrame
      (isSmoothField_blowDown hc)) (spinorField e hc.2))) := by
  set V := spinorField e hc.2
  have hx (t : ℝ) : IsSmoothField ((c.form, t • c.spinor) : Field Y) :=
    ⟨hc.1, (t • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hc.2⟩
  let X (t : ℝ) : FrameFields e.isFrame SpinorPair := pairSection e.isFrame (hx t)
  have hXV (t : ℝ) : X t = X 0 + t • V := FrameFields.ext' (by
    rw [FrameFields.coe_add, FrameFields.coe_smul]
    simp only [X, V, pairSection, spinorField, tripleField, FrameFields.coe_mk]
    rw [← map_smul, ← map_add]
    exact congrArg extendedSection (Prod.ext (by simp) (Prod.ext (by simp) (by simp))))
  have hP (t : ℝ) : spinorPart e (X t) = t • V := FrameFields.ext' (by
    rw [spinorPart_eq rfl, FrameFields.coe_smul]
    simp only [V, spinorField, tripleField, FrameFields.coe_mk]
    rw [← map_smul]
    exact congrArg extendedSection (Prod.ext (by simp) (Prod.ext (by simp) rfl)))
  have hqX (t : ℝ) : ⇑(spinorPart e (sectionMap hq.isSmoothMap (X t))) =
      extendedSection (0, 0, (q (c.form, t • c.spinor)).2) := by
    rw [spinorPart_eq rfl]
    simp only [X, pairSection, FrameFields.coe_mk, LinearEquiv.symm_apply_apply]
  have key (t : ℝ) : t • spinorPart e (M (X t) V) =
      spinorPart e (sectionMap hq.isSmoothMap (X t)) := by
    have h1 := hM.apply_self (X t)
    rw [hP, map_smul, hXV t, add_sub_cancel_right, ← hXV] at h1
    have h2 : spinorPart e (sectionMap hq.isSmoothMap (X 0)) = 0 := FrameFields.ext' (by
      rw [hqX, zero_smul, apply_snd_eq_zero hq hu0 hn hc.1]
      exact map_zero extendedSection)
    rw [← map_smul, h1, map_sub, h2, sub_zero]
  have hXc : pairSection e.isFrame (isSmoothField_blowDown hc) = X c.radius := rfl
  rw [hXc]
  rcases eq_or_ne c.radius 0 with hr | hr
  · -- the smooth path of the spinor parts and its derivative
    have hz : IsSmoothFamily fun t : ℝ => q (c.form, t • c.spinor) := hq.isSmoothMap.isSmoothFamily
      ⟨hc.1.comp contMDiff_snd, contMDiff_fst.smul (hc.2.comp contMDiff_snd)⟩
    have hd := isSmoothField_slice (isSmoothFamily_timeDeriv hz 1) 0
    rw [timeDeriv_one] at hd
    let w : FrameFields e.isFrame SpinorPair := spinorField e hd.2
    have h1 (y : Y) : HasDerivAt (fun t => spinorPart e (sectionMap hq.isSmoothMap (X t)) y) (w y)
        0 := by
      simp only [hqX]
      exact extendedValue.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_const _ _).prodMk
        ((hasDerivAt_const _ _).prodMk
          (((contDiff_of_isSmoothFamily hz y).2.differentiable (by simp) 0).hasDerivAt)))
    have h2 := h.hasDerivAt_embed (by
      simp only [hqX]
      exact isSmoothFamily_extendedSection_iff.2 ⟨contMDiff_const, contMDiff_const, hz.2⟩) h1 2
    -- the path is a multiple of the mean
    obtain ⟨Λ, hΛ, hΛM, -⟩ := hM.exists_lift 2 le_rfl
    obtain ⟨_, h3, -⟩ := fieldMul_mem_adjointableTerms h (contMDiff_const (c := sectionSpinor))
    have h4 (t : ℝ) : SolvableOperator.scaleMap (h3 2).1 (Λ (hT.embed 2 (X 0) + t • hT.embed 2 V)
        (hT.embed 2 V)) = hT.embed 2 (spinorPart e (M (X t) V)) := by
      rw [← map_smul, ← map_add, ← hXV, hΛM, SolvableOperator.scaleMap_embed]
      rfl
    have h5 := hasDerivAt_of_forall_eq_add_smul (t := 0)
      (f := fun t => hT.embed 2 (spinorPart e (sectionMap hq.isSmoothMap (X t))))
      (k := fun t => SolvableOperator.scaleMap (h3 2).1 (Λ (hT.embed 2 (X 0) + t • hT.embed 2 V)
        (hT.embed 2 V))) (by have := hΛ.continuous; fun_prop) fun s => by
      rw [h4, ← map_smul, key, zero_add, ← key 0, zero_smul, map_zero, zero_add]
    have h6 := hT.embed_injective 2 ((h2.unique h5).trans (h4 0))
    rw [show X c.radius = X 0 from congrArg X hr, ← h6]
    refine congrArg (fun f => extendedSection (0, 0, f)) (funext fun y => ?_)
    simp [blownPerturbation, hr]
  · have h1 : blownPerturbation q c = c.radius⁻¹ • (q (c.form, c.radius • c.spinor)).2 :=
      funext fun y => if_pos hr
    have h2 : ((0, 0, c.radius⁻¹ • (q (c.form, c.radius • c.spinor)).2) : Extended Y) =
        c.radius⁻¹ • (0, 0, (q (c.form, c.radius • c.spinor)).2) := by simp
    rw [h1, h2, map_smul, ← hqX, ← FrameFields.coe_smul, ← key, inv_smul_smul₀ hr]

omit hM hu0 hn in
/-- Derivatives in the second order are derivatives at every point. -/
theorem hasDerivAt_of_embed [ConnectedSpace Y] (h : IsJetScale hT)
    {p : ℝ → FrameFields e.isFrame SpinorPair} {w : FrameFields e.isFrame SpinorPair} {t : ℝ}
    (hp : HasDerivAt (fun s => hT.embed 2 (p s)) (hT.embed 2 w) t) (y : Y) :
    HasDerivAt (fun s => p s y) (w y) t := by
  let E : FrameFields e.isFrame SpinorPair →ₗ[ℝ] SpinorPair :=
    { toFun := fun v => v y
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨C, hC0, hC⟩ := FarTopology.InstantonClosed.exists_norm_le_jetNorm (V := SpinorPair)
    e.isFrame finrank_euclideanSpace_fin
  obtain ⟨B, hB⟩ := h.exists_jetNorm_le 2
  have h1 (v) : E.extendOfNorm (hT.embed 2) (hT.embed 2 v) = v y :=
    LinearMap.extendOfNorm_eq (hT.denseRange_embed 2) ⟨C * B, fun v =>
      (hC _ v.contMDiff y).trans ((mul_le_mul_of_nonneg_left (hB v) hC0).trans_eq
        (mul_assoc _ _ _).symm)⟩ v
  simpa only [Function.comp_def, h1] using
    (E.extendOfNorm (hT.embed 2)).hasFDerivAt.comp_hasDerivAt t hp

/-- **The derivative of the perturbation on the blow-up** along a variation. -/
theorem hasDerivAt_blownPerturbation [ConnectedSpace Y] (h : IsJetScale hT) {v : Tangent Y}
    (hv : IsSmoothField (v.1, v.2.2)) (y : Y) :
    HasDerivAt (fun s => extendedSection (0, 0, blownPerturbation q (c.move s v)) y)
      (spinorPart e (N (pairSection e.isFrame (isSmoothField_blowDown hc)) (spinorField e hc.2)
        (pairSection e.isFrame (isSmoothField_pushTangent hc hv)) +
          M (pairSection e.isFrame (isSmoothField_blowDown hc)) (spinorField e hv.2)) y) 0 := by
  set X := pairSection e.isFrame (isSmoothField_blowDown hc)
  set V := spinorField e hc.2
  set K := pairSection e.isFrame (isSmoothField_pushTangent hc hv)
  set E := spinorField e hv.2
  have hs (s : ℝ) : IsSmoothField ((c.move s v).form, (c.move s v).spinor) :=
    isSmoothField_add_smul hc hv s
  let Z : FrameFields e.isFrame SpinorPair := spinorField e (ψ := v.2.1 • v.2.2)
    ((v.2.1 • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hv.2)
  have h1 (s : ℝ) : pairSection e.isFrame (isSmoothField_blowDown (hs s)) =
      X + s • K + s ^ 2 • Z := FrameFields.ext' (by
    rw [FrameFields.coe_add, FrameFields.coe_add, FrameFields.coe_smul, FrameFields.coe_smul]
    simp only [X, K, Z, pairSection, spinorField, tripleField, FrameFields.coe_mk, ← map_smul,
      ← map_add, blowDown_move]
    exact congrArg extendedSection (Prod.ext (by simp) rfl))
  have h2 (s : ℝ) : spinorField e (hs s).2 = V + s • E := FrameFields.ext' (by
    rw [FrameFields.coe_add, FrameFields.coe_smul]
    simp only [V, E, spinorField, tripleField, FrameFields.coe_mk, ← map_smul, ← map_add]
    exact congrArg extendedSection (Prod.ext (by simp) (Prod.ext (by simp) rfl)))
  obtain ⟨Λ, hΛ, hΛM, hΛN⟩ := hM.exists_lift 2 le_rfl
  obtain ⟨_, h3, -⟩ := fieldMul_mem_adjointableTerms h (contMDiff_const (c := sectionSpinor))
  have h4 (w : FrameFields e.isFrame SpinorPair) :
      SolvableOperator.scaleMap (h3 2).1 (hT.embed 2 w) = hT.embed 2 (spinorPart e w) :=
    SolvableOperator.scaleMap_embed _ w
  have h0 (s : ℝ) := extendedSection_blownPerturbation hq hM hu0 hn (hs s) h
  simp only [h0, h1, h2]
  refine hasDerivAt_of_embed h ?_ y
  simp only [← h4, ← hΛM, map_add, map_smul, ← hΛN]
  have h5 : HasDerivAt (fun s : ℝ => hT.embed 2 X + s • hT.embed 2 K + s ^ 2 • hT.embed 2 Z)
      (hT.embed 2 K) 0 := by
    refine ((((hasDerivAt_id (0 : ℝ)).smul_const (hT.embed 2 K)).const_add (hT.embed 2 X)).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).smul_const (hT.embed 2 Z))).congr_deriv ?_
    simp
  have h6 : HasDerivAt (fun s : ℝ => hT.embed 2 V + s • hT.embed 2 E) (hT.embed 2 E) 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const (hT.embed 2 E)).const_add (hT.embed 2 V)).congr_deriv
      (one_smul ℝ _)
  have h7 := ((hΛ.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt 0 h5
  have h8 := (SolvableOperator.scaleMap (h3 2).1).hasFDerivAt.comp_hasDerivAt 0 (h7.clm_apply h6)
  simpa [Function.comp_def] using h8

end MonopoleFloer
