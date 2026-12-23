/-
Configurations on the cylinder whose forms are co-closed in the slices.
-/
import Canon.Lemmas.MonopoleFloer.Moduli.CylinderFlow
import Canon.Lemmas.MonopoleFloer.Sobolev.CoclosedPart
import Canon.Lemmas.MonopoleFloer.Sobolev.GaugeAction
import Canon.Lemmas.MonopoleFloer.Sobolev.RayTerm

/-!
# The monopole equations in Coulomb gauge

If the forms of a configuration on the cylinder are co-closed in every slice, and if the component
of the connection in the direction of the time has mean zero, then the equations determine this
component, and the slices follow a vector field which is semilinear: the free operator with terms of
order zero.

## Main definition

* `MonopoleFloer.coclosedVelocity hn κ v d`: the velocity `d` at the section `v` after the
  infinitesimal gauge transformation which keeps the forms co-closed.

## Main results

* `MonopoleFloer.exists_coclosedVelocity_lift`: it is continuous in every order.
* `MonopoleFloer.IsExactPart.hasDerivAt_pairSection`: the flow of the slices.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory UniformSpace Module
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction spinorSMul)
open FurtherProofs.MonopoleKnot

noncomputable section

set_option maxSynthPendingDepth 3

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o} {u : (x : Y) → TangentSpace (𝓡 3) x}
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}
  {κ : End ℝ (FrameFields e.isFrame SpinorPair)}

variable (hn κ) in
/-- The velocity `d` at the section `v`, after the infinitesimal gauge transformation which keeps
the forms co-closed. -/
def coclosedVelocity (v d : FrameFields e.isFrame SpinorPair) : FrameFields e.isFrame SpinorPair :=
  d + freeOperator hn (κ d) - orbitProduct hn (κ d) v

omit [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] in
/-- Products of functions with sections are spinors. -/
theorem spinorPart_orbitProduct (f v : FrameFields e.isFrame SpinorPair) :
    spinorPart e (orbitProduct hn f v) = orbitProduct hn f v :=
  FrameFields.ext' (by
    rw [spinorPart_eq (w := (0, 0, _)) (v := orbitProduct hn f v) rfl]
    rfl)

omit [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] in
/-- Products of functions with sections are linear in the function. -/
theorem orbitProduct_sub (f g v : FrameFields e.isFrame SpinorPair) :
    orbitProduct hn (f - g) v = orbitProduct hn f v - orbitProduct hn g v :=
  FrameFields.ext' (by
    rw [FrameFields.coe_sub, orbitProduct, orbitProduct, orbitProduct, FrameFields.coe_mk,
      FrameFields.coe_mk, FrameFields.coe_mk, ← map_sub, FrameFields.coe_sub, map_sub]
    exact congrArg extendedSection (Prod.ext (by simp) (Prod.ext (by simp) (funext fun y =>
      sub_smul _ _ _))))

omit [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] in
/-- The velocity after the gauge transformation is linear in the velocity. -/
theorem coclosedVelocity_sub (v d d' : FrameFields e.isFrame SpinorPair) :
    coclosedVelocity hn κ v (d - d') = coclosedVelocity hn κ v d - coclosedVelocity hn κ v d' := by
  simp only [coclosedVelocity, map_sub, orbitProduct_sub]
  abel

/-- The equation for the function and the velocity. -/
theorem IsExactPart.eq_coclosedVelocity (hκ : IsExactPart hT κ)
    {v f d E : FrameFields e.isFrame SpinorPair} (hv : extendedFunction e v = 0)
    (hf : extendedFunction e f = f)
    (hf0 : ∫ y, (extendedSection.symm ⇑f).1 y ∂frameVolume e.toFun = 0)
    (hd : d = freeOperator hn v + E + freeOperator hn f - orbitProduct hn f v) (hd0 : κ d = 0) :
    f = κ E ∧ d = freeOperator hn v + coclosedVelocity hn κ v E := by
  have h0 : ∫ y, (extendedSection.symm ⇑v).1 y ∂frameVolume e.toFun = 0 := by
    have h1 := coe_extendedFunction (e := e) (extendedSection.apply_symm_apply ⇑v).symm
    rw [hv, FrameFields.coe_zero, ← map_zero extendedSection] at h1
    rw [← congrArg Prod.fst (extendedSection.injective h1)]
    simp
  have h1 : f = κ E := by
    rw [hd, map_sub, map_add, map_add, hκ.apply_freeOperator v h0, hκ.apply_freeOperator f hf0, hv,
      hf, ← spinorPart_orbitProduct, hκ.apply_spinorPart, neg_zero, zero_add, sub_zero,
      ← sub_eq_add_neg, sub_eq_zero] at hd0
    exact hd0.symm
  refine ⟨h1, ?_⟩
  rw [hd, coclosedVelocity, ← h1]
  abel

variable [T2Space Y] [ConnectedSpace Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
include hu hu0

/-- **The velocity in Coulomb gauge** is continuous in every order from the second on. -/
theorem exists_coclosedVelocity_lift (hκ : IsExactPart hT κ) {n : ℕ} (hn2 : 2 ≤ n) :
    ∃ (D : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
        Completion (FrameFields e.isFrame SpinorPair))
      (E : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
        Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
          Completion (FrameFields e.isFrame SpinorPair)), ∀ v d,
      hT.embed n (coclosedVelocity hn κ v d) =
        D (hT.embed n d) - E (hT.embed n d) (hT.embed n v) := by
  obtain ⟨B, hB⟩ := exists_isOrbitProduct hu hu0 (hT := hT) hn2
  have h1 : hT.IsScaleBounded n n κ := by
    simpa using (hT.isScaleBounded_id n.le_succ).comp (hκ.isScaleBounded n)
  have h2 : hT.IsScaleBounded n n (freeOperator hn ∘ₗ κ) :=
    (hT.isScaleBounded_self n).comp (hκ.isScaleBounded n)
  refine ⟨.id ℝ _ + SolvableOperator.scaleMap h2, B ∘L SolvableOperator.scaleMap h1, fun v d => ?_⟩
  simp only [coclosedVelocity, map_add, map_sub, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, SolvableOperator.scaleMap_embed]
  rw [hB]
  rfl

omit [ConnectedSpace Y] in
/-- **The monopole equations** with co-closed slices: the component of the connection in the
direction of the time, and the velocity of the slices. -/
theorem IsExactPart.hasDerivAt_pairSection (hκ : IsExactPart hT κ) {q : Field Y → Field Y} {s : ℝ}
    {F : FrameFields e.isFrame SpinorPair → FrameFields e.isFrame SpinorPair}
    (hF : ∀ v, ⇑(F v) = extendedSection (rayField e.isFrame u q s (extendedSection.symm ⇑v)) +
      ⇑(freeOperator hn v)) {c : ℝ → Y → ℝ} {W : ℝ → Field Y} (hW : IsSmoothFamily W)
    (h0 : ∀ t, κ (pairSection e.isFrame (isSmoothField_slice hW t)) = 0) {t : ℝ}
    (hc : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (c t)) (hc0 : ∫ y, c t y ∂frameVolume e.toFun = 0)
    {r : FrameFields e.isFrame SpinorPair} (hr : ⇑r = extendedSection
      (0, gaugeVelocity e.isFrame u c W t + rayGradient e.isFrame u q s (W t))) :
    extendedSection (fun y => c t y / 2, 0) =
        ⇑(κ (r - F (pairSection e.isFrame (isSmoothField_slice hW t)))) ∧
      ∀ n, HasDerivAt (fun s => hT.embed n (pairSection e.isFrame (isSmoothField_slice hW s)))
        (hT.embed n (freeOperator hn (pairSection e.isFrame (isSmoothField_slice hW t)) +
          coclosedVelocity hn κ (pairSection e.isFrame (isSmoothField_slice hW t))
            (r - F (pairSection e.isFrame (isSmoothField_slice hW t))))) t := by
  have hj := isJetScale_freeOperator hu hu0 hn hT
  set v : ℝ → FrameFields e.isFrame SpinorPair := fun t =>
    pairSection e.isFrame (isSmoothField_slice hW t) with hv
  set d : FrameFields e.isFrame SpinorPair :=
    pairSection e.isFrame (isSmoothField_slice (isSmoothFamily_timeDeriv hW 1) t) with hd
  let f : FrameFields e.isFrame SpinorPair := .mk e.isFrame
    (extendedSection (fun y => c t y / 2, 0))
    (contMDiff_extendedSection ⟨hc.div_const 2, contMDiff_const, contMDiff_const⟩)
  have h1 (n : ℕ) : HasDerivAt (fun s => hT.embed n (v s)) (hT.embed n d) t :=
    hj.hasDerivAt_embed (isSmoothFamily_extendedSection_iff.2 ⟨contMDiff_const, hW⟩)
      (FurtherProofs.MonopoleKnot.hasDerivAt_pairSection hW t) n
  have h2 : κ d = 0 := by
    have h3 := (SolvableOperator.scaleMap (hκ.isScaleBounded 0)).hasFDerivAt.comp_hasDerivAt t
      (h1 0)
    simp only [Function.comp_def, SolvableOperator.scaleMap_embed, v, h0, map_zero] at h3
    exact hT.embed_injective 1 ((h3.unique (hasDerivAt_const t 0)).trans (map_zero _).symm)
  have h3 : extendedFunction e (v t) = 0 :=
    FrameFields.ext' ((coe_extendedFunction (w := (0, W t)) rfl).trans (map_zero extendedSection))
  have h4 : extendedSection.symm ⇑(v t) = (0, W t) := LinearEquiv.symm_apply_apply _ _
  have h5 : extendedSection.symm ⇑f = (fun y => c t y / 2, 0) := LinearEquiv.symm_apply_apply _ _
  have h6 : orbitAdjoint e.isFrame u 0 (W t) = 0 := by
    have h7 := congrArg (fun v : FrameFields e.isFrame SpinorPair => extendedSection.symm ⇑v)
      (hκ.extendedFunction_freeOperator (v t) (h0 t))
    have h8 : ⇑(freeOperator hn (v t)) =
        extendedSection (-pairHessian e.isFrame u (fun _ => 0) 0 (0, W t)) :=
      (coe_freeOperator hn rfl).trans (map_neg _ _).symm
    beta_reduce at h7
    rw [coe_extendedFunction h8, LinearEquiv.symm_apply_apply, FrameFields.coe_zero, map_zero] at h7
    exact neg_eq_zero.1 (congrArg Prod.fst h7)
  have h10 : ⇑(orbitProduct hn f (v t)) = extendedSection (0, 0, fun y =>
      (c t y / 2) • spinorSMul (direction e.isFrame u y) Complex.I ((W t).2 y)) := by
    rw [orbitProduct, FrameFields.coe_mk, h4, h5]
  have h11 : rayField e.isFrame u q s (0, W t) = (0, rayGradient e.isFrame u q s (W t)) := by
    refine Prod.ext (funext fun y => ?_) ?_
    · simp [rayField, h6]
    · exact (congrArg (_ + ·) orbitDirection_zero).trans (add_zero _)
  have h7 : d = freeOperator hn (v t) + (r - F (v t)) + freeOperator hn f -
      orbitProduct hn f (v t) := FrameFields.ext' (by
    rw [FrameFields.coe_sub, FrameFields.coe_add, FrameFields.coe_add, FrameFields.coe_sub, hr, hF,
      coe_freeOperator_function (hn := hn) (p := f) rfl, h4, h10, h11,
      add_comm (extendedSection (_, rayGradient _ _ _ _ _)), ← sub_sub, sub_right_comm,
      add_sub_cancel, ← map_sub, ← map_add, ← map_sub]
    refine congrArg extendedSection (Prod.ext (by simp) (Prod.ext
      (funext fun y => funext fun k => ?_) (funext fun y => ?_)))
    · simp [gaugeVelocity, orbitDirection]
    · simp [gaugeVelocity, orbitDirection, spinorSMul])
  obtain ⟨h8, h9⟩ := hκ.eq_coclosedVelocity h3 (f := f)
    (FrameFields.ext' (coe_extendedFunction (v := f) rfl))
    (by rw [h5, integral_div, hc0, zero_div]) h7 h2
  exact ⟨congrArg (fun v : FrameFields e.isFrame SpinorPair => ⇑v) h8,
    fun n => by rw [← h9]; exact h1 n⟩

/-- **Solutions of the monopole equations**: the sections which follow the vector field. -/
theorem IsExactPart.isCylinderMonopole (hκ : IsExactPart hT κ) {q : Field Y → Field Y} {s : ℝ}
    (hs : 0 ≤ s) {F : FrameFields e.isFrame SpinorPair → FrameFields e.isFrame SpinorPair}
    (hF : ∀ v, ⇑(F v) = extendedSection (rayField e.isFrame u q s (extendedSection.symm ⇑v)) +
      ⇑(freeOperator hn v)) {N : ℕ → Completion (FrameFields e.isFrame SpinorPair) →
        Completion (FrameFields e.isFrame SpinorPair)} (hN : ∀ n, ContDiff ℝ ∞ (N n))
    (hNF : ∀ n v, N n (hT.embed (n + 2) v) = hT.embed (n + 2) (F v))
    {w : ℝ → FrameFields e.isFrame SpinorPair} (hw : ∀ n, ContDiff ℝ ∞ fun t => hT.embed n (w t))
    (hw' : ∀ n t, HasDerivAt (fun s => hT.embed n (w s))
      (hT.embed n (freeOperator hn (w t) - coclosedVelocity hn κ (w t) (F (w t)))) t)
    (h0 : ∀ t, extendedFunction e (w t) = 0) (hκ0 : ∀ t, κ (w t) = 0)
    (hne : ∃ t, (extendedSection.symm ⇑(w t)).2.2 ≠ 0) :
    IsCylinderMonopole e.isFrame u q ⟨fun t y => -2 * (extendedSection.symm ⇑(κ (F (w t)))).1 y,
      fun t => (extendedSection.symm ⇑(w t)).2, s⟩ := by
  have hj := isJetScale_freeOperator hu hu0 hn hT
  have hs' := hasSmoothCore_freeOperator hu hu0 hn hT
  set c : ℝ → Y → ℝ := fun t y => -2 * (extendedSection.symm ⇑(κ (F (w t)))).1 y with hcF
  set W : ℝ → Field Y := fun t => (extendedSection.symm ⇑(w t)).2
  have hW : IsSmoothFamily W := (isSmoothFamily_triple ((hj.isSmoothFamily_iff hs').2 hw)).2
  have hb (n : ℕ) : hT.IsScaleBounded (n + 2) n κ :=
    (hT.isScaleBounded_id (n.le_add_right 3)).comp (hκ.isScaleBounded (n + 2))
  have hc : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => c p.1 p.2 := by
    refine contMDiff_const.mul (isSmoothFamily_triple ((hj.isSmoothFamily_iff
      (p := fun t => κ (F (w t))) hs').2 fun n => ?_)).1
    have h1 (t : ℝ) : hT.embed n (κ (F (w t))) =
        SolvableOperator.scaleMap (hb n) (N n (hT.embed (n + 2) (w t))) := by
      rw [hNF, SolvableOperator.scaleMap_embed]
    simp only [h1]
    exact (ContinuousLinearMap.contDiff _).comp ((hN n).comp (hw (n + 2)))
  refine ⟨hc, hW, hs, hne, fun t => eq_neg_of_add_eq_zero_left ?_⟩
  have hw0 (t : ℝ) : extendedSection.symm ⇑(w t) = (0, W t) := by
    have h1 := congrArg (fun v : FrameFields e.isFrame SpinorPair => extendedSection.symm ⇑v) (h0 t)
    beta_reduce at h1
    rw [coe_extendedFunction (extendedSection.apply_symm_apply _).symm,
      LinearEquiv.symm_apply_apply, FrameFields.coe_zero, map_zero] at h1
    exact Prod.ext (congrArg Prod.fst h1 :) rfl
  have h1 (t : ℝ) : pairSection e.isFrame (isSmoothField_slice hW t) = w t := FrameFields.ext' (by
    conv_rhs => rw [← extendedSection.apply_symm_apply ⇑(w t), hw0]
    rfl)
  -- the residual of the equations
  have hr : IsSmoothField
      (gaugeVelocity e.isFrame u c W t + rayGradient e.isFrame u q s (W t)) := by
    have h2 := (isSmoothExtended_symm (F (w t) - freeOperator hn (w t)).contMDiff).2
    rw [FrameFields.coe_sub, hF, add_sub_cancel_right, LinearEquiv.symm_apply_apply, rayField, hw0,
      orbitDirection_zero, add_zero] at h2
    have h3 := isSmoothField_slice (isSmoothFamily_gaugeVelocity e.isFrame hn hc hW) t
    exact ⟨h3.1.add h2.1, h3.2.add h2.2⟩
  set r : FrameFields e.isFrame SpinorPair := pairSection e.isFrame hr
  obtain ⟨h2, h3⟩ := hκ.hasDerivAt_pairSection hu hu0 hF hW (fun t => by rw [h1, hκ0]) (c := c)
    (t := t) (hc.comp (contMDiff_const.prodMk contMDiff_id)) (by
      rw [integral_const_mul, hκ.integral_eq_zero, mul_zero]) (r := r) rfl
  simp only [h1] at h2 h3
  have h4 : κ r = 0 := by
    have h5 : ⇑(κ (F (w t))) = extendedSection ((extendedSection.symm ⇑(κ (F (w t)))).1, 0) := by
      conv_lhs => rw [← hκ.extendedFunction_apply]
      exact coe_extendedFunction (extendedSection.apply_symm_apply _).symm
    refine FrameFields.ext' ?_
    rw [map_sub, FrameFields.coe_sub, h5, eq_sub_iff_add_eq, ← map_add] at h2
    refine h2.symm.trans ((congrArg extendedSection (Prod.ext (funext fun y => ?_)
      (add_zero _))).trans (map_zero _))
    simp only [hcF, Prod.fst_add, Pi.add_apply, Pi.zero_apply, Prod.fst_zero]
    ring
  have h5 : r = 0 := by
    have h6 := hT.embed_injective 0 ((h3 0).unique (hw' 0 t))
    have h7 := orbitProduct_sub (hn := hn) 0 0 (w t)
    rw [sub_self, sub_self] at h7
    rw [coclosedVelocity_sub, ← add_sub_assoc, sub_left_inj, add_eq_left, coclosedVelocity, h4,
      map_zero, add_zero, h7, sub_zero] at h6
    exact h6
  have h6 := congrArg (fun v : FrameFields e.isFrame SpinorPair => extendedSection.symm ⇑v) h5
  exact congrArg Prod.snd ((LinearEquiv.symm_apply_apply extendedSection _).symm.trans
    (h6.trans (map_zero _)))

end MonopoleFloer
