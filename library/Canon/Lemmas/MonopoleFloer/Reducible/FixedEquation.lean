/-
Generic perturbations make the monopoles in a global gauge regular where the family detects them.
-/
import Canon.Lemmas.MonopoleFloer.PairValue
import Canon.Lemmas.MonopoleFloer.Reducible.DetectedZeros
import Canon.Lemmas.FurtherProofs.PropertyP.End.LayerFrame

/-!
# The monopoles in a global gauge

Let `χ` be a spinor on a closed three-manifold.  The gauge fixing `div a / 2 + ∫ ⟨i χ, Φ⟩ = 0` makes
the equation of monopoles elliptic, and its linearisation with the formal adjoint of the gauge
fixing is symmetric.  For generic parameters of a family of tame perturbations it has no kernel at
the monopoles where the family detects the kernel.

## Main definitions

* `MonopoleFloer.fixingAdjoint he u χ`: the gauge fixing.
* `MonopoleFloer.fixingDirection he u χ`: its formal adjoint.

## Main result

* `MonopoleFloer.exists_isGδ_of_fixed`: generic perturbations.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Module UniformSpace
open FarTopology.InstantonClosed (FrameFields jetNorm_nonneg)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction spinorSMul contMDiff_direction)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

section Terms

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  {hT : SolvableOperator T}

/-- A smooth term between symmetric bounded operators, with another one added, is smooth. -/
theorem isSmoothTerm_neg_conj_add {K : S → End ℝ S} (hK : IsSmoothTerm hT K) {P L : End ℝ S}
    (hP : P ∈ adjointableTerms hT) (hP' : P.IsSymmetric) (hL : L ∈ adjointableTerms hT)
    (hL' : L.IsSymmetric) : IsSmoothTerm hT fun w => -(P * K w * P + L) where
  isSymmetric w v v' := by
    simp only [LinearMap.neg_apply, LinearMap.add_apply, Module.End.mul_apply, inner_neg_left,
      inner_neg_right, inner_add_left, inner_add_right, hP' _ v', hK.isSymmetric w _ (P v'), hL' v,
      hP' v]
  exists_lift n hn := by
    obtain ⟨Λ, hΛ, h⟩ := hK.exists_lift n hn
    obtain ⟨P', hPn, -⟩ := hP
    obtain ⟨L', hLn, -⟩ := hL
    refine ⟨fun x => -(SolvableOperator.scaleMap (hPn n).1 ∘L Λ x ∘L
      SolvableOperator.scaleMap (hPn n).1 + SolvableOperator.scaleMap (hLn n).1),
      ((contDiff_const.clm_comp (hΛ.clm_comp contDiff_const)).add contDiff_const).neg,
      fun w v => ?_⟩
    simp [SolvableOperator.scaleMap_embed, h]

end Terms

section Fixing

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x) (χ : Y → ℍ[ℝ])

/-- The gauge fixing `(b, ψ) ↦ div b / 2 + ∫ ⟨i χ, ψ⟩`. -/
def fixingAdjoint (h : Field Y) (y : Y) : ℝ :=
  orbitAdjoint he u 0 h y +
    ∫ z, ⟪spinorSMul (direction he u z) Complex.I (χ z), h.2 z⟫ ∂frameVolume e

/-- The formal adjoint `f ↦ (-2 df, (∫ f) i χ)` of the gauge fixing. -/
def fixingDirection (f : Y → ℝ) : Field Y :=
  orbitDirection he u 0 f + (∫ z, f z ∂frameVolume e) •
    ((0, fun y => spinorSMul (direction he u y) Complex.I (χ y)) : Field Y)

/-- The formal adjoint takes zero to zero. -/
theorem fixingDirection_zero : fixingDirection he u χ 0 = 0 := by
  simp [fixingDirection, orbitDirection_zero]

/-- The linearisation at the pair `x` of the equation of monopoles with the gauge fixing. -/
def fixedHessian (q : Field Y → Field Y) (x : Field Y) (w : Extended Y) : Extended Y :=
  (fixingAdjoint he u χ w.2,
    fieldDerivative (gradient he u q) ![w.2] x + fixingDirection he u χ w.1)

end Fixing

section Gradient

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}

variable (e) in
/-- The projection to the sections of pairs of a one-form and a spinor. -/
def pairProjection : End ℝ (FrameFields e.isFrame SpinorPair) :=
  fieldMul e (Z := fun _ => pairValue) contMDiff_const

variable (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)) (hq : IsSmoothMap q)

/-- The values of the projection. -/
theorem coe_pairProjection (v : FrameFields e.isFrame SpinorPair) :
    ⇑(pairProjection e v) = extendedSection (0, (extendedSection.symm ⇑v).2) :=
  rfl

/-- The part of the extended Hessian on pairs is the derivative of the gradient. -/
theorem coe_pairProjection_mul_sliceOperator {x : Field Y} (hx : IsSmoothField x)
    (v : FrameFields e.isFrame SpinorPair) :
    ⇑((pairProjection e * sliceOperator hn hq hx * pairProjection e) v) = extendedSection
      (0, fieldDerivative (gradient e.isFrame u q) ![(extendedSection.symm ⇑v).2] x) := by
  have h1 : ⇑(sliceOperator hn hq hx (pairProjection e v)) = extendedSection
      (pairHessian e.isFrame u q x (0, (extendedSection.symm ⇑v).2)) := by
    rw [coe_sliceOperator, coe_pairProjection, LinearEquiv.symm_apply_apply]
  rw [Module.End.mul_apply, Module.End.mul_apply, coe_pairProjection, h1,
    LinearEquiv.symm_apply_apply, pairHessian, orbitDirection_zero, add_zero]

/-- The gradient at the pair of a section, as a section. -/
def gradientSection (w : FrameFields e.isFrame SpinorPair) : FrameFields e.isFrame SpinorPair :=
  .mk e.isFrame (extendedSection (0, gradient e.isFrame u q (extendedSection.symm ⇑w).2))
    (contMDiff_extendedSection ⟨contMDiff_const,
      isSmoothField_apply (isSmoothMap_gradient hn hq) (isSmoothExtended_symm w.contMDiff).2⟩)

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]

/-- The projection is symmetric. -/
theorem isSymmetric_pairProjection : (pairProjection e).IsSymmetric := fun v w => by
  rw [FrameFields.inner_def, FrameFields.inner_def]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have h1 := inner_extendedSection (0, (extendedSection.symm ⇑v).2) (extendedSection.symm ⇑w) y
  have h2 := inner_extendedSection (extendedSection.symm ⇑v) (0, (extendedSection.symm ⇑w).2) y
  rw [LinearEquiv.apply_symm_apply] at h1 h2
  refine h1.trans (.trans ?_ h2.symm)
  simp

section Fixing

variable {χ : Y → ℍ[ℝ]} (hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ χ)

/-- The terms of rank one in the gauge fixing and its formal adjoint. -/
def fixingTerm : End ℝ (FrameFields e.isFrame SpinorPair) :=
  let f : FrameFields e.isFrame SpinorPair := .mk e.isFrame (extendedSection (1, 0))
    (contMDiff_extendedSection ⟨contMDiff_const, contMDiff_const, contMDiff_const⟩)
  let g : FrameFields e.isFrame SpinorPair := .mk e.isFrame
    (extendedSection (0, 0, fun y => spinorSMul (direction e.isFrame u y) Complex.I (χ y)))
    (contMDiff_extendedSection ⟨contMDiff_const, contMDiff_const,
      contMDiff_spinorSMul hn contMDiff_const hχ⟩)
  (innerₛₗ ℝ g).smulRight f + (innerₛₗ ℝ f).smulRight g

/-- The terms of rank one are symmetric. -/
theorem isSymmetric_fixingTerm : (fixingTerm hn hχ).IsSymmetric := fun v w => by
  simp only [fixingTerm, LinearMap.add_apply, LinearMap.smulRight_apply, innerₛₗ_apply_apply,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm v, real_inner_comm v]
  ring

/-- **The linear part** of the equations with the gauge fixing. -/
theorem coe_freeOperator_sub (v : FrameFields e.isFrame SpinorPair) :
    ⇑(freeOperator (he := e.isFrame) hn v - ((pairProjection e * freeOperator hn *
      pairProjection e + fixingTerm hn hχ) v)) = -extendedSection
        (fixingAdjoint e.isFrame u χ (extendedSection.symm ⇑v).2,
          fixingDirection e.isFrame u χ (extendedSection.symm ⇑v).1) := by
  have h0 : IsSmoothField (0 : Field Y) := ⟨contMDiff_const, contMDiff_const⟩
  set w := extendedSection.symm ⇑v
  have hw : ⇑v = extendedSection w := (LinearEquiv.apply_symm_apply _ _).symm
  have h1 : ⇑(freeOperator (he := e.isFrame) hn v) =
      -extendedSection (pairHessian e.isFrame u (fun _ => 0) 0 w) := rfl
  have h2 : ⇑((pairProjection e * freeOperator hn * pairProjection e) v) =
      -extendedSection (0, fieldDerivative (gradient e.isFrame u fun _ => 0) ![w.2] 0) := by
    rw [← coe_pairProjection_mul_sliceOperator hn isSmoothMap_zero h0, freeOperator, mul_neg,
      neg_mul]
    rfl
  have h3 : ⇑(fixingTerm hn hχ v) = extendedSection
      (fun _ => ∫ z, ⟪spinorSMul (direction e.isFrame u z) Complex.I (χ z), w.2.2 z⟫
        ∂frameVolume e.toFun, (∫ z, w.1 z ∂frameVolume e.toFun) •
          ((0, fun y => spinorSMul (direction e.isFrame u y) Complex.I (χ y)) : Field Y)) := by
    simp only [fixingTerm, LinearMap.add_apply, LinearMap.smulRight_apply, innerₛₗ_apply_apply,
      FrameFields.inner_def, FrameFields.coe_add, FrameFields.coe_smul, FrameFields.coe_mk, hw,
      inner_extendedSection]
    rw [← map_smul, ← map_smul, ← map_add]
    refine congrArg _ (Prod.ext (funext fun y => ?_) ?_) <;> simp
  rw [FrameFields.coe_sub, LinearMap.add_apply, FrameFields.coe_add, h1, h2, h3]
  simp only [← map_neg, ← map_add, ← map_sub]
  refine congrArg _ (Prod.ext (funext fun y => ?_) ?_)
  · simp [pairHessian, fixingAdjoint]
    ring
  · simp only [pairHessian, fixingDirection, Prod.snd_sub, Prod.snd_add, Prod.snd_neg]
    abel

end Fixing

variable {T : End ℝ (FrameFields e.isFrame SpinorPair)} {hT : SolvableOperator T}

/-- **The derivative of the gradient** in every order. -/
theorem hasDerivAt_gradientSection (h : IsJetScale hT) (n : ℕ)
    (w v : FrameFields e.isFrame SpinorPair) :
    HasDerivAt (fun t : ℝ => hT.embed n (gradientSection hn hq (w + t • v)))
      (hT.embed n ((pairProjection e * sliceOperator hn hq (isSmoothExtended_symm w.contMDiff).2 *
        pairProjection e) v)) 0 := by
  have hw := (isSmoothExtended_symm w.contMDiff).2
  have hv := (isSmoothExtended_symm v.contMDiff).2
  have hg := isSmoothMap_gradient hn hq
  have h1 (t : ℝ) : ⇑(gradientSection hn hq (w + t • v)) = extendedSection (0,
      gradient e.isFrame u q ((extendedSection.symm ⇑w).2 + t • (extendedSection.symm ⇑v).2)) := by
    simp only [gradientSection, FrameFields.coe_mk, FrameFields.coe_add, FrameFields.coe_smul,
      map_add, map_smul, Prod.snd_add, Prod.smul_snd]
  refine h.hasDerivAt_embed ?_ (fun y => ?_) n
  · simp only [h1]
    exact isSmoothFamily_extendedSection_iff.2
      ⟨contMDiff_const, hg.isSmoothFamily (isSmoothFamily_add_smul hw hv)⟩
  · simp only [h1, coe_pairProjection_mul_sliceOperator]
    have h2 := hg.hasDerivAt_line hw hv y
    exact extendedValue.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_const _ _).prodMk (h2.1.prodMk h2.2))

end Gradient

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {Q : TameFamily he u E}

/-- **Generic perturbations**: the linearised equation has no kernel at the monopoles in the global
gauge where the family detects the kernel. -/
theorem exists_isGδ_of_fixed [CompleteSpace E] [SecondCountableTopology E]
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
    {χ : Y → ℍ[ℝ]} (hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ χ) {C : Set (E × Field Y)}
    (h0 : ∀ s ∈ C, IsSmoothField s.2 ∧ gradient he u (q + Q.map s.1) s.2 = 0 ∧
      fixingAdjoint he u χ s.2 = 0)
    (hC : ∀ s ∈ C, ∃ w, IsSmoothExtended w ∧ w ≠ 0 ∧
      fixedHessian he u χ (q + Q.map s.1) s.2 w = 0)
    (hd : ∀ s ∈ C, ∀ w, IsSmoothExtended w → fixedHessian he u χ (q + Q.map s.1) s.2 w = 0 →
      (∀ δ, fieldInner e (Q.map δ s.2) w.2 = 0) → w = 0) :
    ∃ G : Set E, IsGδ G ∧ Dense G ∧ ∀ s ∈ C, s.1 ∉ G := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  have hn := contMDiff_direction e.isFrame u hu hu0
  set T : End ℝ (FrameFields e.isFrame SpinorPair) := freeOperator hn
  have hT : SolvableOperator T := solvableOperator_freeOperator hu hu0 hn
  have h := isJetScale_freeOperator hu hu0 hn hT
  have hq' (ε : E) := isTame_add hu hu0 hq (Q.isTame ε)
  set P := pairProjection e
  set L := P * T * P + fixingTerm hn hχ
  have hP : P ∈ adjointableTerms hT := fieldMul_mem_adjointableTerms h contMDiff_const
  have hL : fixingTerm hn hχ ∈ adjointableTerms hT :=
    add_mem (smulRight_mem_adjointableTerms _ _) (smulRight_mem_adjointableTerms _ _)
  let x (w : FrameFields e.isFrame SpinorPair) : Field Y := (extendedSection.symm ⇑w).2
  have hx (w : FrameFields e.isFrame SpinorPair) : IsSmoothField (x w) :=
    (isSmoothExtended_symm w.contMDiff).2
  let A (w : FrameFields e.isFrame SpinorPair) : E →ₗ[ℝ] FrameFields e.isFrame SpinorPair :=
    { toFun := fun δ => .mk e.isFrame (extendedSection (0, Q.map δ (x w)))
        (contMDiff_extendedSection
          ⟨contMDiff_const, isSmoothField_apply (Q.isTame δ).smooth (hx w)⟩)
      map_add' := fun δ δ' => FrameFields.ext' (by
        rw [FrameFields.coe_add, FrameFields.coe_mk, FrameFields.coe_mk, FrameFields.coe_mk,
          ← map_add, map_add]
        exact congrArg extendedSection (Prod.ext (add_zero _).symm rfl))
      map_smul' := fun c δ => FrameFields.ext' (by
        rw [FrameFields.coe_smul, FrameFields.coe_mk, FrameFields.coe_mk, RingHom.id_apply,
          ← map_smul, map_smul]
        exact congrArg extendedSection (Prod.ext (smul_zero _).symm rfl)) }
  have hTL {w g : FrameFields e.isFrame SpinorPair} {y : Field Y}
      (hg : ⇑g = extendedSection (0, y)) : ⇑(T w - (g + L w)) = -extendedSection
        (fixingAdjoint e.isFrame u χ (x w),
          y + fixingDirection e.isFrame u χ (extendedSection.symm ⇑w).1) := by
    rw [sub_add_eq_sub_sub_swap, FrameFields.coe_sub, coe_freeOperator_sub hn hχ w, hg, ← neg_add',
      ← map_add]
    exact congrArg (fun z => -extendedSection z) (Prod.ext (add_zero _) (add_comm _ _))
  have hPL (ε : E) (w : FrameFields e.isFrame SpinorPair) :
      P * pairTerm hn (hq' ε).isSmoothMap w * P + fixingTerm hn hχ =
        P * sliceOperator hn (hq' ε).isSmoothMap (hx w) * P + L := by
    rw [pairTerm, mul_add, add_mul, add_assoc]
  obtain ⟨G, hG, hGd, hGC⟩ := exists_isGδ_of_detected (hT := hT)
    (hasSmoothCore_freeOperator hu hu0 hn hT)
    (Z := fun ε w => -(gradientSection hn (hq' ε).isSmoothMap w + L w))
    (K := fun ε w => -(P * pairTerm hn (hq' ε).isSmoothMap w * P + fixingTerm hn hχ))
    (A := fun w => -A w)
    (fun ε => isSmoothTerm_neg_conj_add (isSmoothTerm_pairTerm hu hu0 hn (hq' ε) hT) hP
      isSymmetric_pairProjection hL (isSymmetric_fixingTerm hn hχ))
    (fun ε w v => by
      have h1 := hasDerivAt_gradientSection hn (hq' ε).isSmoothMap h 2 w v
      have h2 := ((hasDerivAt_id (0 : ℝ)).smul_const (hT.embed 2 (L v))).const_add
        (hT.embed 2 (L w))
      rw [one_smul] at h2
      refine ((h1.add h2).neg.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun t => ?_)
      · rw [hPL, ← map_add, ← map_neg]
        rfl
      · simp only [Pi.neg_apply, Pi.add_apply, map_neg, map_add, map_smul, id])
    (fun ε δ w => by
      rw [LinearMap.neg_apply, ← neg_add, add_right_comm]
      refine congrArg (fun z => -(z + L w)) (FrameFields.ext' ?_)
      rw [FrameFields.coe_add]
      refine .trans ?_ (extendedSection.map_add _ _)
      refine congrArg extendedSection (Prod.ext (add_zero _).symm ?_)
      show gradient e.isFrame u (q + Q.map (ε + δ)) (x w) =
        gradient e.isFrame u (q + Q.map ε) (x w) + Q.map δ (x w)
      rw [gradient_eq_add _ _ (q + Q.map (ε + δ)), gradient_eq_add _ _ (q + Q.map ε), map_add,
        Pi.add_apply, Pi.add_apply, Pi.add_apply, add_assoc, add_assoc])
    (fun w => by
      obtain ⟨C₁, h1⟩ := h.exists_norm_embed_le 2
      obtain ⟨C₂, h2⟩ := exists_jetNorm_extendedSection_le e.isFrame 2
      obtain ⟨C₃, h3⟩ := Q.exists_pathNormNat_le 2 (fun _ => x w) (isSmoothFamily_const (hx w))
      refine ⟨|C₁| * (|C₂| * C₃), fun δ => ?_⟩
      rw [LinearMap.neg_apply, map_neg, norm_neg, mul_assoc, mul_assoc]
      exact (h1 _).trans (mul_le_mul (le_abs_self _) ((h2 _ (isSmoothField_apply (Q.isTame δ).smooth
        (hx w))).trans (mul_le_mul (le_abs_self _) ((pathNormNat_const 2 _).symm.trans_le (h3 δ))
          (Real.sqrt_nonneg _) (abs_nonneg _))) (jetNorm_nonneg _ _) (abs_nonneg _)))
    (C := {s | (s.1, x s.2) ∈ C ∧ (extendedSection.symm ⇑s.2).1 = 0})
    (fun s hs => by
      obtain ⟨-, hg, hf⟩ := h0 _ hs.1
      rw [← sub_eq_add_neg]
      refine FrameFields.ext' ((hTL rfl).trans ?_)
      rw [hs.2, fixingDirection_zero, hg, hf, add_zero]
      exact neg_eq_zero.2 extendedSection.map_zero)
    (fun s hs => by
      obtain ⟨w, hw, hw0, hwk⟩ := hC _ hs.1
      refine ⟨.mk e.isFrame _ (contMDiff_extendedSection hw), fun h => hw0 ?_, ?_⟩
      · exact (map_eq_zero_iff _ extendedSection.injective).1 (congrArg DFunLike.coe h)
      · rw [LinearMap.neg_apply, ← sub_eq_add_neg, hPL, LinearMap.add_apply]
        refine FrameFields.ext' ((hTL (coe_pairProjection_mul_sliceOperator hn _ _ _)).trans ?_)
        simp only [x, FrameFields.coe_mk, LinearEquiv.symm_apply_apply]
        exact neg_eq_zero.2 ((congrArg extendedSection hwk).trans extendedSection.map_zero))
    (fun s hs k hk hkA => by
      refine FrameFields.ext' ((map_eq_zero_iff _ extendedSection.symm.injective).1
        (hd _ hs.1 _ (isSmoothExtended_symm k.contMDiff) ?_ fun δ => ?_))
      · rw [LinearMap.neg_apply, ← sub_eq_add_neg, hPL, LinearMap.add_apply] at hk
        have h1 := (hTL (coe_pairProjection_mul_sliceOperator hn (hq' s.1).isSmoothMap (hx s.2)
          k)).symm.trans (congrArg DFunLike.coe hk)
        exact (map_eq_zero_iff _ extendedSection.injective).1 (neg_eq_zero.1 h1)
      · have h1 := hkA δ
        rw [LinearMap.neg_apply, inner_neg_left, neg_eq_zero, FrameFields.inner_def] at h1
        refine .trans (integral_congr_ae (ae_of_all _ fun y => ?_)) h1
        have h2 := inner_extendedSection (0, Q.map δ (x s.2)) (extendedSection.symm ⇑k) y
        rw [LinearEquiv.apply_symm_apply] at h2
        exact (h2.trans (by simp)).symm)
  refine ⟨G, hG, hGd, fun s hs => ?_⟩
  refine hGC (s.1, .mk e.isFrame (extendedSection (0, s.2))
    (contMDiff_extendedSection ⟨contMDiff_const, (h0 s hs).1⟩)) ?_
  simpa [x] using hs

end MonopoleFloer
