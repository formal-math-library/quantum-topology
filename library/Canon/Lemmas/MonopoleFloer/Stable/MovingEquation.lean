/-
The equation of monopoles for one frame on the fields of another one.
-/
import Canon.Lemmas.MonopoleFloer.Stable.Monopoles
import Canon.Lemmas.MonopoleFloer.Stable.MovingOperator

/-!
# The equation of monopoles for a moving frame

Two frames stand for two metrics of a closed three-manifold with the same spinors, and the field of
the spin-c structure has the same components in both.  On the sections over one frame the equation
of monopoles for the other one, in the global gauge of a spinor, is the free operator of the other
frame plus a term that changes only by a constant and by terms of rank one.

## Main definition and results

* `MonopoleFloer.densityTerm`: the terms of rank one.
* `MonopoleFloer.coe_movedOperator_add`, `MonopoleFloer.coe_movedOperator_add_fixedTerm`: the
  equation and its linearisation.
* `MonopoleFloer.isSmoothFamilyTerm_densityTerm`, `MonopoleFloer.isSmoothFamily_gradient_zero`: the
  terms of rank one and the constants are smooth in the time.
-/

open scoped ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory Module UniformSpace FurtherProofs.MonopoleKnot
open FarTopology.InstantonClosed (FrameFields jetNorm_nonneg)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction spinorSMul contMDiff_direction)

noncomputable section

namespace MonopoleFloer

section Product

variable {S P : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  [NormedAddCommGroup P] [NormedSpace ℝ P] {hT : SolvableOperator T}

/-- Products with a smooth family of vectors are smooth terms. -/
private theorem isSmoothFamilyTerm_inner_smul {p : P → S}
    (hp : ContDiff ℝ ∞ fun t => hT.embed 0 (p t)) (a : S) :
    IsSmoothFamilyTerm hT fun t w => ⟪p t, w⟫ • a := fun n _ => by
  refine ⟨fun x => ⟪hT.embed 0 (p x.1), (hT.inclusion ^ n) x.2⟫ • hT.embed n a,
    ((hp.comp contDiff_fst).inner ℝ ((hT.inclusion ^ n).contDiff.comp contDiff_snd)).smul
      contDiff_const, fun t w => ?_⟩
  beta_reduce
  rw [map_smul, FarTopology.InstantonClosed.Cylinder.inclusion_pow_embed_self, hT.embed_zero,
    Completion.inner_coe]

end Product

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

section Gradient

variable {e f : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ}
  {u v : (x : Y) → TangentSpace (𝓡 3) x} (huv : direction hf v = direction he u)

include huv

/-- The gradients for two frames differ by terms that are affine in the pair. -/
theorem gradient_sub_gradient {x : Field Y} (hx : IsSmoothField x) :
    gradient hf v (fun _ => 0) x - gradient he u (fun _ => 0) x =
      gradient hf v (fun _ => 0) 0 - gradient he u (fun _ => 0) 0 +
        (fieldDerivative (gradient hf v fun _ => 0) ![x] 0 -
          fieldDerivative (gradient he u fun _ => 0) ![x] 0) := by
  have h0 : IsSmoothField (0 : Field Y) := ⟨contMDiff_const, contMDiff_const⟩
  have hQ : quadraticPart hf v x = quadraticPart he u x := by rw [quadraticPart, quadraticPart, huv]
  rw [fieldDerivative_gradient_eq_sub h0 hx, fieldDerivative_gradient_eq_sub h0 hx, hQ, zero_add]
  abel

/-- The derivatives of the gradients for two frames differ by the same operator at all pairs. -/
theorem fieldDerivative_gradient_sub (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    {x h : Field Y} (hx : IsSmoothField x) (hh : IsSmoothField h) :
    fieldDerivative (gradient hf v fun _ => 0) ![h] x -
        fieldDerivative (gradient he u fun _ => 0) ![h] x =
      fieldDerivative (gradient hf v fun _ => 0) ![h] 0 -
        fieldDerivative (gradient he u fun _ => 0) ![h] 0 := by
  have h0 : IsSmoothField (0 : Field Y) := ⟨contMDiff_const, contMDiff_const⟩
  have hxh : IsSmoothField (x + h) := ⟨hx.1.add hh.1, hx.2.add hh.2⟩
  have hQ : quadraticPart hf v h = quadraticPart he u h := by rw [quadraticPart, quadraticPart, huv]
  have h1 := gradient_sub_gradient huv hxh
  rw [(isSmoothMap_gradient (huv ▸ hn) isSmoothMap_zero).fieldDerivative_add h0 hx hh,
    (isSmoothMap_gradient hn isSmoothMap_zero).fieldDerivative_add h0 hx hh] at h1
  rw [fieldDerivative_gradient_eq_sub hx hh, fieldDerivative_gradient_eq_sub hx hh, hQ]
  have h2 := gradient_sub_gradient huv hx
  linear_combination (norm := abel) h1 - h2

end Gradient

section Time

variable {f : ℝ → Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {hf : ∀ t, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (f t) univ}
  {u : ℝ → (y : Y) → TangentSpace (𝓡 3) y} {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  (hA : ∀ i j, ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞
    fun p : ℝ × Y => frameMatrix he (f p.1) p.2 i j)
  (hn : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞
    fun p : ℝ × Y => direction (hf p.1) (u p.1) p.2)

include hA hn

/-- The gradients at zero for a smooth path of frames are smooth. -/
theorem isSmoothFamily_gradient_zero :
    IsSmoothFamily fun t => gradient (hf t) (u t) (fun _ => 0) 0 := by
  have h1 (i : Fin 3) := SeibergWitten.contMDiff_frameDeriv_family' he hA i
    (F := fun t => direction (hf t) (u t)) hn
  have h2 (i : Fin 3) : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p : ℝ × Y =>
      direction (hf p.1) (u p.1) p.2 i := contMDiff_pi_space.1 hn i
  have h3 (i j : Fin 3) : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p : ℝ × Y =>
      frameDeriv (f p.1) i (direction (hf p.1) (u p.1)) p.2 j := contMDiff_pi_space.1 (h1 i) j
  refine ⟨contMDiff_pi_space.2 fun k => ?_, contMDiff_const (c := (0 : ℍ[ℝ])) |>.congr fun p => ?_⟩
  · have h4 : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p : ℝ × Y =>
        direction (hf p.1) (u p.1) p.2 ⬝ᵥ crossProduct
          (frameDeriv (f p.1) (k + 1) (direction (hf p.1) (u p.1)) p.2)
          (frameDeriv (f p.1) (k + 2) (direction (hf p.1) (u p.1)) p.2) := by
      simp only [dotProduct, Fin.sum_univ_three, cross_apply, Matrix.cons_val]
      exact (((h2 0).mul (((h3 _ 1).mul (h3 _ 2)).sub ((h3 _ 2).mul (h3 _ 1)))).add ((h2 1).mul
        (((h3 _ 2).mul (h3 _ 0)).sub ((h3 _ 0).mul (h3 _ 2))))).add ((h2 2).mul
          (((h3 _ 0).mul (h3 _ 1)).sub ((h3 _ 1).mul (h3 _ 0))))
    refine h4.neg.congr fun p => ?_
    simp [gradient, starCurvature, SeibergWitten.curvature, SeibergWitten.quadratic,
      SeibergWitten.spinorInner, SeibergWitten.clifford, SeibergWitten.spinorSMul,
      frameDeriv_fun_const]
  · have h4 (i : Fin 3) : frameDeriv (f p.1) i (0 : Y → ℍ[ℝ]) p.2 = 0 :=
      frameDeriv_fun_const _ _ 0 _
    simp [gradient, diracOperator, SeibergWitten.dirac, SeibergWitten.spinorDeriv,
      SeibergWitten.clifford, h4]

end Time

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] {o : Manifold.Orientation (𝓡 3) Y}
  {e : OrientedFrame o} {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)) {χ : Y → ℍ[ℝ]}
  (hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ χ)

/-- The terms of rank one in the gauge fixing and its formal adjoint, for a density. -/
def densityTerm {σ : Y → ℝ} (hσ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ σ) :
    End ℝ (FrameFields e.isFrame SpinorPair) :=
  let a : FrameFields e.isFrame SpinorPair := .mk e.isFrame (extendedSection (1, 0))
    (contMDiff_extendedSection ⟨contMDiff_const, contMDiff_const, contMDiff_const⟩)
  let b : FrameFields e.isFrame SpinorPair := .mk e.isFrame
    (extendedSection (0, 0, fun y => spinorSMul (direction e.isFrame u y) Complex.I (χ y)))
    (contMDiff_extendedSection ⟨contMDiff_const, contMDiff_const,
      contMDiff_spinorSMul hn contMDiff_const hχ⟩)
  (innerₛₗ ℝ (.mk e.isFrame (fun y => σ y • b y) (hσ.smul b.contMDiff))).smulRight a +
    (innerₛₗ ℝ (.mk e.isFrame (fun y => σ y • a y) (hσ.smul a.contMDiff))).smulRight b

/-- The values of the terms of rank one. -/
theorem coe_densityTerm {σ : Y → ℝ} (hσ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ σ)
    (w : FrameFields e.isFrame SpinorPair) : ⇑(densityTerm hn hχ hσ w) = extendedSection
      (fun _ => ∫ z, σ z * ⟪spinorSMul (direction e.isFrame u z) Complex.I (χ z),
        (extendedSection.symm ⇑w).2.2 z⟫ ∂frameVolume e.toFun,
          (∫ z, σ z * (extendedSection.symm ⇑w).1 z ∂frameVolume e.toFun) •
            ((0, fun y => spinorSMul (direction e.isFrame u y) Complex.I (χ y)) : Field Y)) := by
  have hw : ⇑w = extendedSection (extendedSection.symm ⇑w) :=
    (LinearEquiv.apply_symm_apply _ _).symm
  simp only [densityTerm, LinearMap.add_apply, LinearMap.smulRight_apply, innerₛₗ_apply_apply,
    FrameFields.inner_def, FrameFields.coe_add, FrameFields.coe_smul, FrameFields.coe_mk,
    inner_smul_left]
  rw [← map_smul, ← map_smul, ← map_add]
  conv_lhs => rw [hw]
  simp only [inner_extendedSection]
  refine congrArg _ (Prod.ext (funext fun y => ?_) ?_) <;> simp

/-- **The terms of rank one** are smooth in the time. -/
theorem isSmoothFamilyTerm_densityTerm {T : End ℝ (FrameFields e.isFrame SpinorPair)}
    {hT : SolvableOperator T} (hj : IsJetScale hT) {σ : ℝ → Y → ℝ}
    (hσ : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p : ℝ × Y => σ p.1 p.2)
    (hσ' : ∀ t, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (σ t)) :
    IsSmoothFamilyTerm hT fun t w => densityTerm hn hχ (hσ' t) w := by
  have h1 (p : FrameFields e.isFrame SpinorPair) := hj.contDiff_embed
    (p := fun t => .mk e.isFrame (fun y => σ t y • p y) ((hσ' t).smul p.contMDiff))
    (hσ.smul (p.contMDiff.comp contMDiff_snd)) 0
  exact (isSmoothFamilyTerm_inner_smul (h1 _) _).add (isSmoothFamilyTerm_inner_smul (h1 _) _)

section Moved

variable {f : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ}
  {v : (x : Y) → TangentSpace (𝓡 3) x} (huv : direction hf v = direction e.isFrame u)
  (hn' : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction hf v))
  (hσ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => 1 - frameRatio e.isFrame f y)

include huv

/-- The gauge fixing and its adjoint for two frames. -/
theorem coe_movedOperator_sub_add (w : FrameFields e.isFrame SpinorPair) :
    ⇑(movedOperator e hn' w - freeOperator hn w + densityTerm hn hχ hσ w) = extendedSection
      (fixingAdjoint e.isFrame u χ (extendedSection.symm ⇑w).2 -
          fixingAdjoint hf v χ (extendedSection.symm ⇑w).2,
        fieldDerivative (gradient e.isFrame u fun _ => 0) ![(extendedSection.symm ⇑w).2] 0 -
            fieldDerivative (gradient hf v fun _ => 0) ![(extendedSection.symm ⇑w).2] 0 +
          (fixingDirection e.isFrame u χ (extendedSection.symm ⇑w).1 -
            fixingDirection hf v χ (extendedSection.symm ⇑w).1)) := by
  set x := extendedSection.symm ⇑w
  have hx : IsSmoothExtended x := isSmoothExtended_symm w.contMDiff
  have h1 : ⇑(freeOperator (he := e.isFrame) hn w) =
      -extendedSection (pairHessian e.isFrame u (fun _ => 0) 0 x) := rfl
  have h2 : ⇑(movedOperator e hn' w) = -extendedSection (pairHessian hf v (fun _ => 0) 0 x) := rfl
  have h3 {g : Y → ℝ} (hg : Continuous g) : ∫ z, (1 - frameRatio e.isFrame f z) * g z
      ∂frameVolume e.toFun = ∫ z, g z ∂frameVolume e.toFun - ∫ z, g z ∂frameVolume f := by
    rw [integral_frameVolume_eq_integral_frameRatio_smul e.isFrame hf]
    refine .trans ?_ (integral_sub (integrable_frameVolume e.isFrame hg)
      (integrable_frameVolume e.isFrame ((contMDiff_frameRatio e.isFrame hf).continuous.smul hg)))
    simp only [sub_mul, one_mul, smul_eq_mul]
  rw [FrameFields.coe_add, FrameFields.coe_sub, h1, h2, coe_densityTerm, h3 hx.1.continuous,
    h3 ((contMDiff_spinorSMul hn contMDiff_const hχ).continuous.inner hx.2.2.continuous)]
  simp only [← map_neg, ← map_add, ← map_sub]
  refine congrArg _ (Prod.ext (funext fun y => ?_) ?_)
  · simp [pairHessian, fixingAdjoint, huv]
    ring
  · simp only [pairHessian, fixingDirection, huv, Prod.snd_add, Prod.snd_sub, Prod.snd_neg,
      sub_smul]
    abel

variable {b : Field Y} (w k : FrameFields e.isFrame SpinorPair)

/-- **The equation of monopoles** for one frame on the fields of another one. -/
theorem coe_movedOperator_add :
    ⇑(movedOperator e hn' w + (fixedMap hn isSmoothMap_zero hχ w + densityTerm hn hχ hσ w)) =
      -extendedSection (fixingAdjoint hf v χ (extendedSection.symm ⇑w).2,
        gradient hf v (fun _ => b) (extendedSection.symm ⇑w).2 +
          fixingDirection hf v χ (extendedSection.symm ⇑w).1 -
            (gradient hf v (fun _ => b) 0 - gradient e.isFrame u (fun _ => 0) 0)) := by
  have h1 := gradient_sub_gradient huv (isSmoothExtended_symm w.contMDiff).2
  rw [show movedOperator e hn' w + (fixedMap hn isSmoothMap_zero hχ w + densityTerm hn hχ hσ w) =
    (movedOperator e hn' w - freeOperator hn w + densityTerm hn hχ hσ w) +
      (freeOperator hn w + fixedMap hn isSmoothMap_zero hχ w) by abel, FrameFields.coe_add,
    coe_movedOperator_sub_add hn hχ huv, coe_add_fixedMap, ← sub_eq_add_neg, ← map_sub, ← map_neg]
  refine congrArg _ (Prod.ext (by simp) ?_)
  rw [gradient_eq_add _ _ fun _ => b, gradient_eq_add (x := 0) _ _ fun _ => b]
  simp only [Prod.snd_sub, Prod.snd_neg]
  linear_combination (norm := abel) h1

/-- **The linearised equation** for one frame on the fields of another one. -/
theorem coe_movedOperator_add_fixedTerm (hb : IsSmoothMap fun _ => b) :
    ⇑(movedOperator e hn' k + (fixedTerm hn isSmoothMap_zero hχ w k + densityTerm hn hχ hσ k)) =
      -extendedSection (fixedHessian hf v χ (fun _ => b) (extendedSection.symm ⇑w).2
        (extendedSection.symm ⇑k)) := by
  have hw := (isSmoothExtended_symm w.contMDiff).2
  have hk := (isSmoothExtended_symm k.contMDiff).2
  have h1 := fieldDerivative_gradient_sub huv hn hw hk
  rw [show movedOperator e hn' k + (fixedTerm hn isSmoothMap_zero hχ w k + densityTerm hn hχ hσ k) =
    (movedOperator e hn' k - freeOperator hn k + densityTerm hn hχ hσ k) +
      (freeOperator hn k + fixedTerm hn isSmoothMap_zero hχ w k) by abel, FrameFields.coe_add,
    coe_movedOperator_sub_add hn hχ huv, coe_add_fixedTerm, ← sub_eq_add_neg, ← map_sub, ← map_neg]
  refine congrArg _ (Prod.ext (by simp [fixedHessian]) ?_)
  simp only [fixedHessian, Prod.snd_sub, Prod.snd_neg]
  rw [fieldDerivative_gradient_eq_add hn' hb hw hk, fieldDerivative_const_succ]
  linear_combination (norm := abel) h1

end Moved

end MonopoleFloer
