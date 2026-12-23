/-
The solid angle of a direction read in a moving orthonormal frame.
-/
import Canon.Lemmas.Manifold.Propagator.DirectionForm
import Canon.Lemmas.Manifold3.KKT.Anomaly.FramingVariation.EndValue
import Canon.Lemmas.Manifold3.KKT.Universality.Framing.Turn

/-!
# The solid angle in a moving frame

Where a map `Z` to the space of frames has parameter one, a direction other than zero and a
positive orthonormal frame, the solid angle of the combination of the frame with the coordinates
of the direction is the solid angle of the direction plus the differential of the pull-back of
the rotation form.  The pull-back changes sign with the direction.  The frames of a turn about
the first vector are an example.

## Main definitions and results

* `Manifold3.KKT.directionAngle_framePlace`: the change of the solid angle.
* `Manifold3.KKT.pullback_rotationForm_neg`: the sign under an exchange of the direction.
* `Manifold3.KKT.turnFrame c`, `Manifold3.KKT.framePlace_turnFrame`: the turned frame.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Manifold
open scoped Manifold ContDiff Topology RealInnerProductSpace
open Jacobi.Convergence (tripleDet)

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold3.KKT

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ P H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]

/-- Where the parameter is one and the frame is positive orthonormal, the differential of the
parameter vanishes and the frame moves by velocities that keep it so. -/
theorem isFrameVelocity_mfderiv_snd {Z : N → FrameSpace} {x : N}
    (hZ : MDifferentiableAt I 𝓘(ℝ, FrameSpace) Z x)
    (hev : ∀ᶠ w in 𝓝 x, (Z w).1 = 1 ∧ IsFrame (Z w).2.2) (v : P) :
    (show FrameSpace from mfderiv I 𝓘(ℝ, FrameSpace) Z x v).1 = 0 ∧
      IsFrameVelocity (Z x).2.2 (show FrameSpace from mfderiv I 𝓘(ℝ, FrameSpace) Z x v).2.2 := by
  constructor
  · have h := congrArg (fun L : P →L[ℝ] ℝ => L v)
      ((differentiableAt_fst (p := Z x)).hasFDerivAt.hasMFDerivAt.comp x hZ.hasMFDerivAt).mfderiv
    rw [Filter.EventuallyEq.mfderiv_eq (f := fun _ => (1 : ℝ))
      (f₁ := (fun z : FrameSpace => z.1) ∘ Z) (hev.mono fun w hw => hw.1), mfderiv_const] at h
    simp only [fderiv_fst] at h
    exact h.symm
  · intro a b
    let φ : FrameSpace → ℝ := fun z => ⟪z.2.2 a, z.2.2 b⟫
    have hd : HasFDerivAt φ _ (Z x) :=
      ((ContinuousLinearMap.proj a).comp frameVelocity).hasFDerivAt.inner ℝ
        ((ContinuousLinearMap.proj b).comp frameVelocity).hasFDerivAt
    have h := congrArg (fun L : P →L[ℝ] ℝ => L v) (hd.hasMFDerivAt.comp x hZ.hasMFDerivAt).mfderiv
    rw [Filter.EventuallyEq.mfderiv_eq (f := fun _ => if a = b then (1 : ℝ) else 0)
      (f₁ := φ ∘ Z) (hev.mono fun w hw => orthonormal_iff_ite.1 hw.2.1 a b), mfderiv_const] at h
    refine Eq.trans ?_ h.symm
    obtain ⟨V, hV⟩ : ∃ V : FrameSpace, mfderiv I 𝓘(ℝ, FrameSpace) Z x v = V := ⟨_, rfl⟩
    show _ = (fderivInnerCLM ℝ ((Z x).2.2 a, (Z x).2.2 b)).comp _
      (mfderiv I 𝓘(ℝ, FrameSpace) Z x v)
    simp only [hV]
    simp [real_inner_comm (V.2.2 a)]
    rfl

variable [IsManifold I ∞ N] {Z : N → FrameSpace} {U : Set N}

/-- The pull-back of the rotation form is smooth where the direction is not zero. -/
theorem isSmoothFormOn_pullback_rotationForm (hU : IsOpen U)
    (hZ : ∀ x ∈ U, ContMDiffAt I 𝓘(ℝ, FrameSpace) ∞ Z x) (hq : ∀ x ∈ U, (Z x).2.1 ≠ 0) :
    IsSmoothFormOn I U (pullback I 𝓘(ℝ, FrameSpace) Z rotationForm) :=
  isSmoothFormOn_rotationForm.pullback hU hZ fun x hx => hq x hx

/-- **The solid angle in a moving frame.** -/
theorem directionAngle_framePlace (hU : IsOpen U)
    (hZ : ∀ x ∈ U, ContMDiffAt I 𝓘(ℝ, FrameSpace) ∞ Z x) (h1 : ∀ x ∈ U, (Z x).1 = 1)
    (hh : ∀ x ∈ U, IsFrame (Z x).2.2) (hq : ∀ x ∈ U, (Z x).2.1 ≠ 0) {x : N} (hx : x ∈ U) :
    directionAngle I (framePlace ∘ Z) x = directionAngle I (fun y => (Z y).2.1) x +
      extDeriv I (pullback I 𝓘(ℝ, FrameSpace) Z rotationForm) x := by
  rw [isSmoothFormOn_rotationForm.extDeriv_pullback hU hZ (fun y hy => hq y hy) hx]
  have hZd := (hZ x hx).mdifferentiableAt (by simp)
  have hev : ∀ᶠ w in 𝓝 x, (Z w).1 = 1 ∧ IsFrame (Z w).2.2 := by
    filter_upwards [hU.mem_nhds hx] with w hw using ⟨h1 w hw, hh w hw⟩
  ext v
  rw [ContinuousAlternatingMap.add_apply, directionAngle_apply, directionAngle_apply,
    pullback_apply]
  obtain ⟨a, b, rfl⟩ : ∃ a b, v = ![a, b] := ⟨v 0, v 1, by ext i; fin_cases i <;> rfl⟩
  have hvec : ∀ {α β : Type _} (f : α → β) (a b : α), (fun i => f (![a, b] i)) = ![f a, f b] :=
    fun f a b => funext fun i => by fin_cases i <;> rfl
  obtain ⟨hA, hAv⟩ := isFrameVelocity_mfderiv_snd hZd hev a
  obtain ⟨hB, hBv⟩ := isFrameVelocity_mfderiv_snd hZd hev b
  set A : FrameSpace := mfderiv I 𝓘(ℝ, FrameSpace) Z x a with hAd
  set B : FrameSpace := mfderiv I 𝓘(ℝ, FrameSpace) Z x b with hBd
  have hd := contDiff_framePlace.differentiable (by simp) (Z x)
  have hp : ∀ w, mfderiv I 𝓘(ℝ, R3) (framePlace ∘ Z) x w =
      (∑ i, (Z x).2.1 i • (show FrameSpace from mfderiv I 𝓘(ℝ, FrameSpace) Z x w).2.2 i) +
        frameCombination (Z x).2.2 (show FrameSpace from mfderiv I 𝓘(ℝ, FrameSpace) Z x w).2.1 :=
    fun w => (congrArg (fun L : P →L[ℝ] R3 => L w)
      (hd.hasFDerivAt.hasMFDerivAt.comp x hZd.hasMFDerivAt).mfderiv).trans (fderiv_framePlace _ _)
  have hc : ∀ w, mfderiv I 𝓘(ℝ, R3) (fun y => (Z y).2.1) x w =
      (show FrameSpace from mfderiv I 𝓘(ℝ, FrameSpace) Z x w).2.1 := fun w =>
    congrArg (fun L : P →L[ℝ] R3 => L w)
      (framePoint.hasFDerivAt.hasMFDerivAt.comp x hZd.hasMFDerivAt).mfderiv
  have key := solidAngle_combination (z := Z x) (hq x hx) (h1 x hx) (hh x hx) hAv hBv hA hB
  rw [hvec (fun w => mfderiv I 𝓘(ℝ, R3) (framePlace ∘ Z) x w),
    hvec (fun w => mfderiv I 𝓘(ℝ, R3) (fun y => (Z y).2.1) x w),
    hvec (fun w => mfderiv I 𝓘(ℝ, FrameSpace) Z x w)]
  refine Eq.trans ?_ ((key.symm).trans ?_)
  · refine congrArg (fun w => solidAngleForm (framePlace (Z x)) w) ?_
    exact congrArg₂ (fun u w => ![u, w]) (hp a) (hp b)
  · refine congrArg (fun r => r + _) (congrArg (fun w => solidAngleForm (Z x).2.1 w) ?_)
    exact congrArg₂ (fun u w => ![u, w]) (hc a).symm (hc b).symm

omit [IsManifold I ∞ N] in
/-- **The exchange of the direction**: where two maps differ in the sign of the direction, the
pull-backs of the rotation form differ in sign. -/
theorem pullback_rotationForm_neg {Z' : N → FrameSpace} {x : N}
    (hZ : MDifferentiableAt I 𝓘(ℝ, FrameSpace) Z x)
    (h : Z' =ᶠ[𝓝 x] fun y => ((Z y).1, -(Z y).2.1, (Z y).2.2)) :
    pullback I 𝓘(ℝ, FrameSpace) Z' rotationForm x =
      -pullback I 𝓘(ℝ, FrameSpace) Z rotationForm x := by
  let L : FrameSpace →L[ℝ] FrameSpace := (ContinuousLinearMap.fst ℝ ℝ _).prod
    ((-(ContinuousLinearMap.fst ℝ R3 (Fin 3 → R3)).comp (ContinuousLinearMap.snd ℝ ℝ _)).prod
      frameVelocity)
  have hd : mfderiv I 𝓘(ℝ, FrameSpace) Z' x =
      L.comp (show P →L[ℝ] FrameSpace from mfderiv I 𝓘(ℝ, FrameSpace) Z x) :=
    h.mfderiv_eq.trans (L.hasFDerivAt.hasMFDerivAt.comp x hZ.hasMFDerivAt).mfderiv
  ext v
  refine (pullback_apply Z' rotationForm x v).trans
    (Eq.trans ?_ (congrArg Neg.neg (pullback_apply Z rotationForm x v)).symm)
  refine (rotationForm_apply _ _).trans (Eq.trans ?_ (congrArg Neg.neg (rotationForm_apply _ _)).symm)
  rw [← Finset.sum_neg_distrib, h.self_of_nhds]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hd]
  obtain ⟨V, hV⟩ : ∃ V : FrameSpace, mfderiv I 𝓘(ℝ, FrameSpace) Z x (v 0) = V := ⟨_, rfl⟩
  show _ * ⟪(Z x).2.2 (i + 2), (L (mfderiv I 𝓘(ℝ, FrameSpace) Z x (v 0))).2.2 (i + 1)⟫ = _
  show _ = -(_ * ⟪(Z x).2.2 (i + 2),
    (show FrameSpace from mfderiv I 𝓘(ℝ, FrameSpace) Z x (v 0)).2.2 (i + 1)⟫)
  rw [hV]
  simp [L, frameVelocity, neg_div]

/-- The standard frame turned about its first vector. -/
def turnFrame (c : ℂ) (i : Fin 3) : R3 :=
  Gauge.tubeCoord.symm (axisTurn c (Gauge.tubeCoord (EuclideanSpace.single i 1)))

/-- The turned frame is smooth in the number. -/
theorem contDiff_turnFrame : ContDiff ℝ ∞ turnFrame :=
  contDiff_pi.2 fun _ => Gauge.tubeCoord.symm.contDiff.comp
    ((contDiff_clm_apply_iff.1 contDiff_axisTurn) _)

/-- The turned frame in coordinates. -/
theorem turnFrame_eq (c : ℂ) : turnFrame c =
    ![WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![0, c.re, c.im],
      WithLp.toLp 2 ![0, -c.im, c.re]] := by
  have hs : ∀ i, Gauge.tubeCoord (EuclideanSpace.single i (1 : ℝ)) = realComplexBasis i :=
    fun i => by
      rw [← Gauge.tubeCoord_basisFun, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  funext i
  refine Gauge.tubeCoord.injective ?_
  rw [turnFrame, Gauge.tubeCoord.apply_symm_apply, hs]
  have he : ∀ a b d : ℝ, Gauge.tubeCoord (WithLp.toLp 2 ![a, b, d] : R3) = (a, ⟨b, d⟩) := by
    intro a b d
    have hv : (WithLp.toLp 2 ![a, b, d] : R3) = a • EuclideanSpace.single 0 1 +
        b • EuclideanSpace.single 1 1 + d • EuclideanSpace.single 2 1 := by
      ext j
      fin_cases j <;> simp
    rw [hv, map_add, map_add, map_smul, map_smul, map_smul, hs, hs, hs]
    simp [realComplexBasis_zero, realComplexBasis_one, realComplexBasis_two, Complex.ext_iff]
  fin_cases i <;>
    simp [he, realComplexBasis_zero, realComplexBasis_one, realComplexBasis_two, axisTurn_apply,
      Complex.ext_iff]

/-- Turns by numbers of modulus one give positive orthonormal frames. -/
theorem isFrame_turnFrame {c : ℂ} (hc : ‖c‖ = 1) : IsFrame (turnFrame c) := by
  have h2 : c.re * c.re + c.im * c.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hc, one_pow]
  refine ⟨orthonormal_iff_ite.2 fun a b => ?_, ?_⟩
  · rw [inner_eq_sum]
    fin_cases a <;> fin_cases b <;> simp [turnFrame_eq] <;> linarith
  · simp [turnFrame_eq, tripleDet]
    linarith

/-- The combination of the turned frame is the turn. -/
theorem framePlace_turnFrame {c : ℂ} (hc : c ≠ 0) (s : ℝ) (q : R3) :
    framePlace (s, q, turnFrame c) = turnEquiv c q := by
  conv_rhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.sum_repr q]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  refine congrArg₂ (· • ·) ?_ (Gauge.tubeCoord.injective
    ((Gauge.tubeCoord.apply_symm_apply _).trans (tubeCoord_turnEquiv hc _).symm))
  simp

end Manifold3.KKT

end
