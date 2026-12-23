/-
The boundary data of a change of framing at the end of the parameter.
-/
import Canon.Lemmas.Manifold3.KKT.Anomaly.DataSymmetry

/-!
# The data at the end

Let `r x` be the rows of a change of frame.  Once the rotation is switched on the boundary data
is the solid angle of the moved place: first the aligning rotation moves the direction to its
preimage under the segment to the triangular factor, then the rotation factor moves that on.  At
the parameter one the moved place is the preimage of the direction under the change.

## Main results

* `Manifold3.KKT.solidAngle_combination_along`: the twist along a map to the space of frames.
* `Manifold3.KKT.framingData_eq_movedPlace`: the data once the rotation is switched on.
* `Manifold3.KKT.framingData_one_apply`: the data at the parameter one.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Manifold
open scoped Manifold ContDiff Topology RealInnerProductSpace
open Jacobi.Convergence (tripleDet solidAngleForm_eq)

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold3.KKT

/-- The combination of the vectors of the frame with the coordinates of the direction. -/
def framePlace (z : FrameSpace) : R3 :=
  ∑ i, z.2.1 i • z.2.2 i

theorem framePlace_eq (z : FrameSpace) : framePlace z = frameCombination z.2.2 z.2.1 := rfl

/-- The projection to the direction. -/
def framePoint : FrameSpace →L[ℝ] R3 :=
  (ContinuousLinearMap.fst ℝ R3 (Fin 3 → R3)).comp
    (ContinuousLinearMap.snd ℝ ℝ (R3 × (Fin 3 → R3)))

theorem contDiff_framePlace : ContDiff ℝ ∞ framePlace :=
  ContDiff.sum fun i _ => ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
    (contDiff_fst.comp contDiff_snd)).smul
      ((contDiff_apply ℝ R3 i).comp (contDiff_snd.comp contDiff_snd))

theorem fderiv_framePlace (z V : FrameSpace) :
    fderiv ℝ framePlace z V =
      (∑ i, z.2.1 i • V.2.2 i) + frameCombination z.2.2 V.2.1 := by
  have h : HasFDerivAt framePlace
      (∑ i, (z.2.1 i • ((ContinuousLinearMap.proj i).comp frameVelocity) +
      ((EuclideanSpace.proj i).comp framePoint).smulRight (z.2.2 i))) z := by
    refine HasFDerivAt.fun_sum fun i _ => ?_
    exact ((EuclideanSpace.proj i).comp framePoint).hasFDerivAt.fun_smul
      ((ContinuousLinearMap.proj i).comp frameVelocity).hasFDerivAt
  rw [h.fderiv]
  simp only [_root_.sum_apply, add_apply, FunLike.coe_smul,
    ContinuousLinearMap.comp_apply, Pi.smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, Finset.sum_add_distrib, frameCombination_apply]
  rfl

/-- Adding multiples of the point to the vectors keeps the solid angle form. -/
theorem solidAngleForm_add_radial (y u v : R3) (s t : ℝ) :
    solidAngleForm y ![s • y + u, t • y + v] = solidAngleForm y ![u, v] := by
  rw [solidAngleForm_eq, solidAngleForm_eq]
  congr 1
  simp only [tripleDet, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The solid angle form of a moving positive multiple. -/
theorem solidAngleForm_scaled {c : ℝ} (hc : 0 < c) (y u v : R3) (s t : ℝ) :
    solidAngleForm (c • y) ![s • y + c • u, t • y + c • v] = solidAngleForm y ![u, v] := by
  have e : ∀ (s : ℝ) (u : R3), s • y + c • u = c • ((s / c) • y + u) := fun s u => by
    rw [smul_add, smul_smul, mul_div_cancel₀ _ hc.ne']
  rw [e, e, solidAngleForm_smul hc.ne', abs_of_pos hc, div_self hc.ne', one_mul,
    solidAngleForm_add_radial]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {f : ℝ × (M × R3) → FrameSpace} {q : ℝ × (M × R3)}

/-- A map to a vector space followed by a differentiable one moves by the derivative of it. -/
theorem mfderiv_after {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {g : ℝ × (M × R3) → F} {φ : F → G}
    (hφ : DifferentiableAt ℝ φ (g q)) (hg : MDifferentiableAt familyModel 𝓘(ℝ, F) g q)
    (X : ℝ × (R3 × R3)) :
    (show G from mfderiv familyModel 𝓘(ℝ, G) (φ ∘ g) q X) =
      fderiv ℝ φ (g q) (show F from mfderiv familyModel 𝓘(ℝ, F) g q X) :=
  congrArg (fun L : ℝ × (R3 × R3) →L[ℝ] G => L X)
    (hφ.hasFDerivAt.hasMFDerivAt.comp q hg.hasMFDerivAt).mfderiv

/-- A map to the space of frames followed by a differentiable one moves by the derivative of
it. -/
theorem frameMotion_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {φ : FrameSpace → G}
    (hφ : DifferentiableAt ℝ φ (f q))
    (hf : MDifferentiableAt familyModel 𝓘(ℝ, FrameSpace) f q) (X : ℝ × (R3 × R3)) :
    (show G from mfderiv familyModel 𝓘(ℝ, G) (φ ∘ f) q X) = fderiv ℝ φ (f q) (frameMotion f q X) :=
  mfderiv_after hφ hf X

/-- Where the parameter of the frame is one and the frame is positive orthonormal, the frame
moves by velocities that keep it so, and the parameter stands still. -/
theorem isFrameVelocity_frameMotion (hf : MDifferentiableAt familyModel 𝓘(ℝ, FrameSpace) f q)
    (hev : ∀ᶠ w in 𝓝 q, (f w).1 = 1 ∧ IsFrame (f w).2.2) (X : ℝ × (R3 × R3)) :
    (frameMotion f q X).1 = 0 ∧ IsFrameVelocity (f q).2.2 (frameMotion f q X).2.2 := by
  constructor
  · have h := frameMotion_comp (φ := fun z : FrameSpace => z.1) differentiableAt_fst hf X
    rw [Filter.EventuallyEq.mfderiv_eq (f := fun _ => (1 : ℝ))
      (f₁ := (fun z : FrameSpace => z.1) ∘ f) (hev.mono fun w hw => hw.1), mfderiv_const,
      fderiv_fst] at h
    exact h.symm
  · intro a b
    let φ : FrameSpace → ℝ := fun z => ⟪z.2.2 a, z.2.2 b⟫
    have hd : HasFDerivAt φ _ (f q) :=
      ((ContinuousLinearMap.proj a).comp frameVelocity).hasFDerivAt.inner ℝ
        ((ContinuousLinearMap.proj b).comp frameVelocity).hasFDerivAt
    have h := frameMotion_comp hd.differentiableAt hf X
    rw [Filter.EventuallyEq.mfderiv_eq (f := fun _ => if a = b then (1 : ℝ) else 0)
      (f₁ := φ ∘ f) (hev.mono fun w hw => orthonormal_iff_ite.1 hw.2.1 a b), mfderiv_const,
      hd.fderiv] at h
    refine Eq.trans ?_ h.symm
    simp [fderivInnerCLM_apply, real_inner_comm ((frameMotion f q X).2.2 a)]
    rfl

/-- **The twist along a map.**  At the parameter one the solid angle of the direction plus the
differential of the one-form is the solid angle of the combination of the frame. -/
theorem solidAngle_combination_along (hf : MDifferentiableAt familyModel 𝓘(ℝ, FrameSpace) f q)
    (hev : ∀ᶠ w in 𝓝 q, (f w).1 = 1 ∧ IsFrame (f w).2.2) (hq : (f q).2.1 ≠ 0)
    (X Z : ℝ × (R3 × R3)) :
    solidAngleForm (f q).2.1 ![(frameMotion f q X).2.1, (frameMotion f q Z).2.1] +
        Manifold.extDeriv 𝓘(ℝ, FrameSpace) rotationForm (f q)
          ![frameMotion f q X, frameMotion f q Z] =
      solidAngleForm (framePlace (f q))
        ![mfderiv familyModel (𝓡 3) (framePlace ∘ f) q X,
          mfderiv familyModel (𝓡 3) (framePlace ∘ f) q Z] := by
  obtain ⟨hX, hXv⟩ := isFrameVelocity_frameMotion hf hev X
  obtain ⟨hZ, hZv⟩ := isFrameVelocity_frameMotion hf hev Z
  have hd := (contDiff_framePlace.differentiable (by simp)) (f q)
  rw [solidAngle_combination hq hev.self_of_nhds.1 hev.self_of_nhds.2 hXv hZv hX hZ,
    framePlace_eq, ← fderiv_framePlace, ← fderiv_framePlace, ← frameMotion_comp hd hf X,
    ← frameMotion_comp hd hf Z]

variable (r : M → Fin 3 → R3)

/-- The direction read through the change at the parameter one, and its multiple at the others. -/
def movedPlace (q : ℝ × (M × R3)) : R3 :=
  framePlace (turningPoint r q)

variable {r} (hdet : ∀ x, 0 < tripleDet (r x 0) (r x 1) (r x 2))
  (hr : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → R3) ∞ r)

include hdet

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- At the parameter one the place is the preimage of the direction under the change. -/
theorem inner_movedPlace_one (x : M) (d : R3) (i : Fin 3) :
    ⟪r x i, movedPlace r (1, x, d)⟫ = d i := by
  have h := inner_frameCombination_segmentPreimage (hdet x) d i
  rwa [show segmentPreimage (r x) 1 d = movedDirection r (1, x, d) by
    rw [movedDirection, triangularTime_of_ge le_rfl]] at h

include hr

/-- **The data once the rotation is switched on** is the solid angle of the moved place. -/
theorem framingData_eq_movedPlace {q : ℝ × (M × R3)} (hu : 1 / 3 < q.1)
    (hd : q.2.2 ≠ 0) (X Z : ℝ × (R3 × R3)) :
    framingData r q ![X, Z] = solidAngleForm (movedPlace r q)
      ![mfderiv familyModel (𝓡 3) (movedPlace r) q X,
        mfderiv familyModel (𝓡 3) (movedPlace r) q Z] := by
  have hqd : q ∈ directionsSet := hd
  obtain ⟨hy, ht, ha⟩ := contMDiffAt_points hdet hr hqd
  have ht' := ht.mdifferentiableAt (by simp)
  have ha' := ha.mdifferentiableAt (by simp)
  have hev₂ : ∀ᶠ w in 𝓝 q, w ∈ directionsSet := isOpen_directionsSet.mem_nhds hqd
  have hev₁ : ∀ᶠ w in 𝓝 q, (1 : ℝ) / 3 < w.1 :=
    (isOpen_Ioi.preimage continuous_fst).mem_nhds hu
  have hF₁ : ∀ᶠ w in 𝓝 q, (turningPoint r w).1 = 1 ∧ IsFrame (turningPoint r w).2.2 :=
    hev₁.mono fun w hw => ⟨turningTime_of_ge hw.le, isFrame_rowFrame (hdet _)⟩
  have hF₂ : ∀ᶠ w in 𝓝 q, (alignPoint r w).1 = 1 ∧ IsFrame (alignPoint r w).2.2 :=
    hev₂.mono fun w hw =>
      ⟨rfl, isFrame_alignedFrame hw (midVector_movedDirection_ne_zero hdet hw)⟩
  -- the direction moves as the vector, its multiple as the moved direction
  have hv : ∀ X : ℝ × (R3 × R3), (frameMotion (alignPoint r) q X).2.1 = X.2.2 := fun X => by
    have h := frameMotion_comp framePoint.differentiableAt ha' X
    rw [framePoint.fderiv] at h
    exact h.symm.trans
      (congrArg (fun L : ℝ × (R3 × R3) →L[ℝ] R3 => L X) (mfderiv_direction q))
  have hm : ∀ X : ℝ × (R3 × R3), (frameMotion (turningPoint r) q X).2.1 =
      (mfderiv familyModel (𝓡 3) (movedDirection r) q X : R3) := fun X => by
    have h := frameMotion_comp framePoint.differentiableAt ht' X
    rw [framePoint.fderiv] at h
    exact h.symm
  -- the aligned place is a positive multiple of the moved direction
  let c : ℝ × (M × R3) → ℝ := fun w => ‖w.2.2‖ / ‖movedDirection r w‖
  have hplace : framePlace ∘ alignPoint r =ᶠ[𝓝 q] fun w => c w • movedDirection r w :=
    hev₂.mono fun w hw => frameCombination_alignedFrame hw (movedDirection_ne_zero hdet hw)
      (midVector_movedDirection_ne_zero hdet hw)
  have hy0 := movedDirection_ne_zero hdet (q := q) hd
  have hc : MDifferentiableAt familyModel 𝓘(ℝ, ℝ) c q := by
    have hnd : ContMDiffAt familyModel 𝓘(ℝ, ℝ) ∞ (fun w : ℝ × (M × R3) => ‖w.2.2‖) q :=
      (contDiffAt_norm ℝ hd).comp_contMDiffAt (x := q) (contMDiff_direction q)
    have hny : ContMDiffAt familyModel 𝓘(ℝ, ℝ) ∞ (fun w => ‖movedDirection r w‖) q :=
      (contDiffAt_norm ℝ hy0).comp_contMDiffAt (x := q) hy
    exact (hnd.div₀ hny (norm_ne_zero_iff.2 hy0)).mdifferentiableAt (by simp)
  let rate : ℝ × (R3 × R3) → ℝ := fun X => mfderiv familyModel 𝓘(ℝ, ℝ) c q X
  have hcy : ∀ X : ℝ × (R3 × R3),
      (mfderiv familyModel (𝓡 3) (framePlace ∘ alignPoint r) q X : R3) =
      rate X • movedDirection r q +
        c q • (frameMotion (turningPoint r) q X).2.1 := fun X => by
    rw [hm]
    let F : ℝ × (M × R3) → ℝ × R3 := fun w => (c w, movedDirection r w)
    have hF : MDifferentiableAt familyModel 𝓘(ℝ, ℝ × R3) F q :=
      hc.prodMk_space (hy.mdifferentiableAt (by simp))
    have h1 : rate X =
        (show ℝ × R3 from mfderiv familyModel 𝓘(ℝ, ℝ × R3) F q X).1 := by
      have h := mfderiv_after (φ := (Prod.fst : ℝ × R3 → ℝ)) differentiableAt_fst hF X
      rw [fderiv_fst] at h
      exact h
    have h2 : (mfderiv familyModel (𝓡 3) (movedDirection r) q X : R3) =
        (show ℝ × R3 from mfderiv familyModel 𝓘(ℝ, ℝ × R3) F q X).2 := by
      have h := mfderiv_after (φ := (Prod.snd : ℝ × R3 → R3)) differentiableAt_snd hF X
      rw [fderiv_snd] at h
      exact h
    rw [h1, h2, hplace.mfderiv_eq]
    have hφ : HasFDerivAt (fun z : ℝ × R3 => z.1 • z.2) _ (F q) :=
      (hasFDerivAt_fst (𝕜 := ℝ) (p := F q)).fun_smul (hasFDerivAt_snd (𝕜 := ℝ) (p := F q))
    have h := mfderiv_after hφ.differentiableAt hF X
    rw [hφ.fderiv] at h
    refine Eq.trans h ?_
    rw [add_comm]
    rfl
  have halign := solidAngle_combination_along ha' hF₂ hd X Z
  have hturn := solidAngle_combination_along ht' hF₁ (movedDirection_ne_zero hdet (q := q) hd) X Z
  rw [show (alignPoint r q).2.1 = q.2.2 from rfl, hv, hv] at halign
  have hcpos : 0 < c q := div_pos (norm_pos_iff.2 hd) (norm_pos_iff.2 hy0)
  have hplace₀ : framePlace (alignPoint r q) = c q • movedDirection r q := hplace.self_of_nhds
  rw [hplace₀] at halign
  erw [hcy, hcy] at halign
  rw [solidAngleForm_scaled hcpos] at halign
  rw [framingData_apply]
  refine ((add_left_comm _ _ _).trans (add_comm _ _)).trans ?_
  refine (congrArg (· + _) halign).trans ?_
  exact hturn

/-- **The data at the parameter one**, on vectors that do not move it, is the solid angle of the
place of the direction. -/
theorem framingData_one_apply {x : M} {d : R3} (hd : d ≠ 0) (a a' v v' : R3) :
    framingData r (1, x, d) ![(0, a, v), (0, a', v')] =
      solidAngleForm (movedPlace r (1, x, d))
        ![mfderiv familyModel (𝓡 3) (movedPlace r) (1, x, d) (0, a, v),
          mfderiv familyModel (𝓡 3) (movedPlace r) (1, x, d) (0, a', v')] :=
  framingData_eq_movedPlace hdet hr (show (1 : ℝ) / 3 < 1 by norm_num) hd (0, a, v) (0, a', v')

end Manifold3.KKT

end
