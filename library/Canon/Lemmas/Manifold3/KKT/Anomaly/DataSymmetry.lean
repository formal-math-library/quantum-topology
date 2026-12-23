/-
Symmetries of the boundary data of a change of framing.
-/
import Canon.Lemmas.Manifold3.KKT.Anomaly.BoundaryData
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Symmetries of the boundary data

The maps into the space of frames commute with the multiples of the direction by numbers other
than zero.  So the data and its primitive are multiplied by the sign of the number: they are odd
and invariant under positive multiples.  They kill the radial vector.

## Main results

* `Manifold3.KKT.framingData_smul`, `Manifold3.KKT.framingPrimitive_smul`
* `Manifold3.KKT.isBoundaryData_framingData`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Manifold
open scoped Manifold ContDiff Topology RealInnerProductSpace
open Jacobi.Convergence (tripleDet)

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold3.KKT

/-- The multiple of the direction in the space of frames. -/
def scaleFrame (c : ℝ) : FrameSpace →L[ℝ] FrameSpace :=
  (ContinuousLinearMap.id ℝ ℝ).prodMap
    ((c • ContinuousLinearMap.id ℝ R3).prodMap (ContinuousLinearMap.id ℝ (Fin 3 → R3)))

@[simp]
theorem scaleFrame_apply (c : ℝ) (z : FrameSpace) : scaleFrame c z = (z.1, c • z.2.1, z.2.2) := rfl

theorem directionDeriv_smul {c : ℝ} (hc : c ≠ 0) (y ξ : R3) :
    directionDeriv (c • y) (c • ξ) = (c / |c|) • directionDeriv y ξ := by
  have ha : |c| ≠ 0 := abs_ne_zero.2 hc
  rw [directionDeriv_apply, directionDeriv_apply, norm_smul, Real.norm_eq_abs,
    real_inner_smul_left, real_inner_smul_right, smul_sub, smul_smul, smul_smul, smul_smul,
    smul_smul]
  congr 2
  · field_simp
  · field_simp
    rw [sq_abs, mul_comm]

theorem solidAngleForm_smul {c : ℝ} (hc : c ≠ 0) (y u v : R3) :
    solidAngleForm (c • y) ![c • u, c • v] = c / |c| * solidAngleForm y ![u, v] := by
  have ha : |c| ≠ 0 := abs_ne_zero.2 hc
  have hdet : tripleDet (c • y) (c • u) (c • v) = c / |c| * (|c| ^ 3 * tripleDet y u v) := by
    simp only [tripleDet, PiLp.smul_apply, smul_eq_mul]
    field_simp
    rw [sq_abs]
    ring
  rw [Jacobi.Convergence.solidAngleForm_eq, Jacobi.Convergence.solidAngleForm_eq, hdet, norm_smul,
    Real.norm_eq_abs, mul_pow, mul_div_assoc]
  congr 1
  rw [show 4 * Real.pi * (|c| ^ 3 * ‖y‖ ^ 3) = |c| ^ 3 * (4 * Real.pi * ‖y‖ ^ 3) by ring,
    mul_div_mul_left _ _ (pow_ne_zero 3 ha)]

theorem rotationForm_smul (c : ℝ) (z X : FrameSpace) :
    rotationForm (scaleFrame c z) ![scaleFrame c X] = c / |c| * rotationForm z ![X] := by
  simp only [rotationForm_apply, scaleFrame_apply, Matrix.cons_val_zero, PiLp.smul_apply,
    smul_eq_mul, norm_smul, Real.norm_eq_abs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_div_mul_comm]
  ring

theorem extDeriv_rotationForm_smul {c : ℝ} (hc : c ≠ 0) {z : FrameSpace} (hz : z.2.1 ≠ 0)
    (X Z : FrameSpace) :
    Manifold.extDeriv 𝓘(ℝ, FrameSpace) rotationForm (scaleFrame c z)
        ![scaleFrame c X, scaleFrame c Z] =
      c / |c| * Manifold.extDeriv 𝓘(ℝ, FrameSpace) rotationForm z ![X, Z] := by
  rw [extDeriv_rotationForm_apply (by simpa [hc] using hz), extDeriv_rotationForm_apply hz]
  simp only [scaleFrame_apply, PiLp.smul_apply, smul_eq_mul, norm_smul, Real.norm_eq_abs,
    directionDeriv_smul hc, mul_div_mul_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem rotationForm_radial (z : FrameSpace) : rotationForm z ![(0, z.2.1, 0)] = 0 := by
  simp [rotationForm_apply]

theorem extDeriv_rotationForm_radial {z : FrameSpace} (hz : z.2.1 ≠ 0) (Z : FrameSpace) :
    Manifold.extDeriv 𝓘(ℝ, FrameSpace) rotationForm z ![(0, z.2.1, 0), Z] = 0 := by
  have h : directionDeriv z.2.1 z.2.1 = 0 := by
    rw [directionDeriv_apply, real_inner_self_eq_norm_sq, ← sub_smul]
    have := norm_ne_zero_iff.2 hz
    rw [show ‖z.2.1‖⁻¹ - (‖z.2.1‖ ^ 3)⁻¹ * ‖z.2.1‖ ^ 2 = 0 by field_simp; ring, zero_smul]
  simp [extDeriv_rotationForm_apply hz, h]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The multiple of the direction. -/
def scalePoint (c : ℝ) (q : ℝ × (M × R3)) : ℝ × (M × R3) :=
  (q.1, q.2.1, c • q.2.2)

theorem hasMFDerivAt_scalePoint (c : ℝ) (q : ℝ × (M × R3)) :
    ContMDiff familyModel familyModel ∞ (scalePoint (M := M) c) ∧
      ∀ (s : ℝ) (a v : R3),
        mfderiv familyModel familyModel (scalePoint c) q (s, a, v) = (s, a, c • v) := by
  have hL : ContMDiff (𝓡 3) (𝓡 3) ∞ fun v : R3 => c • v :=
    (c • ContinuousLinearMap.id ℝ R3).contMDiff
  refine ⟨contMDiff_fst.prodMk ((contMDiff_fst.comp contMDiff_snd).prodMk
    (hL.comp (contMDiff_snd.comp contMDiff_snd))), fun s a v => ?_⟩
  have h : HasMFDerivAt familyModel familyModel (scalePoint c) q
      ((ContinuousLinearMap.fst ℝ ℝ (R3 × R3)).prod
        (((ContinuousLinearMap.fst ℝ R3 R3).comp (ContinuousLinearMap.snd ℝ ℝ (R3 × R3))).prod
          ((c • ContinuousLinearMap.id ℝ R3).comp
            ((ContinuousLinearMap.snd ℝ R3 R3).comp (ContinuousLinearMap.snd ℝ ℝ (R3 × R3)))))) :=
    (hasMFDerivAt_fst q).prodMk (((hasMFDerivAt_fst q.2).comp q (hasMFDerivAt_snd q)).prodMk
      (((c • ContinuousLinearMap.id ℝ R3).hasFDerivAt (x := q.2.2)).hasMFDerivAt.comp q
        ((hasMFDerivAt_snd q.2).comp q (hasMFDerivAt_snd q))))
  rw [h.mfderiv]
  rfl

variable (r : M → Fin 3 → R3)

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The maps commute with the multiples. -/
theorem points_scalePoint {c : ℝ} (hc : c ≠ 0) (q : ℝ × (M × R3)) :
    turningPoint r (scalePoint c q) = scaleFrame c (turningPoint r q) ∧
      alignPoint r (scalePoint c q) = scaleFrame c (alignPoint r q) := by
  have hy : movedDirection r (scalePoint c q) = c • movedDirection r q :=
    segmentPreimage_smul _ _ c _
  refine ⟨by simp only [turningPoint, hy, scaleFrame_apply]; rfl, ?_⟩
  rw [alignPoint, alignPoint, hy, scaleFrame_apply]
  simp only [scalePoint, Prod.mk.injEq, true_and]
  rcases hc.lt_or_gt with h | h
  · rw [← neg_neg c, neg_smul (-c), neg_smul (-c), alignedFrame_neg,
      alignedFrame_smul (neg_pos.2 h)]
  · rw [alignedFrame_smul h]

/-- The differential of a map into the space of frames. -/
def frameMotion (f : ℝ × (M × R3) → FrameSpace) (q : ℝ × (M × R3)) :
    ℝ × (R3 × R3) →L[ℝ] FrameSpace :=
  mfderiv familyModel 𝓘(ℝ, FrameSpace) f q

/-- The differentials commute with the multiples. -/
theorem mfderiv_scalePoint {f : ℝ × (M × R3) → FrameSpace} {c : ℝ} (hc : c ≠ 0)
    (hf : ∀ q, f (scalePoint c q) = scaleFrame c (f q))
    (hd : ∀ q ∈ directionsSet, ContMDiffAt familyModel 𝓘(ℝ, FrameSpace) ∞ f q)
    {q : ℝ × (M × R3)} (hq : q ∈ directionsSet) (s : ℝ) (a v : R3) :
    frameMotion f (scalePoint c q) (s, a, c • v) = scaleFrame c (frameMotion f q (s, a, v)) := by
  obtain ⟨hσ, hσv⟩ := hasMFDerivAt_scalePoint c q
  have h1 : mfderiv familyModel 𝓘(ℝ, FrameSpace) (f ∘ scalePoint c) q =
      (mfderiv familyModel 𝓘(ℝ, FrameSpace) f (scalePoint c q)).comp
        (mfderiv familyModel familyModel (scalePoint c) q) :=
    mfderiv_comp q ((hd _ (smul_ne_zero hc hq)).mdifferentiableAt (by simp))
      (hσ.mdifferentiableAt (by simp))
  have h2 : mfderiv familyModel 𝓘(ℝ, FrameSpace) (scaleFrame c ∘ f) q =
      (scaleFrame c).comp (mfderiv familyModel 𝓘(ℝ, FrameSpace) f q) :=
    ((scaleFrame c).hasFDerivAt.hasMFDerivAt.comp q
      ((hd q hq).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  simp only [frameMotion]
  rw [← hσv s a v]
  have e : f ∘ scalePoint c = scaleFrame c ∘ f := funext hf
  rw [e] at h1
  exact (DFunLike.congr_fun (h1.symm.trans h2) (s, a, v) :)

/-- The differentials send the radial vector to the radial one. -/
theorem mfderiv_radial {f : ℝ × (M × R3) → FrameSpace}
    (hf : ∀ c : ℝ, c ≠ 0 → ∀ q, f (scalePoint c q) = scaleFrame c (f q))
    {q : ℝ × (M × R3)} (hd : ContMDiffAt familyModel 𝓘(ℝ, FrameSpace) ∞ f q) :
    frameMotion f q (0, 0, q.2.2) = (0, (f q).2.1, 0) := by
  obtain ⟨u, x, d⟩ := q
  have hline : HasMFDerivAt 𝓘(ℝ, ℝ) familyModel (fun c : ℝ => ((u, x, c • d) : ℝ × (M × R3))) 1
      ((0 : ℝ →L[ℝ] ℝ).prod ((0 : ℝ →L[ℝ] R3).prod (ContinuousLinearMap.toSpanSingleton ℝ d))) :=
    (hasMFDerivAt_const u (1 : ℝ)).prodMk ((hasMFDerivAt_const x (1 : ℝ)).prodMk
      ((ContinuousLinearMap.toSpanSingleton ℝ d).hasFDerivAt.hasMFDerivAt))
  have hd' : MDifferentiableAt familyModel 𝓘(ℝ, FrameSpace) f (u, x, (1 : ℝ) • d) := by
    rw [one_smul]
    exact hd.mdifferentiableAt (by simp)
  have h1 := (hd'.hasMFDerivAt.comp 1 hline).mfderiv
  have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, FrameSpace) (fun c : ℝ => f (u, x, c • d)) 1 =
      ContinuousLinearMap.toSpanSingleton ℝ ((0, (f (u, x, d)).2.1, 0) : FrameSpace) := by
    have hev : (fun c : ℝ => f (u, x, c • d)) =ᶠ[𝓝 1]
        fun c => scaleFrame c (f (u, x, d)) := by
      filter_upwards [isOpen_ne.mem_nhds (one_ne_zero : (1 : ℝ) ≠ 0)] with c hc
      exact hf c hc (u, x, d)
    rw [hev.mfderiv_eq]
    refine HasMFDerivAt.mfderiv ?_
    refine hasMFDerivAt_iff_hasFDerivAt.2 ?_
    simp only [scaleFrame_apply]
    have h : HasDerivAt (fun c : ℝ => (((f (u, x, d)).1, c • (f (u, x, d)).2.1,
        (f (u, x, d)).2.2) : FrameSpace)) (0, (1 : ℝ) • (f (u, x, d)).2.1, 0) 1 :=
      HasDerivAt.prodMk (hasDerivAt_const (1 : ℝ) _)
        (HasDerivAt.prodMk ((hasDerivAt_id (1 : ℝ)).smul_const _) (hasDerivAt_const (1 : ℝ) _))
    rw [one_smul] at h
    exact h.hasFDerivAt
  have h3 := (DFunLike.congr_fun (h1.symm.trans h2) (1 : ℝ) :)
  simp only [frameMotion]
  have key : ∀ d' : R3, d' = d → mfderiv familyModel 𝓘(ℝ, FrameSpace) f (u, x, d')
      ((0, 0, (1 : ℝ) • d) : ℝ × (R3 × R3)) = ((1 : ℝ) • (0, (f (u, x, d)).2.1, 0) : FrameSpace) →
      mfderiv familyModel 𝓘(ℝ, FrameSpace) f (u, x, d) ((0, 0, d) : ℝ × (R3 × R3)) =
        ((0, (f (u, x, d)).2.1, 0) : FrameSpace) := by
    intro d' e h
    subst e
    rw [one_smul, one_smul] at h
    exact h
  exact key _ (one_smul ℝ d) h3

theorem pullback_frame_one (f : ℝ × (M × R3) → FrameSpace)
    (η : (z : FrameSpace) → TangentSpace 𝓘(ℝ, FrameSpace) z [⋀^Fin 1]→L[ℝ] ℝ)
    (q : ℝ × (M × R3)) (X : ℝ × (R3 × R3)) :
    Manifold.pullback familyModel 𝓘(ℝ, FrameSpace) f η q ![X] = η (f q) ![frameMotion f q X] := by
  rw [Manifold.pullback_apply]
  refine congrArg _ (funext fun i => ?_)
  fin_cases i
  rfl

theorem pullback_frame_two (f : ℝ × (M × R3) → FrameSpace)
    (η : (z : FrameSpace) → TangentSpace 𝓘(ℝ, FrameSpace) z [⋀^Fin 2]→L[ℝ] ℝ)
    (q : ℝ × (M × R3)) (X Z : ℝ × (R3 × R3)) :
    Manifold.pullback familyModel 𝓘(ℝ, FrameSpace) f η q ![X, Z] =
      η (f q) ![frameMotion f q X, frameMotion f q Z] := by
  rw [Manifold.pullback_apply]
  refine congrArg _ (funext fun i => ?_)
  fin_cases i <;> rfl

theorem framingPrimitive_apply (q : ℝ × (M × R3)) (X : ℝ × (R3 × R3)) :
    framingPrimitive r q ![X] =
      rotationForm (turningPoint r q) ![frameMotion (turningPoint r) q X] +
        rotationForm (alignPoint r q) ![frameMotion (alignPoint r) q X] :=
  congrArg₂ (· + ·) (pullback_frame_one _ rotationForm q X) (pullback_frame_one _ rotationForm q X)

theorem framingData_apply (q : ℝ × (M × R3)) (X Z : ℝ × (R3 × R3)) :
    framingData r q ![X, Z] = solidAngleForm q.2.2 ![X.2.2, Z.2.2] +
      (Manifold.extDeriv 𝓘(ℝ, FrameSpace) rotationForm (turningPoint r q)
          ![frameMotion (turningPoint r) q X, frameMotion (turningPoint r) q Z] +
        Manifold.extDeriv 𝓘(ℝ, FrameSpace) rotationForm (alignPoint r q)
          ![frameMotion (alignPoint r) q X, frameMotion (alignPoint r) q Z]) := by
  exact congrArg₂ (· + ·) (directionForm_apply q X Z)
    (congrArg₂ (· + ·) (pullback_frame_two _ _ q X Z) (pullback_frame_two _ _ q X Z))

variable {r} (hdet : ∀ x, 0 < tripleDet (r x 0) (r x 1) (r x 2))
  (hr : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → R3) ∞ r)

include hdet hr

/-- The primitive gets the sign of the factor. -/
theorem framingPrimitive_smul {c : ℝ} (hc : c ≠ 0) {q : ℝ × (M × R3)} (hq : q ∈ directionsSet)
    (s : ℝ) (a v : R3) :
    framingPrimitive r (scalePoint c q) ![(s, a, c • v)] =
      c / |c| * framingPrimitive r q ![(s, a, v)] := by
  obtain ⟨ht, ha⟩ : (∀ q, turningPoint r (scalePoint c q) = scaleFrame c (turningPoint r q)) ∧
      ∀ q, alignPoint r (scalePoint c q) = scaleFrame c (alignPoint r q) :=
    ⟨fun q => (points_scalePoint r hc q).1, fun q => (points_scalePoint r hc q).2⟩
  rw [framingPrimitive_apply, framingPrimitive_apply,
    mfderiv_scalePoint hc ht (fun p hp => (contMDiffAt_points hdet hr hp).2.1) hq,
    mfderiv_scalePoint hc ha (fun p hp => (contMDiffAt_points hdet hr hp).2.2) hq, ht, ha,
    rotationForm_smul, rotationForm_smul, mul_add]

/-- The data gets the sign of the factor. -/
theorem framingData_smul {c : ℝ} (hc : c ≠ 0) {q : ℝ × (M × R3)} (hq : q ∈ directionsSet)
    (s s' : ℝ) (a a' v v' : R3) :
    framingData r (scalePoint c q) ![(s, a, c • v), (s', a', c • v')] =
      c / |c| * framingData r q ![(s, a, v), (s', a', v')] := by
  obtain ⟨ht, ha⟩ : (∀ q, turningPoint r (scalePoint c q) = scaleFrame c (turningPoint r q)) ∧
      ∀ q, alignPoint r (scalePoint c q) = scaleFrame c (alignPoint r q) :=
    ⟨fun q => (points_scalePoint r hc q).1, fun q => (points_scalePoint r hc q).2⟩
  obtain ⟨h1, h2⟩ := mapsTo_points hdet
  have hd1 := fun p hp => (contMDiffAt_points hdet hr (q := p) hp).2.1
  have hd2 := fun p hp => (contMDiffAt_points hdet hr (q := p) hp).2.2
  rw [framingData_apply, framingData_apply,
    mfderiv_scalePoint hc ht hd1 hq, mfderiv_scalePoint hc ht hd1 hq,
    mfderiv_scalePoint hc ha hd2 hq, mfderiv_scalePoint hc ha hd2 hq, ht, ha,
    extDeriv_rotationForm_smul hc (h1 hq), extDeriv_rotationForm_smul hc (h2 hq)]
  simp only [scalePoint, solidAngleForm_smul hc]
  ring

/-- Both kill the radial vector. -/
theorem framing_radial {q : ℝ × (M × R3)} (hq : q ∈ directionsSet) (X : ℝ × (R3 × R3)) :
    framingPrimitive r q ![(0, 0, q.2.2)] = 0 ∧ framingData r q ![(0, 0, q.2.2), X] = 0 := by
  obtain ⟨-, h1, h2⟩ := contMDiffAt_points hdet hr hq
  obtain ⟨m1, m2⟩ := mapsTo_points hdet
  have e1 := mfderiv_radial (fun c hc p => (points_scalePoint r hc p).1) h1
  have e2 := mfderiv_radial (fun c hc p => (points_scalePoint r hc p).2) h2
  constructor
  · rw [framingPrimitive_apply, e1, e2, rotationForm_radial, rotationForm_radial,
      add_zero]
  · rw [framingData_apply, e1, e2, extDeriv_rotationForm_radial (m1 hq),
      extDeriv_rotationForm_radial (m2 hq), add_zero, add_zero]
    exact (solidBilinear_radial q.2.2 X.2.2).1

/-- The primitive is odd and basic in the direction. -/
theorem framingPrimitive_odd_basic {u : ℝ} {x : M} {d : R3} (hd : d ≠ 0) (s : ℝ) (a v : R3) :
    framingPrimitive r (u, x, -d) ![(s, a, -v)] = -framingPrimitive r (u, x, d) ![(s, a, v)] ∧
      ∀ c t : ℝ, 0 < c → framingPrimitive r (u, x, c • d) ![(s, a, c • v + t • d)] =
        framingPrimitive r (u, x, d) ![(s, a, v)] := by
  constructor
  · have := framingPrimitive_smul hdet hr (c := -1) (by norm_num) (q := (u, x, d)) hd s a v
    rw [show scalePoint (-1) (u, x, d) = (u, x, -d) by simp [scalePoint], abs_neg, abs_one,
      div_one, neg_one_mul, neg_one_smul] at this
    exact this
  · intro c t hc
    have h1 := framingPrimitive_smul hdet hr hc.ne' (q := (u, x, d)) hd s a (v + (t / c) • d)
    rw [smul_add, smul_smul, mul_div_cancel₀ t hc.ne', abs_of_pos hc, div_self hc.ne',
      one_mul] at h1
    refine h1.trans ?_
    have hz := (framing_radial hdet hr (q := (u, x, d)) hd 0).1
    generalize hw : framingPrimitive r (u, x, d) = w at hz ⊢
    have e : ((s, a, v + (t / c) • d) : ℝ × (R3 × R3)) = (s, a, v) + (t / c) • (0, 0, d) := by simp
    rw [e]
    erw [w.vecCons_add ![] (s, a, v) ((t / c) • (0, 0, d)),
      w.vecCons_smul ![] (t / c) (0, 0, d), hz, smul_zero, add_zero]

variable [IsManifold (𝓡 3) ∞ M]

/-- **The data satisfies the conditions of boundary data.** -/
theorem isBoundaryData_framingData {e : R3 → M} (he : ContinuousAt e 0)
    (hstd : ∀ᶠ y in 𝓝 (e 0), r y = fun i => EuclideanSpace.single i 1) :
    IsBoundaryData e (framingData r) := by
  refine ⟨fun p₀ => ?_, fun q _ hq => extDeriv_framingData hdet hr hq,
    fun u x d _ hd s s' a a' v v' => ?_, fun u x d _ hd s a v => ?_,
    fun u x d c _ hd hc s s' a a' v v' => ?_, ?_⟩
  · refine (contDiffOn_formInChartB_of_forall (isSmoothFormOn_framingData hdet hr) p₀).mono
      (inter_subset_inter_right _ (preimage_mono fun q hq => hq.2))
  · have := framingData_smul hdet hr (c := -1) (by norm_num) (q := (u, x, d)) hd s s' a a' v v'
    rw [show scalePoint (-1) (u, x, d) = (u, x, -d) by simp [scalePoint], abs_neg, abs_one,
      div_one, neg_one_mul, neg_one_smul, neg_one_smul] at this
    exact this
  · exact (framing_radial hdet hr (q := (u, x, d)) hd (s, a, v)).2
  · have := framingData_smul hdet hr hc.ne' (q := (u, x, d)) hd s s' a a' v v'
    simp only [scalePoint, abs_of_pos hc, div_self hc.ne', one_mul] at this
    exact this
  · obtain ⟨ρ, hρ, hball⟩ :=
      Metric.eventually_nhds_iff_ball.1 (he.eventually hstd.eventually_nhds)
    refine ⟨ρ, hρ, fun u w d _ hw hd s s' a a' v v' => ?_⟩
    rw [(framingData_eq_directionForm hdet hr (q := (u, e w, d)) hd
      (hball w (by simpa using hw))).2]
    exact directionForm_apply (u, e w, d) (s, a, v) (s', a', v')

end Manifold3.KKT

end
