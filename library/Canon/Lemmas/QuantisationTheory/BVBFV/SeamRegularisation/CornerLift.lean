/-
The integrals of the routes at the centre of the wrong quadrant, lifted to a tube.
-/
import Canon.Lemmas.Manifold.Propagator.ModelSpace
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.CornerBand

/-!
# The loop at the centre of the wrong quadrant

At the heights `(5 w, -5 w)` both routes are `w` times the routes of width one.  Read on a tube of
a seam in a Euclidean space, the integral of a form along them is therefore bounded by the width
times the form at heights of at most ten widths: one height vector is of the order of the width,
the others of order one.

## Main definitions

* `QuantisationTheory.BVBFV.SeamRegularisation.tubeLift`: a retraction on both points, the heights
  kept.
* `QuantisationTheory.BVBFV.SeamRegularisation.liftedForm`: a form pulled back by it.
* `QuantisationTheory.BVBFV.SeamRegularisation.centreLift`: the centres over the tube.
* `QuantisationTheory.BVBFV.SeamRegularisation.centredLoop`: the loop there.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.exists_norm_centredLoop_le`
* `QuantisationTheory.BVBFV.SeamRegularisation.centredLoop_properties`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Manifold MeasureTheory
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

/-- The centre of the wrong quadrant. -/
def centreHeights (w : ℝ) : ℝ × ℝ × ℝ :=
  (5 * w, -(5 * w), w)

theorem contDiff_centreHeights : ContDiff ℝ ∞ centreHeights :=
  (contDiff_const.mul contDiff_id).prodMk ((contDiff_const.mul contDiff_id).neg.prodMk contDiff_id)

/-- The heights of the loop at one width: at most ten widths, one of them above the width. -/
def loopHeights (w : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {h | |h.1| ≤ 10 * w ∧ |h.2.1| ≤ 10 * w ∧ h.2.2 = w ∧ (w < |h.1| ∨ w < |h.2.1|)}

theorem centreHeights_mem {δ w : ℝ} (hw : w ∈ Ioo 0 (δ / 10)) :
    centreHeights w ∈ heightDomain δ := by
  refine ⟨?_, ?_, hw.1, ?_⟩ <;> simp only [centreHeights, abs_neg]
  · rw [abs_of_pos (by linarith [hw.1])]
    linarith [hw.1, hw.2]
  · rw [abs_of_pos (by linarith [hw.1])]
    linarith [hw.1, hw.2]
  · linarith [hw.1, hw.2]

/-- The pushed heights are homogeneous. -/
theorem pushed_smul {w : ℝ} (hw : 0 < w) (h : ℝ × ℝ × ℝ) :
    pushedFirst (w • h) = w * pushedFirst h ∧ pushedSecond (w • h) = w * pushedSecond h := by
  have hsq : ∀ ε a : ℝ, squashHeight (w * ε) (w * a) 1 = w * squashHeight ε a 1 := fun ε a => by
    unfold squashHeight
    rw [mul_div_mul_left a ε hw.ne', mul_assoc]
  constructor
  · simp only [pushedFirst, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, ← mul_neg, hsq]
  · simp only [pushedSecond, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hsq]

/-- The pushed heights of both routes are homogeneous. -/
theorem cornerHeights_smul {w : ℝ} (hw : 0 < w) (h : ℝ × ℝ × ℝ) :
    cornerHeights (w • h) = w • cornerHeights h :=
  Prod.ext (pushed_smul hw h).1 (Prod.ext (pushed_smul hw h).2 rfl)

/-- The stages are homogeneous. -/
theorem stage_smul {w : ℝ} (hw : 0 < w) (h : ℝ × ℝ × ℝ) (τ : ℝ) :
    moveFirst (w • h, τ) = w • moveFirst (h, τ) ∧ moveSecond (w • h, τ) = w • moveSecond (h, τ) ∧
      setFirst (w • h) = w • setFirst h ∧ setSecond (w • h) = w • setSecond h := by
  obtain ⟨h1, h2⟩ := pushed_smul hw h
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [moveFirst, h1, Prod.smul_mk, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    refine Prod.ext (by ring) rfl
  · simp only [moveSecond, h2, Prod.smul_mk, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    refine Prod.ext rfl (Prod.ext (by ring) rfl)
  · exact Prod.ext h1 rfl
  · exact Prod.ext rfl (Prod.ext h2 rfl)

variable {k q N : ℕ} {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin k)) S]
  [IsManifold (𝓡 k) ∞ S] {δ : ℝ}
  {Φ : (z : (S × S) × (ℝ × ℝ × ℝ)) →
    TangentSpace (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) z [⋀^Fin (q + 1)]→L[ℝ] ℝ}
  {r : EuclideanSpace ℝ (Fin N) → S} {U₀ : Set (EuclideanSpace ℝ (Fin N))}

/-- A retraction on both points, the heights kept. -/
def tubeLift (r : EuclideanSpace ℝ (Fin N) → S)
    (z : (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × (ℝ × ℝ × ℝ)) :
    (S × S) × (ℝ × ℝ × ℝ) :=
  ((r z.1.1, r z.1.2), z.2)

/-- The centres over the tube. -/
def centreLift (r : EuclideanSpace ℝ (Fin N) → S)
    (z : (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × ℝ) :
    (S × S) × (ℝ × ℝ × ℝ) :=
  ((r z.1.1, r z.1.2), centreHeights z.2)

/-- A form pulled back to the tube times the heights. -/
def liftedForm (r : EuclideanSpace ℝ (Fin N) → S) (Φ : (z : (S × S) × (ℝ × ℝ × ℝ)) →
    TangentSpace (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) z [⋀^Fin (q + 1)]→L[ℝ] ℝ) :
    (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × (ℝ × ℝ × ℝ) →
      ((EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × (ℝ × ℝ × ℝ))
        [⋀^Fin (q + 1)]→L[ℝ] ℝ :=
  Manifold.pullback 𝓘(ℝ, (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × (ℝ × ℝ × ℝ))
    (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) (tubeLift r) Φ

/-- The loop at the centres, on the tube. -/
def centredLoop (r : EuclideanSpace ℝ (Fin N) → S) (Φ : (z : (S × S) × (ℝ × ℝ × ℝ)) →
    TangentSpace (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) z [⋀^Fin (q + 1)]→L[ℝ] ℝ) :
    (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × ℝ →
      ((EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × ℝ) [⋀^Fin q]→L[ℝ] ℝ :=
  Manifold.pullback 𝓘(ℝ, (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × ℝ)
    (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) (centreLift r) (loopIntegral Φ)

omit [IsManifold (𝓡 k) ∞ S] in
/-- The lifts are smooth over the tube. -/
theorem contMDiffAt_tubeLift (hU₀ : IsOpen U₀) (hr : ContMDiffOn (𝓡 N) (𝓡 k) ∞ r U₀)
    {y : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)} (hy : y ∈ U₀ ×ˢ U₀) :
    (∀ h, ContMDiffAt 𝓘(ℝ, (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × (ℝ × ℝ × ℝ))
        (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) ∞ (tubeLift r) (y, h)) ∧
      ∀ w, ContMDiffAt 𝓘(ℝ, (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × ℝ)
        (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) ∞ (centreLift r) (y, w) := by
  have h1 := hr.contMDiffAt (hU₀.mem_nhds hy.1)
  have h2 := hr.contMDiffAt (hU₀.mem_nhds hy.2)
  exact ⟨fun h =>
    ((h1.comp (y, h) contDiffAt_fst.fst.contMDiffAt).prodMk
      (h2.comp (y, h) contDiffAt_fst.snd.contMDiffAt)).prodMk contDiffAt_snd.contMDiffAt,
    fun w =>
    ((h1.comp (y, w) contDiffAt_fst.fst.contMDiffAt).prodMk
      (h2.comp (y, w) contDiffAt_fst.snd.contMDiffAt)).prodMk
        (contDiff_centreHeights.contDiffAt.comp (y, w) contDiffAt_snd).contMDiffAt⟩

/-- **One homogeneous stage at the centre** is bounded by the width times the form. -/
theorem exists_norm_centred_stage_le (hΦ : IsClosedOffCorner δ Φ) (hU₀ : IsOpen U₀)
    (hr : ContMDiffOn (𝓡 N) (𝓡 k) ∞ r U₀) {f : (ℝ × ℝ × ℝ) × ℝ → ℝ × ℝ × ℝ}
    {γ : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ) (hγ1 : ∀ τ, γ τ ∈ loopHeights 1)
    (hf : ∀ h : ℝ × ℝ × ℝ, 0 < h.2.2 → ∀ τ, ContDiffAt ℝ ∞ f (h, τ))
    (hhom : ∀ w, 0 < w → ∀ τ, f (centreHeights w, τ) = w • γ τ) :
    ∃ C, 0 ≤ C ∧ ∀ y ∈ U₀ ×ˢ U₀, ∀ w ∈ Ioo 0 (δ / 10), ∀ m : ℝ, 0 ≤ m →
      (∀ h ∈ loopHeights w, w * ‖liftedForm r Φ (y, h)‖ ≤ m) →
      ‖(show ((EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × ℝ) [⋀^Fin q]→L[ℝ] ℝ from
        Manifold.pullback 𝓘(ℝ, (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × ℝ) _
          (centreLift r) (stageIntegral Φ f) (y, w))‖ ≤ C * m := by
  have hc := hγ.continuous
  have hc' : Continuous (deriv γ) := hγ.continuous_deriv (by simp)
  obtain ⟨G, hG⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  obtain ⟨G', hG'⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc'.continuousOn
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG 0 ⟨le_rfl, zero_le_one⟩)
  have hG'0 : 0 ≤ G' := (norm_nonneg _).trans (hG' 0 ⟨le_rfl, zero_le_one⟩)
  refine ⟨G' * (1 + G) ^ q, by positivity, fun y hy w hw m hm hb => ?_⟩
  set z₀ : (S × S) × (ℝ × ℝ × ℝ) := centreLift r (y, w)
  have hwγ : ∀ τ, w • γ τ ∈ loopHeights w := fun τ => by
    obtain ⟨a1, a2, a3, a4⟩ := hγ1 τ
    simp only [loopHeights, mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul,
      abs_of_pos hw.1]
    refine ⟨by nlinarith [hw.1], by nlinarith [hw.1], by rw [a3, mul_one], ?_⟩
    exact a4.imp (fun h => by nlinarith [hw.1]) fun h => by nlinarith [hw.1]
  have hoff : ∀ τ, (z₀.1, f (z₀.2, τ)) ∈ offCorner S δ := fun τ => by
    rw [show f (z₀.2, τ) = w • γ τ from hhom w hw.1 τ]
    obtain ⟨a1, a2, a3, a4⟩ := hwγ τ
    refine ⟨⟨by linarith [hw.2], by linarith [hw.2], ?_⟩, Or.inr ?_⟩
    · rw [a3]
      exact ⟨hw.1, by linarith [hw.1, hw.2]⟩
    · rwa [a3]
  set σ := Manifold.pullback ((((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)).prod 𝓘(ℝ))
    (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) (liftHeights f) Φ with hσ
  have hlift : ∀ τ, ContMDiffAt ((((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)).prod 𝓘(ℝ))
      (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) ∞ (liftHeights f) (z₀, τ) := fun τ =>
    contMDiffAt_liftHeights (hf (centreHeights w) hw.1 τ)
  obtain ⟨htube, hcentre⟩ := contMDiffAt_tubeLift (k := k) hU₀ hr hy
  refine ContinuousAlternatingMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg hG'0 (by positivity)) hm) fun v => ?_
  set u : Fin q → (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) × (ℝ × ℝ × ℝ) := fun i =>
    mfderiv 𝓘(ℝ, (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × ℝ)
      (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) (centreLift r) (y, w) (v i)
  have hval : ∀ τ, timeInsertion ((EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) ×
        (ℝ × ℝ × ℝ)) q (σ (z₀, τ)) u =
      liftedForm r Φ (y, w • γ τ)
        (Fin.cons (0, w • deriv γ τ) fun i => ((v i).1, (v i).2 • γ τ)) := by
    intro τ
    refine (timeInsertion_apply _ u).trans ?_
    refine (Manifold.pullback_apply _ _ _ _).trans ?_
    show _ = Φ (tubeLift r (y, w • γ τ)) fun i : Fin (q + 1) =>
      mfderiv 𝓘(ℝ, (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × (ℝ × ℝ × ℝ))
        (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) (tubeLift r) (y, w • γ τ)
        (Fin.cons (α := fun _ : Fin (q + 1) => (EuclideanSpace ℝ (Fin N) ×
          EuclideanSpace ℝ (Fin N)) × (ℝ × ℝ × ℝ)) (0, w • deriv γ τ)
          (fun i => ((v i).1, (v i).2 • γ τ)) i)
    have hpt : liftHeights f (z₀, τ) = tubeLift r (y, w • γ τ) :=
      Prod.ext rfl (hhom w hw.1 τ)
    have hlm := (hlift τ).mdifferentiableAt (by simp)
    have htm := (htube (w • γ τ)).mdifferentiableAt (by simp)
    have ht : mfderiv ((((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)).prod 𝓘(ℝ))
        (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) (liftHeights f) (z₀, τ) ((0, 1) :
          ((EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) × (ℝ × ℝ × ℝ)) × ℝ) =
        mfderiv 𝓘(ℝ, (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × (ℝ × ℝ × ℝ))
          (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) (tubeLift r) (y, w • γ τ)
          (0, w • deriv γ τ) := by
      have e : (fun s : ℝ => liftHeights f (z₀, s)) = fun s => tubeLift r (y, w • γ s) :=
        funext fun s => Prod.ext rfl (hhom w hw.1 s)
      have hin : HasDerivAt (fun s : ℝ => (y, w • γ s)) (0, w • deriv γ τ) τ :=
        (hasDerivAt_const τ y).prodMk ((hγ.differentiable (by simp) τ).hasDerivAt.const_smul w)
      have l : mfderiv 𝓘(ℝ) _ (fun s : ℝ => liftHeights f (z₀, s)) τ (1 : ℝ) = _ :=
        mfderiv_comp_apply (g := liftHeights f) (f := fun s : ℝ => (z₀, s)) τ hlm
          (mdifferentiableAt_const.prodMk mdifferentiableAt_id) (1 : ℝ)
      rw [e] at l
      have l' : mfderiv 𝓘(ℝ) _ (fun s : ℝ => tubeLift r (y, w • γ s)) τ (1 : ℝ) = _ :=
        mfderiv_comp_apply (g := tubeLift r) (f := fun s : ℝ => (y, w • γ s)) τ htm
          hin.differentiableAt.mdifferentiableAt (1 : ℝ)
      refine ((congrArg _ ?_).trans (l.symm.trans l')).trans (congrArg _ ?_)
      · have d : HasMFDerivAt 𝓘(ℝ)
            ((((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)).prod 𝓘(ℝ)) (fun s : ℝ => (z₀, s)) τ
            ((0 : ℝ →L[ℝ] (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) ×
              (ℝ × ℝ × ℝ)).prod (ContinuousLinearMap.id ℝ ℝ)) :=
          (hasMFDerivAt_const z₀ τ).prodMk (hasMFDerivAt_id τ)
        rw [d.mfderiv]
        rfl
      · rw [mfderiv_eq_fderiv, hin.hasFDerivAt.fderiv]
        exact one_smul ℝ ((0, w • deriv γ τ) :
          (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × (ℝ × ℝ × ℝ))
    have hh : ∀ i, mfderiv ((((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)).prod 𝓘(ℝ))
        (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) (liftHeights f) (z₀, τ) ((u i, 0) :
          ((EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) × (ℝ × ℝ × ℝ)) × ℝ) =
        mfderiv 𝓘(ℝ, (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × (ℝ × ℝ × ℝ))
          (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) (tubeLift r) (y, w • γ τ)
          ((v i).1, (v i).2 • γ τ) := by
      intro i
      set L : (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × ℝ →L[ℝ]
          (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × (ℝ × ℝ × ℝ) :=
        (ContinuousLinearMap.id ℝ _).prodMap (ContinuousLinearMap.toSpanSingleton ℝ (γ τ)) with hL
      have e : (fun z => liftHeights f (centreLift r z, τ)) =ᶠ[𝓝 (y, w)]
          fun z => tubeLift r (L z) := by
        filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds
          (show (0 : ℝ) < (y, w).2 from hw.1)] with z hz
        exact Prod.ext rfl (hhom z.2 hz τ)
      have hcm := (hcentre w).mdifferentiableAt (by simp)
      have l : mfderiv 𝓘(ℝ, (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × ℝ) _
          (fun z => liftHeights f (centreLift r z, τ)) (y, w) (v i) = _ :=
        mfderiv_comp_apply (g := liftHeights f) (f := fun z => (centreLift r z, τ)) (y, w) hlm
          (hcm.prodMk mdifferentiableAt_const) (v i)
      rw [e.mfderiv_eq] at l
      have l' : mfderiv 𝓘(ℝ, (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × ℝ) _
          (fun z => tubeLift r (L z)) (y, w) (v i) = _ :=
        mfderiv_comp_apply (g := tubeLift r) (f := L) (y, w) htm
          L.differentiableAt.mdifferentiableAt (v i)
      refine ((congrArg _ ?_).trans (l.symm.trans l')).trans (congrArg _ ?_)
      · have d : HasMFDerivAt 𝓘(ℝ, (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × ℝ)
            ((((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)).prod 𝓘(ℝ))
            (fun z => (centreLift r z, τ)) (y, w)
            (ContinuousLinearMap.prod (mfderiv
              𝓘(ℝ, (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × ℝ)
              (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) (centreLift r) (y, w))
              (0 : (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × ℝ →L[ℝ] ℝ)) :=
          hcm.hasMFDerivAt.prodMk (hasMFDerivAt_const τ (y, w))
        rw [d.mfderiv]
        rfl
      · rw [mfderiv_eq_fderiv, L.fderiv]
        rfl
    rw [hpt]
    refine congrArg _ (funext (Fin.cases ?_ fun i => ?_))
    · simp only [Fin.cons_zero]
      exact ht
    · simp only [Fin.cons_succ]
      exact hh i
  have hnhds : IsOpen {z : (S × S) × (ℝ × ℝ × ℝ) | 0 < z.2.2.2} :=
    isOpen_lt continuous_const (by fun_prop)
  have hopen : ∃ O : Set ((S × S) × (ℝ × ℝ × ℝ)), z₀ ∈ O ∧
      IsSmoothFormOn ((((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)).prod 𝓘(ℝ))
        (O ×ˢ (univ : Set ℝ)) σ := by
    refine ⟨{z₀}, rfl, fun x hx => ?_⟩
    obtain ⟨hx1 : x.1 = z₀, -⟩ := hx
    exact contDiffWithinAt_formInChart_pullback
      (by
        filter_upwards [(hnhds.prod isOpen_univ).mem_nhds (show x ∈ _ ×ˢ univ from
          ⟨show 0 < x.1.2.2.2 by rw [hx1]; exact hw.1, trivial⟩)] with x' hx'
        exact contMDiffAt_liftHeights (hf x'.1.2 hx'.1 x'.2))
      (hΦ.1 _ (show (x.1.1, f (x.1.2, x.2)) ∈ offCorner S δ by rw [hx1]; exact hoff _))
  obtain ⟨O, hzO, hσs⟩ := hopen
  have hint : ‖stageIntegral Φ f z₀ u‖ ≤ G' * (1 + G) ^ q * m * ∏ i, ‖v i‖ := by
    rw [stageIntegral, timeIntegral_apply hσs hzO BoundarylessManifold.isInteriorPoint]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ => ?_).trans_eq
      (by rw [sub_zero, abs_one, mul_one])
    rw [uIoc_of_le zero_le_one] at hτ
    have hτ' : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2⟩
    refine ((congrArg _ ((timeInsertion_apply _ u).symm.trans (hval τ))).le.trans
      (ContinuousAlternatingMap.le_opNorm _ _)).trans ?_
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have h1 : ‖((0, w • deriv γ τ) : (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) ×
        (ℝ × ℝ × ℝ))‖ ≤ w * G' := by
      rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), norm_smul, Real.norm_eq_abs,
        abs_of_pos hw.1]
      exact mul_le_mul_of_nonneg_left (hG' τ hτ') hw.1.le
    have h2 : ∀ i, ‖(((v i).1, (v i).2 • γ τ) : (EuclideanSpace ℝ (Fin N) ×
        EuclideanSpace ℝ (Fin N)) × (ℝ × ℝ × ℝ))‖ ≤ (1 + G) * ‖v i‖ := fun i => by
      rw [Prod.norm_def, norm_smul]
      refine max_le ((norm_fst_le (v i)).trans (le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right hG0))) ?_
      exact (mul_le_mul (norm_snd_le (v i)) (hG τ hτ') (norm_nonneg _) (norm_nonneg _)).trans
        (by nlinarith [norm_nonneg (v i)])
    have h3 : (∏ i, ‖(((v i).1, (v i).2 • γ τ) : (EuclideanSpace ℝ (Fin N) ×
        EuclideanSpace ℝ (Fin N)) × (ℝ × ℝ × ℝ))‖) ≤ (1 + G) ^ q * ∏ i, ‖v i‖ := by
      refine (Finset.prod_le_prod (fun i _ => norm_nonneg _) fun i _ => h2 i).trans_eq ?_
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    calc ‖liftedForm r Φ (y, w • γ τ)‖ * (‖((0, w • deriv γ τ) : (EuclideanSpace ℝ (Fin N) ×
          EuclideanSpace ℝ (Fin N)) × (ℝ × ℝ × ℝ))‖ * ∏ i, ‖(((v i).1, (v i).2 • γ τ) :
          (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × (ℝ × ℝ × ℝ))‖)
        ≤ ‖liftedForm r Φ (y, w • γ τ)‖ * (w * G' * ((1 + G) ^ q * ∏ i, ‖v i‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h1 h3 (Finset.prod_nonneg fun i _ => norm_nonneg _)
            (mul_nonneg hw.1.le hG'0)) (norm_nonneg _)
      _ = w * ‖liftedForm r Φ (y, w • γ τ)‖ * (G' * ((1 + G) ^ q * ∏ i, ‖v i‖)) := by ring
      _ ≤ m * (G' * ((1 + G) ^ q * ∏ i, ‖v i‖)) := mul_le_mul_of_nonneg_right
          (hb _ (hwγ τ)) (by positivity)
      _ = G' * (1 + G) ^ q * m * ∏ i, ‖v i‖ := by ring
  exact hint

variable [T2Space S]

omit [IsManifold (𝓡 k) ∞ S] [T2Space S] in
/-- The stages at width one, from the centre. -/
theorem unitStage_mem (τ : ℝ) :
    moveSecond (centreHeights 1, τ) ∈ loopHeights 1 ∧
      moveFirst (setSecond (centreHeights 1), τ) ∈ loopHeights 1 ∧
      moveFirst (centreHeights 1, τ) ∈ loopHeights 1 ∧
      moveSecond (setFirst (centreHeights 1), τ) ∈ loopHeights 1 := by
  have hc : centreHeights 1 ∈ heightDomain 10 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [centreHeights]
  obtain ⟨-, hp1, -, hp2⟩ := pushed_mem hc
  have key : ∀ h : ℝ × ℝ × ℝ, h ∈ heightDomain 10 → h.2.2 = 1 → 1 < |h.1| ∨ 1 < |h.2.1| →
      h ∈ loopHeights 1 := fun h hh hw hab =>
    ⟨by linarith [hh.1], by linarith [hh.2.1], hw, hab⟩
  exact ⟨key _ (moveSecond_mem hc τ) rfl (Or.inl (by norm_num [moveSecond, centreHeights])),
    key _ (moveFirst_mem (setSecond_mem hc) τ) rfl (Or.inr hp2),
    key _ (moveFirst_mem hc τ) rfl (Or.inr (by norm_num [moveFirst, centreHeights])),
    key _ (moveSecond_mem (setFirst_mem hc) τ) rfl (Or.inl hp1)⟩

omit [T2Space S] in
/-- **The loop at the centre** is bounded by the width times the form at heights of ten widths. -/
theorem exists_norm_centredLoop_le (hΦ : IsClosedOffCorner δ Φ) (hU₀ : IsOpen U₀)
    (hr : ContMDiffOn (𝓡 N) (𝓡 k) ∞ r U₀) :
    ∃ C, 0 ≤ C ∧ ∀ y ∈ U₀ ×ˢ U₀, ∀ w ∈ Ioo 0 (δ / 10), ∀ m : ℝ, 0 ≤ m →
      (∀ h ∈ loopHeights w, w * ‖liftedForm r Φ (y, h)‖ ≤ m) →
      ‖centredLoop r Φ (y, w)‖ ≤ C * m := by
  have hc1 : ∀ w, centreHeights w = w • centreHeights 1 := fun w => by
    simp only [centreHeights, Prod.smul_mk, smul_eq_mul]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [mul_comm]
  have h0 : (0 : ℝ) < (centreHeights 1).2.2 := one_pos
  obtain ⟨C₁, hC₁, h₁⟩ := exists_norm_centred_stage_le hΦ hU₀ hr (f := moveSecond)
    (γ := fun τ => moveSecond (centreHeights 1, τ))
    (contDiff_iff_contDiffAt.2 fun τ => (contDiffAt_moveSecond h0 τ).comp τ
      (f := fun τ => (centreHeights 1, τ)) (contDiffAt_const.prodMk contDiffAt_id))
    (fun τ => (unitStage_mem τ).1) (fun h hh τ => contDiffAt_moveSecond hh τ)
    fun w hw τ => by rw [hc1, (stage_smul hw _ τ).2.1]
  obtain ⟨C₂, hC₂, h₂⟩ := exists_norm_centred_stage_le hΦ hU₀ hr
    (f := fun x => moveFirst (setSecond x.1, x.2))
    (γ := fun τ => moveFirst (setSecond (centreHeights 1), τ))
    (contDiff_iff_contDiffAt.2 fun τ =>
      (contDiffAt_moveFirst (h := setSecond (centreHeights 1)) h0 τ).comp τ
        (f := fun τ => (setSecond (centreHeights 1), τ)) (contDiffAt_const.prodMk contDiffAt_id))
    (fun τ => (unitStage_mem τ).2.1)
    (fun h hh τ => (contDiffAt_moveFirst (h := setSecond h) hh τ).comp (h, τ)
      (f := fun x : (ℝ × ℝ × ℝ) × ℝ => (setSecond x.1, x.2))
      (((contDiffAt_setSecond hh).comp (h, τ) contDiffAt_fst).prodMk contDiffAt_snd))
    fun w hw τ => by
      show moveFirst (setSecond (centreHeights w), τ) = _
      rw [hc1, (stage_smul hw _ τ).2.2.2, (stage_smul hw _ τ).1]
  obtain ⟨C₃, hC₃, h₃⟩ := exists_norm_centred_stage_le hΦ hU₀ hr (f := moveFirst)
    (γ := fun τ => moveFirst (centreHeights 1, τ))
    (contDiff_iff_contDiffAt.2 fun τ => (contDiffAt_moveFirst h0 τ).comp τ
      (f := fun τ => (centreHeights 1, τ)) (contDiffAt_const.prodMk contDiffAt_id))
    (fun τ => (unitStage_mem τ).2.2.1) (fun h hh τ => contDiffAt_moveFirst hh τ)
    fun w hw τ => by rw [hc1, (stage_smul hw _ τ).1]
  obtain ⟨C₄, hC₄, h₄⟩ := exists_norm_centred_stage_le hΦ hU₀ hr
    (f := fun x => moveSecond (setFirst x.1, x.2))
    (γ := fun τ => moveSecond (setFirst (centreHeights 1), τ))
    (contDiff_iff_contDiffAt.2 fun τ =>
      (contDiffAt_moveSecond (h := setFirst (centreHeights 1)) h0 τ).comp τ
        (f := fun τ => (setFirst (centreHeights 1), τ)) (contDiffAt_const.prodMk contDiffAt_id))
    (fun τ => (unitStage_mem τ).2.2.2)
    (fun h hh τ => (contDiffAt_moveSecond (h := setFirst h) hh τ).comp (h, τ)
      (f := fun x : (ℝ × ℝ × ℝ) × ℝ => (setFirst x.1, x.2))
      (((contDiffAt_setFirst hh).comp (h, τ) contDiffAt_fst).prodMk contDiffAt_snd))
    fun w hw τ => by
      show moveSecond (setFirst (centreHeights w), τ) = _
      rw [hc1, (stage_smul hw _ τ).2.2.1, (stage_smul hw _ τ).2.1]
  refine ⟨C₁ + C₂ + (C₃ + C₄), by positivity, fun y hy w hw m hm hb => ?_⟩
  have e₁ := h₁ y hy w hw m hm hb
  have e₂ := h₂ y hy w hw m hm hb
  have e₃ := h₃ y hy w hw m hm hb
  have e₄ := h₄ y hy w hw m hm hb
  have key : ∀ {a b c d : ((EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × ℝ)
      [⋀^Fin q]→L[ℝ] ℝ}, ‖a‖ ≤ C₁ * m → ‖b‖ ≤ C₂ * m → ‖c‖ ≤ C₃ * m → ‖d‖ ≤ C₄ * m →
      ‖a + b - (c + d)‖ ≤ (C₁ + C₂ + (C₃ + C₄)) * m := fun {a b c d} ha hb' hc hd => by
    linarith [norm_sub_le (a + b) (c + d), norm_add_le a b, norm_add_le c d]
  refine (le_of_eq (congrArg norm ?_)).trans (key e₁ e₂ e₃ e₄)
  exact ContinuousAlternatingMap.ext fun v => rfl

/-- **The loop at the centres** is smooth and closed on the tube. -/
theorem centredLoop_properties (hΦ : IsClosedOffCorner δ Φ) (hU₀ : IsOpen U₀)
    (hr : ContMDiffOn (𝓡 N) (𝓡 k) ∞ r U₀) :
    ContDiffOn ℝ ∞ (centredLoop r Φ) ((U₀ ×ˢ U₀) ×ˢ Ioo 0 (δ / 10)) ∧
      ∀ z ∈ (U₀ ×ˢ U₀) ×ˢ Ioo 0 (δ / 10), _root_.extDeriv (centredLoop r Φ) z = 0 := by
  obtain ⟨hs₁, hd₁⟩ := routeSecondFirst_properties hΦ
  obtain ⟨hs₂, hd₂⟩ := routeFirstSecond_properties hΦ
  set W := {z : (S × S) × (ℝ × ℝ × ℝ) |
    z.2 ∈ heightDomain δ ∧ z.2.2.2 < |z.2.1| ∧ z.2.2.2 < |z.2.2.1|}
  have h₁ := hs₁.mono (V := W) fun z hz => ⟨hz.1, hz.2.1⟩
  have h₂ := hs₂.mono (V := W) fun z hz => ⟨hz.1, hz.2.2⟩
  have hopen : IsOpen ((U₀ ×ˢ U₀) ×ˢ Ioo 0 (δ / 10)) := (hU₀.prod hU₀).prod isOpen_Ioo
  have hsm : ∀ z ∈ (U₀ ×ˢ U₀) ×ˢ Ioo 0 (δ / 10),
      ContMDiffAt 𝓘(ℝ, (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × ℝ)
        (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) ∞ (centreLift r) z := fun z hz =>
    (contMDiffAt_tubeLift hU₀ hr hz.1).2 z.2
  have hmaps : MapsTo (centreLift r) ((U₀ ×ˢ U₀) ×ˢ Ioo 0 (δ / 10)) W := fun z hz => by
    refine ⟨centreHeights_mem hz.2, ?_, ?_⟩ <;>
      simp only [centreLift, centreHeights, abs_neg] <;>
      rw [abs_of_pos (by linarith [hz.2.1])] <;> linarith [hz.2.1]
  refine ⟨contDiffOn_of_isSmoothFormOn ((h₁.sub h₂).pullback hopen hsm hmaps), fun z hz => ?_⟩
  refine (congrFun (Manifold.extDeriv_self (centredLoop r Φ)) z).symm.trans ?_
  rw [centredLoop]
  refine ((h₁.sub h₂).extDeriv_pullback hopen hsm hmaps hz).trans ?_
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [Manifold.pullback_apply, h₁.extDeriv_sub h₂ (hmaps hz),
    hd₁ _ (hmaps hz).1 (hmaps hz).2.1, hd₂ _ (hmaps hz).1 (hmaps hz).2.2, sub_self]
  rfl

end QuantisationTheory.BVBFV.SeamRegularisation
