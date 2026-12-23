/-
Constant gauge transformations of sections in every order.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombFlow
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.TurnedPoints

/-!
# Constant gauge transformations in every order

Constant gauge transformations multiply the spinors of sections by a number.  They commute with the
free operator, so their generator is bounded in every order of its scale, and it is the same
operator on the completion in all orders.

## Main results

* `MonopoleFloer.freeOperator_turnFields`: the free operator commutes with the action of constants.
* `MonopoleFloer.exists_phaseOperator`: the generator on the completion.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Manifold UniformSpace
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction spinorSMul)
open FurtherProofs.MonopoleKnot

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]

/-- The free operator commutes with constant gauge transformations. -/
theorem freeOperator_turnFields {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
    {u : (x : Y) → TangentSpace (𝓡 3) x} (hu0 : ∀ x, u x ≠ 0)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) {z : ℂ} (hz : ‖z‖ = 1)
    (v : FrameFields he SpinorPair) :
    freeOperator hn (turnFields hn hu0 (const_mem_gaugeGroup hz) v) =
      turnFields hn hu0 (const_mem_gaugeGroup hz) (freeOperator hn v) := by
  have hg : (fun _ : Y => z) ∈ gaugeGroup Y := const_mem_gaugeGroup hz
  have h0 : IsSmoothField (0 : Field Y) := ⟨contMDiff_const, contMDiff_const⟩
  have hx : gaugeField he u (fun _ => z) 0 = 0 := Prod.ext
    (funext fun y => funext fun k => by simp [gaugeField, frameDeriv_fun_const])
    (funext fun y => by simp [gaugeField, spinorSMul])
  have h1 : fieldDerivative (gradient he u fun _ => 0)
      ![turnField he u (fun _ => z) (extendedSection.symm ⇑v).2] 0 = turnField he u (fun _ => z)
        (fieldDerivative (gradient he u fun _ => 0) ![(extendedSection.symm ⇑v).2] 0) := by
    set w := (extendedSection.symm ⇑v).2
    have hw : IsSmoothField w := (isSmoothExtended_symm v.contMDiff).2
    have hq := isSmoothMap_gradient hn (isSmoothMap_zero (Y := Y))
    have h1 := hq.hasDerivAt_line h0 hw
    have h2 := hq.hasDerivAt_line h0 (isSmoothField_turnField hn hg hw)
    have h3 : ∀ s : ℝ, gradient he u (fun _ => 0) (0 + s • turnField he u (fun _ => z) w) =
        turnField he u (fun _ => z) (gradient he u (fun _ => 0) (0 + s • w)) := fun s => by
      have h4 := gaugeField_add_smul (he := he) (u := u) (g := fun _ => z) 0 w s
      rw [hx] at h4
      rw [← h4]
      exact gradient_gaugeField_of_equivariant hu0 hn hg (isSmoothField_add_smul h0 hw s)
        (Prod.ext rfl (funext fun y => by simp [turnField, spinorSMul]))
    simp only [h3] at h2
    refine Prod.ext (funext fun y => (h2 y).1.unique (h1 y).1) (funext fun y => (h2 y).2.unique ?_)
    exact (h1 y).2.mul_const _
  have h2 : ∀ v : FrameFields he SpinorPair, ⇑(freeOperator hn v) = extendedSection
      (-pairHessian he u (fun _ => 0) 0 (extendedSection.symm ⇑v)) := fun v =>
    (map_neg extendedSection _).symm
  have h3 := orbitAdjoint_gaugeField (he := he) (x := 0) hu0 hg (extendedSection.symm ⇑v).2
  have h4 := orbitDirection_gaugeField (he := he) (g := fun _ => z) (x := 0) hu0
    (extendedSection.symm ⇑v).1
  rw [hx] at h3 h4
  have h5 : ∀ h : Field Y, turnField he u (fun _ => z) (-h) = -turnField he u (fun _ => z) h :=
    fun h => Prod.ext rfl (funext fun y => by simp [turnField, spinorSMul])
  refine FrameFields.ext' ?_
  rw [coe_turnFields, h2, h2, coe_turnFields, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply]
  refine congrArg extendedSection (Prod.ext (congrArg Neg.neg h3) ?_)
  simp only [pairHessian, Prod.snd_neg, h1, h5, turnField_add, ← h4]

/-- **The generator of the constant gauge transformations**: the map `(ξ, a, Φ) ↦ (0, 0, i Φ)`
extends to the completion, by one operator in all orders. -/
theorem exists_phaseOperator {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
    {u : (x : Y) → TangentSpace (𝓡 3) x} (hu0 : ∀ x, u x ≠ 0)
    {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
    (hT : SolvableOperator (freeOperator (he := e.isFrame) hn)) :
    ∃ J : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
      Completion (FrameFields e.isFrame SpinorPair),
    ∀ v : FrameFields e.isFrame SpinorPair, ∃ w : FrameFields e.isFrame SpinorPair,
      ⇑w = extendedSection (0, orbitDirection e.isFrame u (extendedSection.symm ⇑v).2 1) ∧
        ∀ n, J (hT.embed n v) = hT.embed n w := by
  let T₁ := turnFields hn hu0 (const_mem_gaugeGroup (Y := Y) Complex.norm_I)
  let T₂ := turnFields hn hu0 (const_mem_gaugeGroup (Y := Y) (z := -Complex.I) (by simp))
  let P : FrameFields e.isFrame SpinorPair →ₗ[ℝ] FrameFields e.isFrame SpinorPair :=
    (1 / 2 : ℝ) • (T₁.toLinearEquiv.toLinearMap - T₂.toLinearEquiv.toLinearMap)
  have hPv : ∀ v, P v = (1 / 2 : ℝ) • (T₁ v - T₂ v) := fun v => rfl
  have hP : hT.IsScaleBounded 0 0 P := ⟨1, fun v => by
    have h1 := norm_sub_le (T₁ v) (T₂ v)
    rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map] at h1
    show ‖P v‖ ≤ 1 * ‖v‖
    rw [hPv, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith⟩
  have hA : ∀ v, P (hT.shiftEquiv v) = hT.shiftEquiv (P v) := fun v => by
    have h1 : freeOperator hn (T₁ v) = T₁ (freeOperator hn v) :=
      freeOperator_turnFields hu0 hn Complex.norm_I v
    have h2 : freeOperator hn (T₂ v) = T₂ (freeOperator hn v) :=
      freeOperator_turnFields hu0 hn (by simp) v
    simp only [hPv, SolvableOperator.shiftEquiv_apply, map_sub, map_smul, h1, h2]
  have hAn : ∀ n v, P ((hT.shiftEquiv ^ n) v) = (hT.shiftEquiv ^ n) (P v) := fun (n : ℕ) v => by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', LinearEquiv.mul_apply, LinearEquiv.mul_apply, hA, ih]
  refine ⟨SolvableOperator.scaleMap hP, fun v => ⟨P v, ?_, fun n => ?_⟩⟩
  · have h1 : ⇑(P v) = (1 / 2 : ℝ) • (⇑(T₁ v) - ⇑(T₂ v)) := rfl
    rw [h1, coe_turnFields, coe_turnFields, ← map_sub, ← map_smul]
    refine congrArg extendedSection (Prod.ext (by simp) (Prod.ext ?_ (funext fun y => ?_)))
    · funext y k
      simp [turnField, orbitDirection, Pi.one_def, frameDeriv_fun_const]
    · show (1 / 2 : ℝ) • (spinorSMul (direction e.isFrame u y) Complex.I _ -
        spinorSMul (direction e.isFrame u y) (-Complex.I) _) = (1 : ℝ) • spinorSMul _ Complex.I _
      simp only [spinorSMul, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, neg_zero,
        neg_smul, one_smul, sub_neg_eq_add, Quaternion.coe_zero, zero_sub, zero_add, mul_neg]
      module
  · have h1 := SolvableOperator.scaleMap_embed hP ((hT.shiftEquiv ^ n) v)
    rw [hAn] at h1
    exact h1

end MonopoleFloer
