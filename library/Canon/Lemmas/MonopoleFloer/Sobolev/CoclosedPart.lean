/-
The co-closed part of the sections of triples on a closed three-manifold.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.MeanTerm
import Canon.Lemmas.MonopoleFloer.BlownUp.Phase
import Canon.Lemmas.MonopoleFloer.Limits.Ends
import Canon.Lemmas.MonopoleFloer.Sobolev.ExactPart
import Canon.Lemmas.SeibergWitten.Generic.UniqueContinuation.Basic

/-!
# The exact part of a one-form

Over a connected closed three-manifold there is for every one-form `a` one function `f` of mean zero
for which `a + 2 df` is co-closed.  On the sections of triples `(ξ, a, φ)` it depends linearly on
the section, and gains one order.

## Main definition

* `MonopoleFloer.IsExactPart hT κ`: the operator `κ` gives the functions.

## Main result

* `MonopoleFloer.exists_isExactPart`: there is such an operator.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory UniformSpace Module
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o} {u : (x : Y) → TangentSpace (𝓡 3) x}
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}

/-- The operator `κ` takes the sections of triples `(ξ, a, φ)` to the functions `f` of mean zero for
which `a + 2 df` is co-closed. -/
structure IsExactPart (hT : SolvableOperator (freeOperator (he := e.isFrame) hn))
    (κ : End ℝ (FrameFields e.isFrame SpinorPair)) : Prop where
  extendedFunction_apply (v : FrameFields e.isFrame SpinorPair) : extendedFunction e (κ v) = κ v
  integral_eq_zero (v : FrameFields e.isFrame SpinorPair) :
    ∫ y, (extendedSection.symm ⇑(κ v)).1 y ∂frameVolume e.toFun = 0
  apply_freeOperator (v : FrameFields e.isFrame SpinorPair) :
    ∫ y, (extendedSection.symm ⇑v).1 y ∂frameVolume e.toFun = 0 →
      κ (freeOperator hn v) = -extendedFunction e v
  extendedFunction_freeOperator (v : FrameFields e.isFrame SpinorPair) :
    κ v = 0 → extendedFunction e (freeOperator hn v) = 0
  apply_spinorPart (v : FrameFields e.isFrame SpinorPair) : κ (spinorPart e v) = 0
  isScaleBounded (m : ℕ) : hT.IsScaleBounded m (m + 1) κ

/-- **The exact part of a one-form** on the sections of triples. -/
theorem exists_isExactPart [T2Space Y] [ConnectedSpace Y]
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)} : ∃ κ, IsExactPart hT κ := by
  have hj := isJetScale_freeOperator hu hu0 hn hT
  have hv (v : FrameFields e.isFrame SpinorPair) : ⇑(extendedFunction e v) =
      extendedSection ((extendedSection.symm ⇑v).1, 0) :=
    coe_extendedFunction (extendedSection.apply_symm_apply ⇑v).symm
  have hi (v w : FrameFields e.isFrame SpinorPair) : ⟪extendedFunction e v, w⟫ =
      ∫ y, (extendedSection.symm ⇑v).1 y * (extendedSection.symm ⇑w).1 y ∂frameVolume e.toFun := by
    rw [FrameFields.inner_def]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    beta_reduce
    conv_lhs => rw [hv, ← extendedSection.apply_symm_apply ⇑w, inner_extendedSection]
    simp
  obtain ⟨κ, h1, h2, h3, h4, h5, h6⟩ := hT.exists_exactPart (π := extendedFunction e)
    (fun v w => by
      rw [hi, real_inner_comm, hi]
      simp only [mul_comm])
    (fun v => FrameFields.ext' (by rw [coe_extendedFunction (hv v), hv]))
    (fun v => FrameFields.ext' (by
      have := coe_freeOperator_sq_function hu hu0 (hn := hn) (hv v)
      rw [coe_extendedFunction this, this]))
    (isScaleBounded_extendedFunction hj)
  refine ⟨κ, h1, fun v => ?_, fun v h => h3 v fun z hz hz' => ?_, h4, h5 (spinorPart e)
    isSymmetric_spinorPart ?_ ?_, h6⟩
  · let k : FrameFields e.isFrame SpinorPair := .mk e.isFrame (extendedSection (1, 0))
      (contMDiff_extendedSection ⟨contMDiff_const, contMDiff_const, contMDiff_const⟩)
    have h7 : freeOperator hn k = 0 := FrameFields.ext' (by
      rw [coe_freeOperator_function (f := 1) (p := k) rfl, orbitDirection_one, FrameFields.coe_zero,
        ← map_zero extendedSection]
      exact congrArg extendedSection (Prod.ext rfl (Prod.ext neg_zero (funext fun y => by
        simp [SeibergWitten.spinorSMul]))))
    have h8 := h2 v k h7
    rw [← h1, hi] at h8
    simpa [k] using h8
  · have h7 : ⇑z = extendedSection ((extendedSection.symm ⇑z).1, 0) := by rw [← hv, hz]
    have h8 := coe_freeOperator_function (hn := hn) h7
    rw [hz', FrameFields.coe_zero] at h8
    have h9 := congrArg extendedSection.symm h8
    rw [map_zero, LinearEquiv.symm_apply_apply] at h9
    have h10 (y y' : Y) : (extendedSection.symm ⇑z).1 y = (extendedSection.symm ⇑z).1 y' :=
      eq_of_frameDeriv_eq_zero e.isFrame
        ((isSmoothExtended_symm z.contMDiff).1.mdifferentiable (by simp)) (fun k y => by
          have := congrFun (congrFun (congrArg (fun w : Extended Y => w.2.1) h9) y) k
          simpa [orbitDirection] using this) y y'
    obtain ⟨y₀⟩ := ConnectedSpace.toNonempty (α := Y)
    rw [real_inner_comm, ← hz, hi]
    simp only [h10 _ y₀, integral_const_mul, h, mul_zero]
  · intro v
    have h7 (v : FrameFields e.isFrame SpinorPair) : spinorPart e v = (1 / 2 : ℝ) •
        (v - turnFields hn hu0 (const_mem_gaugeGroup (Y := Y) (z := -1) (by simp)) v) :=
      FrameFields.ext' (by
        rw [spinorPart_eq (extendedSection.apply_symm_apply ⇑v).symm, FrameFields.coe_smul,
          FrameFields.coe_sub, coe_turnFields]
        conv_rhs => rw [← extendedSection.apply_symm_apply ⇑v, ← map_sub, ← map_smul]
        refine congrArg extendedSection (Prod.ext ?_ (Prod.ext ?_ (funext fun y => ?_)))
        · simp
        · simp [turnField]
        · simp [turnField, SeibergWitten.spinorSMul]
          module)
    rw [h7, h7, map_smul, map_sub, freeOperator_turnFields hu0 hn (by simp)]
  · exact fun v => FrameFields.ext' (by
      rw [coe_extendedFunction (spinorPart_eq (extendedSection.apply_symm_apply ⇑v).symm)]
      exact map_zero extendedSection)

end MonopoleFloer
