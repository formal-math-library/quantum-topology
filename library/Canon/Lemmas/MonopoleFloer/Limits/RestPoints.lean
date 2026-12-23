/-
The rest points of the gradient on triples.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombPoint
import Canon.Lemmas.MonopoleFloer.Limits.Triples
import Canon.Lemmas.MonopoleFloer.Reducible.Nondegenerate
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.ExactPerturbation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.Obstruction
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Kernel
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.DualEstimate

/-!
# Rest points of the gradient on triples

The gradient is orthogonal to the gauge orbits.  So at a rest point of the vector field on triples
both the gradient and the direction of the orbit vanish.

## Main results

* `MonopoleFloer.pairField_eq_zero_iff`: the rest points are the stationary pairs in Coulomb gauge.
* `MonopoleFloer.isFiniteLine_const`: they are lines without energy.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SeibergWitten (spinorSMul contMDiff_direction)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}

variable (e) in
/-- A constant function with mean zero is zero. -/
theorem eq_zero_of_integral_eq_zero {f : Y → ℝ} (hf : ∃ c, f = fun _ => c)
    (h : ∫ y, f y ∂frameVolume e.toFun = 0) : f = 0 := by
  obtain ⟨c, rfl⟩ := hf
  have h8 : FrameFields.mk e.isFrame (fun _ : Y => c) contMDiff_const = 0 := by
    refine inner_self_eq_zero (𝕜 := ℝ).1 ?_
    rw [FrameFields.inner_def]
    exact (integral_const_mul c fun _ => c).trans (by rw [h, mul_zero])
  exact congrArg DFunLike.coe h8

variable [T2Space Y] {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
include hu hu0

/-- The divergence has mean zero. -/
theorem integral_orbitAdjoint_zero {z : Field Y} (hz : IsSmoothField z) :
    ∫ y, orbitAdjoint e.isFrame u 0 z y ∂frameVolume e.toFun = 0 := by
  have h := fieldInner_orbitDirection (he := e.isFrame) (contMDiff_direction e.isFrame u hu hu0)
    (x := 0) ⟨contMDiff_const, contMDiff_const⟩ hz (f := 1) contMDiff_const
  rw [orbitDirection_one] at h
  simpa [fieldInner, spinorSMul] using h.symm

variable [ConnectedSpace Y]

/-- **The rest points** of the vector field on triples are the stationary pairs in Coulomb gauge. -/
theorem pairField_eq_zero_iff {q : Field Y → Field Y} (hq : IsTame e.isFrame u q) {w : Extended Y}
    (hw : IsSmoothExtended w) : pairField e.isFrame u q w = 0 ↔
      w.1 = 0 ∧ gradient e.isFrame u q w.2 = 0 ∧ orbitAdjoint e.isFrame u 0 w.2 = 0 := by
  have hn := contMDiff_direction e.isFrame u hu hu0
  refine ⟨fun h => ?_, fun ⟨h1, h2, h3⟩ => ?_⟩
  · have h1 (y : Y) : orbitAdjoint e.isFrame u 0 w.2 y = -∫ z, w.1 z ∂frameVolume e.toFun :=
      eq_neg_of_add_eq_zero_left (congrFun (congrArg Prod.fst h) y)
    have h2 : orbitAdjoint e.isFrame u 0 w.2 = 0 :=
      eq_zero_of_integral_eq_zero e ⟨_, funext h1⟩ (integral_orbitAdjoint_zero hu hu0 hw.2)
    have h3 : gradient e.isFrame u q w.2 = -orbitDirection e.isFrame u w.2 w.1 :=
      eq_neg_of_add_eq_zero_left (congrArg Prod.snd h)
    have h4 : orbitDirection e.isFrame u w.2 w.1 = 0 := by
      have h5 := fieldInner_gradient_orbitDirection hw.1 hu hu0 hq hw.2
      rw [h3, fieldInner_comm, fieldInner_neg_right, neg_eq_zero] at h5
      exact eq_zero_of_fieldInner_self e.isFrame (isSmoothField_orbitDirection hw.1 hn hw.2) h5
    refine ⟨eq_zero_of_integral_eq_zero e (exists_eq_const e.isFrame hw.1
      (congrArg Prod.fst h4)) ?_, h3.trans (by rw [h4, neg_zero]), h2⟩
    obtain ⟨y⟩ : Nonempty Y := inferInstance
    rw [← neg_eq_zero, ← h1 y, h2, Pi.zero_apply]
  · refine Prod.ext (funext fun y => ?_) ?_
    · simp [pairField, h1, h3]
    · rw [pairField, h1, h2, orbitDirection_zero, add_zero, Prod.snd_zero]

/-- Rest points are lines. -/
theorem isFiniteLine_const {q : Field Y → Field Y} (hq : IsTame e.isFrame u q)
    {x : FrameFields e.isFrame SpinorPair}
    (hx : pairField e.isFrame u q (extendedSection.symm ⇑x) = 0) (I : Set ℝ) :
    IsFiniteLine u (fun _ => q) 0 I fun _ => x := by
  have h := (pairField_eq_zero_iff hu hu0 hq (isSmoothExtended_symm x.contMDiff)).1 hx
  refine ⟨⟨x.contMDiff.comp contMDiff_snd, fun t y _ => ?_⟩, fun t _ => ?_, fun s t _ _ => ?_,
    fun s t _ _ => ?_⟩
  · rw [hx, map_zero]
    exact (hasDerivAt_const t (x y)).congr_deriv neg_zero.symm
  · simp [h.1]
  · simp [h.2.1, fieldNorm_zero_right]
  · simp

end MonopoleFloer
