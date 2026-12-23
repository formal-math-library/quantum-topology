/-
The connection of an orthonormal moving frame of an immersed open set.
-/
import Canon.Lemmas.Manifold.AngularForm.Algebra
import Canon.Lemmas.Manifold.Pontryagin.DataConnection
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Orthonormal frames of immersed open sets

An open set `U` of a vector space `E` is immersed in a Euclidean space by `φ`, and `P` is a field of
frames which are orthonormal for the induced metric.  Then `J = dφ ∘ P` is a family of isometries,
`J† dJ` is the Levi-Civita connection in the frame: it is skew and has no torsion.

## Main definitions

* `Supplements.IsImmersedFrame`: the condition on the frames.
* `Supplements.frameConnection`: the connection in the frame.

## Main results

* `Supplements.IsImmersedFrame.inner_frameConnection_left`.
* `Supplements.IsImmersedFrame.torsion_free`.
-/

open Set AngularForm
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace Supplements

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The frames `P` of the open set `U` are orthonormal for the metric induced by the immersion
`φ`. -/
structure IsImmersedFrame (φ : E → F) (P : E → E →L[ℝ] E) (U : Set E) : Prop where
  /-- The set is open. -/
  isOpen : IsOpen U
  /-- The immersion is smooth. -/
  contDiffOn_map : ContDiffOn ℝ ∞ φ U
  /-- The frames are smooth. -/
  contDiffOn_frame : ContDiffOn ℝ ∞ P U
  /-- The frames are orthonormal. -/
  inner_apply : ∀ z ∈ U, ∀ u v, ⟪fderiv ℝ φ z (P z u), fderiv ℝ φ z (P z v)⟫ = ⟪u, v⟫

/-- The image of the frames. -/
def immersedFrame (φ : E → F) (P : E → E →L[ℝ] E) (z : E) : E →L[ℝ] F :=
  (fderiv ℝ φ z).comp (P z)

/-- The connection `J† dJ` of the image `J` of the frames. -/
def frameConnection (φ : E → F) (P : E → E →L[ℝ] E) : E → E →L[ℝ] E →L[ℝ] E :=
  Manifold.projectionConnection (fun z => adjointCLM (immersedFrame φ P z)) (immersedFrame φ P) univ

variable {φ : E → F} {P : E → E →L[ℝ] E} {U : Set E}

/-- The value of the connection. -/
theorem frameConnection_apply (z v u : E) :
    frameConnection φ P z v u =
      adjointCLM (immersedFrame φ P z) (fderiv ℝ (immersedFrame φ P) z v u) := by
  rw [frameConnection, Manifold.projectionConnection, fderivWithin_univ]
  rfl

namespace IsImmersedFrame

variable (h : IsImmersedFrame φ P U)
include h

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- The image of the frames is smooth. -/
theorem contDiffOn_immersedFrame : ContDiffOn ℝ ∞ (immersedFrame φ P) U :=
  (h.contDiffOn_map.fderiv_of_isOpen h.isOpen (by simp)).clm_comp h.contDiffOn_frame

/-- The adjoint of the image of the frames is smooth. -/
theorem contDiffOn_adjoint :
    ContDiffOn ℝ ∞ (fun z => adjointCLM (immersedFrame φ P z)) U :=
  (adjointCLM (E := E) (V := F)).contDiff.comp_contDiffOn h.contDiffOn_immersedFrame

/-- The connection is smooth. -/
theorem contDiffOn_frameConnection : ContDiffOn ℝ ∞ (frameConnection φ P) U := by
  have h2 : ContDiffOn ℝ ∞ (fderiv ℝ (immersedFrame φ P)) U :=
    h.contDiffOn_immersedFrame.fderiv_of_isOpen h.isOpen (by simp)
  let K : (F →L[ℝ] E) →L[ℝ] (E →L[ℝ] F) →L[ℝ] E →L[ℝ] E := ContinuousLinearMap.compL ℝ E F E
  refine ((K.contDiff.comp_contDiffOn h.contDiffOn_adjoint).clm_comp h2).congr fun z _ => ?_
  rw [frameConnection, Manifold.projectionConnection, fderivWithin_univ]
  rfl

variable {z : E} (hz : z ∈ U)
include hz

/-- The adjoint is a left inverse. -/
theorem adjoint_apply_self (u : E) :
    adjointCLM (immersedFrame φ P z) (immersedFrame φ P z u) = u :=
  ext_inner_right ℝ fun v => by
    rw [adjointCLM_apply, ContinuousLinearMap.adjoint_inner_left]
    exact h.inner_apply z hz u v

/-- The frames are bases. -/
theorem surjective_frame : Function.Surjective (P z) := by
  refine (LinearMap.injective_iff_surjective (f := (P z : E →ₗ[ℝ] E))).1 fun u v huv => ?_
  have e : immersedFrame φ P z u = immersedFrame φ P z v :=
    congrArg (fderiv ℝ φ z) huv
  rw [← h.adjoint_apply_self hz u, e, h.adjoint_apply_self hz]

/-- The frame of the coordinates of a tangent vector. -/
theorem frame_adjoint_fderiv (v : E) :
    P z (adjointCLM (immersedFrame φ P z) (fderiv ℝ φ z v)) = v := by
  obtain ⟨u, rfl⟩ := h.surjective_frame hz v
  exact congrArg (P z) (h.adjoint_apply_self hz u)

/-- **The connection is metric.** -/
theorem inner_frameConnection_left (v a b : E) :
    ⟪frameConnection φ P z v a, b⟫ = -⟪a, frameConnection φ P z v b⟫ := by
  have hd := ((h.contDiffOn_immersedFrame.contDiffAt (h.isOpen.mem_nhds hz)).differentiableAt
    (by simp)).hasFDerivAt
  have ha : ∀ a : E, HasFDerivAt (fun y => immersedFrame φ P y a)
      ((fderiv ℝ (immersedFrame φ P) z).flip a) z := fun a => by
    simpa using hd.clm_apply (hasFDerivAt_const a z)
  have hc : (fun y => ⟪immersedFrame φ P y a, immersedFrame φ P y b⟫) =ᶠ[𝓝 z] fun _ => ⟪a, b⟫ :=
    Filter.eventually_of_mem (h.isOpen.mem_nhds hz) fun y hy => h.inner_apply y hy a b
  have e := congrArg (fun K : E →L[ℝ] ℝ => K v)
    (((ha a).inner ℝ (ha b)).unique ((hasFDerivAt_const ⟪a, b⟫ z).congr_of_eventuallyEq hc))
  have e' : ⟪immersedFrame φ P z a, fderiv ℝ (immersedFrame φ P) z v b⟫ +
      ⟪fderiv ℝ (immersedFrame φ P) z v a, immersedFrame φ P z b⟫ = 0 := by simpa using e
  rw [frameConnection_apply, frameConnection_apply, adjointCLM_apply,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  linarith

/-- **The connection has no torsion.** -/
theorem torsion_free (u w : E) :
    P z (frameConnection φ P z (P z u) w - frameConnection φ P z (P z w) u) =
      fderiv ℝ P z (P z u) w - fderiv ℝ P z (P z w) u := by
  have hφ := h.contDiffOn_map.contDiffAt (h.isOpen.mem_nhds hz)
  have hφ' : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) z) z :=
    ((hφ.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hP := ((h.contDiffOn_frame.contDiffAt (h.isOpen.mem_nhds hz)).differentiableAt
    (by simp)).hasFDerivAt
  have hJ : ∀ v x : E, fderiv ℝ (immersedFrame φ P) z v x =
      fderiv ℝ (fderiv ℝ φ) z v (P z x) + fderiv ℝ φ z (fderiv ℝ P z v x) := fun v x => by
    rw [show fderiv ℝ (immersedFrame φ P) z = _ from (hφ'.clm_comp hP).fderiv]
    simp [add_comm]
  have hs := ((hφ.of_le (WithTop.coe_le_coe.mpr le_top)).isSymmSndFDerivAt (n := 2) (by simp)).eq
    (P z u) (P z w)
  rw [frameConnection_apply, frameConnection_apply, hJ, hJ, ← map_sub, hs, add_sub_add_left_eq_sub,
    ← map_sub, h.frame_adjoint_fderiv hz]

end IsImmersedFrame

end Supplements
