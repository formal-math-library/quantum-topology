/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Manifold.Models.ClosedBall
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Charts of the closed ball at interior points

Coordinates on an open part of the open unit ball with positive coordinate `0` make a chart of
the closed ball as a manifold with boundary.

## Main results

* `Manifold.ClosedBall.exists_interior_chart`.
-/

open scoped Manifold Topology ContDiff
open Set Function

noncomputable section

namespace Manifold.ClosedBall

variable {n : ℕ} [NeZero n]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]

/-- A map into the closed ball is smooth on a set when it is as a map into space. -/
theorem contMDiffOn_of_contMDiffOn_val {f : M → ClosedBall n} {s : Set M}
    (hf : ContMDiffOn I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (fun p => (f p).val) s) :
    ContMDiffOn I' (𝓡∂ n) ∞ f s := by
  intro p hp
  obtain ⟨U, hU⟩ : ∃ U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      U (f p).val ≠ pole n := by
    by_cases h : (f p).val = pole n
    · exact ⟨LinearIsometryEquiv.neg ℝ, by simpa [h] using neg_pole_ne_pole⟩
    · exact ⟨LinearIsometryEquiv.refl ℝ _, by simpa using h⟩
  have hc : ContinuousOn f s := isEmbedding_val.isInducing.continuousOn_iff.2 hf.continuousOn
  rw [contMDiffWithinAt_iff_target_of_mem_maximalAtlas (chart_mem_maximalAtlas U) hU]
  refine ⟨hc p hp, ?_⟩
  have h1 := (ContDiffAt.inversion contDiffAt_const contDiffAt_const
    U.contDiff.contDiffAt hU (c := fun _ => pole n) (R := fun _ => Real.sqrt 2)
    (n := (⊤ : ℕ∞))).comp_contMDiffWithinAt (f := fun q => (f q).val) (hf p hp)
  refine h1.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [(hc p hp).preimage_mem_nhdsWithin
      ((chart U).open_source.mem_nhds hU)] with q hq
    exact val_chart_apply U hq
  · exact val_chart_apply U hU

/-- Coordinates on an open part of the open ball, with positive coordinate `0`, are those of a
chart of the closed ball. -/
theorem exists_interior_chart
    (h : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hsm : ContDiffOn ℝ ∞ h h.source) (hsm' : ContDiffOn ℝ ∞ h.symm h.target)
    (hsrc : ∀ x ∈ h.source, ‖x‖ < 1) (htgt : ∀ y ∈ h.target, 0 ≤ y 0) :
    ∃ e ∈ IsManifold.maximalAtlas (𝓡∂ n) ∞ (ClosedBall n),
      e.source = val ⁻¹' h.source ∧ ∀ q ∈ e.source, (e q).1 = h q.val := by
  classical
  have hrange : ∀ q : ClosedBall n, q.val ∈ h.source → h q.val ∈ range (𝓡∂ n) := fun q hq => by
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact htgt _ (h.map_source hq)
  let back : EuclideanHalfSpace n → ClosedBall n := fun w =>
    if hw : w.1 ∈ h.target then mk (h.symm w.1) (hsrc _ (h.map_target hw)).le
    else mk 0 (by simp)
  have hback : ∀ w, w.1 ∈ h.target → (back w).val = h.symm w.1 := fun w hw => by
    simp [back, hw]
  have hval : ∀ q : ClosedBall n, q.val ∈ h.source →
      ((𝓡∂ n).symm (h q.val)).1 = h q.val := fun q hq => (𝓡∂ n).right_inv (hrange q hq)
  have hfwd : ContMDiffOn (𝓡∂ n) (𝓡∂ n) ∞ (fun q : ClosedBall n => (𝓡∂ n).symm (h q.val))
      (val ⁻¹' h.source) :=
    (𝓡∂ n).contMDiffOn_symm.comp
      (hsm.contMDiffOn.comp contMDiff_val.contMDiffOn fun q hq => hq) hrange
  have hinv : ContMDiffOn (𝓡∂ n) (𝓡∂ n) ∞ back {w | w.1 ∈ h.target} :=
    contMDiffOn_of_contMDiffOn_val
      ((hsm'.contMDiffOn.comp (𝓡∂ n).contMDiff.contMDiffOn fun w hw => hw).congr hback)
  let e : OpenPartialHomeomorph (ClosedBall n) (EuclideanHalfSpace n) :=
    { toFun := fun q => (𝓡∂ n).symm (h q.val)
      invFun := back
      source := val ⁻¹' h.source
      target := {w | w.1 ∈ h.target}
      map_source' := fun q hq => by
        show _ ∈ h.target
        rw [hval q hq]
        exact h.map_source hq
      map_target' := fun w hw => by
        show (back w).val ∈ h.source
        rw [hback w hw]
        exact h.map_target hw
      left_inv' := fun q hq => by
        refine ext ?_
        rw [hback _ (by rw [hval q hq]; exact h.map_source hq), hval q hq, h.left_inv hq]
      right_inv' := fun w hw => by
        rw [hback w hw, h.right_inv hw]
        exact (𝓡∂ n).left_inv w
      open_source := h.open_source.preimage continuous_val
      open_target := h.open_target.preimage continuous_subtype_val
      continuousOn_toFun := hfwd.continuousOn
      continuousOn_invFun := hinv.continuousOn }
  exact ⟨e, e.mem_maximalAtlas_of_contMDiffOn hfwd hinv, rfl, hval⟩

end Manifold.ClosedBall
