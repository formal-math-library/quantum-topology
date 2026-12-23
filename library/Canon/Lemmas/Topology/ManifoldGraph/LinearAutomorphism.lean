import Canon.Lemmas.Topology.ManifoldGraph.ConcentricCircles
import Canon.Lemmas.Topology.ManifoldGraph.ModelOrientation
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Linear automorphisms as embeddings of graphs

A continuous linear automorphism of a real normed space is a smooth embedding of the space in
itself.  In finite dimension, as the map of an embedding of graphs, it respects a constant
orientation when its determinant is positive and does not when its determinant is negative.  The
file reads this on two automorphisms of the plane: the dilation `z ↦ 4 z`, which carries the
circle of radius `3/4` onto the circle of radius `3`, and complex conjugation, which carries each
circle onto itself run the other way.
-/

open Set Metric Topology
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace ManifoldGraph

/-- A continuous linear automorphism of a real normed space is a smooth embedding of the space in
itself. -/
theorem isSmoothEmbedding_continuousLinearEquiv (L : E ≃L[ℝ] E) :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ L := by
  refine ⟨Manifold.IsImmersionOfComplement.isImmersion (F := Unit) fun x => ?_,
    L.toHomeomorph.isEmbedding⟩
  refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt
    L.continuous.continuousAt (.prodUnique ℝ E Unit)
    (chartAt E x) L.symm.toHomeomorph.toOpenPartialHomeomorph (mem_chart_source E x)
    (mem_univ _) (IsManifold.chart_mem_maximalAtlas x) ?_ ?_
  · apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
    · rw [contMDiffOn_iff_contDiffOn]
      exact L.symm.contDiff.contDiffOn
    · rw [contMDiffOn_iff_contDiffOn]
      exact L.contDiff.contDiffOn
  · intro y _
    simp [chartAt_self_eq]

namespace Embedding

variable [FiniteDimensional ℝ E] {Γ₁ Γ₂ : ManifoldGraph 𝓘(ℝ, E) E}

/-- An embedding of graphs whose map is a linear automorphism of `E` of positive determinant
respects every constant orientation of `E`. -/
theorem isOrientationPreserving_const_of_det_pos (e : Γ₁.Embedding Γ₂) (L : E →L[ℝ] E)
    (he : e.toFun = L) (hL : 0 < LinearMap.det (L : E →ₗ[ℝ] E))
    (o : Orientation ℝ E (Fin (Module.finrank ℝ E))) :
    e.IsOrientationPreserving (ManifoldOrientation.const o) (ManifoldOrientation.const o) := by
  refine fun x => ⟨LinearMap.equivOfDetNeZero (L : E →ₗ[ℝ] E) hL.ne', fun v => ?_, ?_⟩
  · rw [he, mfderiv_eq_fderiv, L.fderiv]
    rfl
  · exact (Orientation.map_eq_iff_det_pos _ _ (Fintype.card_fin _)).2 hL

/-- An embedding of graphs whose map is a linear map of `E` of negative determinant respects no
constant orientation of `E`. -/
theorem not_isOrientationPreserving_const_of_det_neg (e : Γ₁.Embedding Γ₂)
    (L : E →L[ℝ] E) (he : e.toFun = L) (hL : LinearMap.det (L : E →ₗ[ℝ] E) < 0)
    (o : Orientation ℝ E (Fin (Module.finrank ℝ E))) :
    ¬ e.IsOrientationPreserving (ManifoldOrientation.const o) (ManifoldOrientation.const o) := by
  intro h
  obtain ⟨A, hA, hmap⟩ := h 0
  have hA1 : (A : E →ₗ[ℝ] E) = (L : E →ₗ[ℝ] E) := LinearMap.ext fun v => by
    rw [LinearEquiv.coe_coe, hA, he, mfderiv_eq_fderiv, L.fderiv]
    rfl
  have h2 := (Orientation.map_eq_iff_det_pos _ A (Fintype.card_fin _)).1 hmap
  rw [hA1] at h2
  exact hL.not_gt h2

end Embedding

namespace Circles

variable {Λ : Type*} {τ : Λ → Λ} (hτ : Function.Involutive τ)

/-- The dilation `z ↦ 4 z` of the plane, as a continuous real-linear automorphism. -/
noncomputable def dilation : ℂ ≃L[ℝ] ℂ :=
  (LinearEquiv.smulOfNeZero ℝ ℂ (4 : ℝ) (by norm_num)).toContinuousLinearEquiv

/-- The dilation multiplies by `4`. -/
theorem coe_dilation : ⇑dilation = fun z : ℂ => 4 * z := by
  funext z
  simp [dilation, Complex.real_smul]

/-- The determinant of the dilation `z ↦ 4 z` of the plane is `16`. -/
theorem det_dilation : LinearMap.det ((dilation : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = 16 := by
  have h : ((dilation : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = (4 : ℝ) • LinearMap.id := by
    ext z
    simp [coe_dilation]
  rw [h, LinearMap.det_smul, Complex.finrank_real_complex, LinearMap.det_id]
  norm_num

/-- The determinant of complex conjugation is `-1`. -/
theorem det_conjCLE : LinearMap.det ((Complex.conjCLE : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = -1 :=
  Complex.det_conjAe

/-- The dilation `z ↦ 4 z` carries the circle of radius `3/4` onto the circle of radius `3`,
point by point. -/
theorem dilation_circ (w : ℤ) (t : ℝ) : dilation (circ (3 / 4) w t) = circ 3 w t := by
  rw [coe_dilation, circ, circ]
  push_cast
  ring

/-- Complex conjugation carries a circle onto the same circle run in the opposite direction,
point by point. -/
theorem conjCLE_circ (r : ℝ) (w : ℤ) (t : ℝ) : Complex.conjCLE (circ r w t) = circ r (-w) t := by
  rw [Complex.conjCLE_apply, circ, circ, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
    map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring_nf

variable (L : ℂ ≃L[ℝ] ℂ) {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ') {w w' : ℤ}
  (hw : w = 1 ∨ w = -1) (hw' : w' = 1 ∨ w' = -1) (hL : ∀ t, L (circ ρ w t) = circ ρ' w' t)

include hL in
/-- A linear automorphism of the plane that carries one circle onto another, point by point,
maps the support of the first onto the support of the second. -/
theorem image_support_oneCircle (ℓ ℓ₀ : Λ) (β β₀ : ℂ → Λ) :
    L '' (oneCircle hτ ρ hρ w hw ℓ₀ β₀).support = (oneCircle hτ ρ' hρ' w' hw' ℓ β).support := by
  rw [support_oneCircle, support_oneCircle, ← range_comp]
  exact congrArg range (funext hL)

/-- A linear automorphism of the plane that carries one circle onto another, point by point, as
a labelled embedding of the first in the second: both carry the label `ℓ` along the direction in
which they are run. -/
noncomputable def linearEmbedding (ℓ : Λ) (β β₀ : ℂ → Λ) :
    (oneCircle hτ ρ hρ w hw ℓ β₀).Embedding
      (oneCircle hτ ρ' hρ' w' hw' ℓ β).toLabeledManifoldGraph :=
  LabeledManifoldGraph.Embedding.ofCells L (isSmoothEmbedding_continuousLinearEquiv L)
    (fun x hx => (image_support_oneCircle hτ L hρ hρ' hw hw' hL ℓ ℓ β β₀).subset
      (mem_image_of_mem L hx))
    (W := univ) isOpen_univ
    (by
      rw [univ_inter, ← image_support_oneCircle hτ L hρ hρ' hw hw' hL ℓ ℓ β β₀]
      congr 1
      exact (sdiff_eq_left.2 (disjoint_left.2 fun _ _ h => h.1)).symm)
    (by
      rintro (i | k)
      · exact i.elim0
      · exact ⟨(.inr (0 : Fin 1) : Fin 0 ⊕ Fin 1), false, id, fun _ _ _ _ h => h,
          fun _ _ => mem_univ _, fun t _ => hL t, fun b => by cases b <;> rfl⟩)

end Circles

end ManifoldGraph
