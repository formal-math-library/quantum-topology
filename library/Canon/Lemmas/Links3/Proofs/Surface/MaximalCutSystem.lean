import Canon.Lemmas.Surface.CircleImmersion
import Canon.Other.Proofs.Lemmas.Manifold.Curve.Complement
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CircleCurve
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveSides
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph
import Canon.Surface.MaximalCutSystem

/-!
# Maximal cut systems of periodic curves and of embedded circles

On a Hausdorff surface the simple closed curves of period one are the smooth embeddings of the unit
circle, read along `t ↦ exp (2πit)`. In the same way the vertices of the graph of cut systems are
the maximal cut systems of numbered embedded circles.

## Main definitions and results

* `Published3.Links.simpleClosedCurveEquiv`: periodic curves and embedded circles.
* `Published3.Links.cutVertexEquiv`: vertices and maximal cut systems.
* `Published3.Links.isMaximalCutSystem_iff_exists_cutVertex`: which circles come from vertices.
-/

noncomputable section

open Set Function Canon
open scoped Manifold ContDiff Real

namespace Published3.Links

section Curve

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- Curves with the same parametrisation are equal. -/
theorem curve_ext {γ δ : SimpleClosedCurve (𝓡 2) F} (h : ∀ t, γ t = δ t) : γ = δ := by
  cases γ
  cases δ
  congr
  exact funext h

/-- A simple closed curve of period one, as a map of the unit circle. -/
def circleOfCurve (γ : SimpleClosedCurve (𝓡 2) F) : Circle → F :=
  Manifold.circleDescent fun s => γ ((2 * π)⁻¹ * s)

/-- A curve of period one, slowed down, has period `2π`. -/
theorem periodic_comp_mul (γ : SimpleClosedCurve (𝓡 2) F) :
    Periodic (fun s => γ ((2 * π)⁻¹ * s)) (2 * π) := fun s => by
  show γ ((2 * π)⁻¹ * (s + 2 * π)) = γ ((2 * π)⁻¹ * s)
  rw [mul_add, inv_mul_cancel₀ (by positivity)]
  exact γ.periodic _

/-- The map of the circle takes `exp (2πit)` to the point of the curve at the time `t`. -/
@[simp]
theorem circleOfCurve_exp (γ : SimpleClosedCurve (𝓡 2) F) (t : ℝ) :
    circleOfCurve γ (Circle.exp (2 * π * t)) = γ t := by
  rw [circleOfCurve, Manifold.circleDescent_exp (periodic_comp_mul γ),
    inv_mul_cancel_left₀ (by positivity)]

/-- The map of the circle has the points of the curve. -/
@[simp]
theorem range_circleOfCurve (γ : SimpleClosedCurve (𝓡 2) F) :
    range (circleOfCurve γ) = γ.range := by
  rw [circleOfCurve, Manifold.range_circleDescent (periodic_comp_mul γ)]
  exact (mul_left_surjective₀ (inv_ne_zero (by positivity : 2 * π ≠ 0))).range_comp γ.toFun

variable [IsManifold (𝓡 2) ∞ F]

/-- The complement of a simple closed curve is dense. -/
theorem dense_compl_range_curve (γ : SimpleClosedCurve (𝓡 2) F) : Dense γ.rangeᶜ :=
  interior_eq_empty_iff_dense_compl.1 <|
    interior_eq_empty_of_subset_curves (I := 𝓡 2) (γ := fun _ : Unit => γ.toFun)
      (s := fun _ => univ) (by simp) (fun _ t _ => (γ.contMDiff_toFun t).of_le (by simp))
      fun _ ⟨t, ht⟩ => mem_iUnion.2 ⟨(), t, trivial, ht⟩

variable [T2Space F]

/-- The map of the circle is a smooth embedding. -/
theorem isSmoothEmbedding_circleOfCurve (γ : SimpleClosedCurve (𝓡 2) F) :
    Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (circleOfCurve γ) := by
  refine Manifold.isSmoothEmbedding_circleDescent (by simp)
    (γ.contMDiff_toFun.comp (contDiff_const.mul contDiff_id).contMDiff) (periodic_comp_mul γ)
    (fun s => Surface.CircleImmersion.mfderiv_comp_mul_ne_zero γ.contMDiff_toFun
      (inv_ne_zero (by positivity)) fun h => γ.immersion _ (DFunLike.congr_fun h (1 : ℝ)))
    fun s t h => ?_
  obtain ⟨k, hk⟩ := γ.injective_mod _ _ h
  refine ⟨-k, ?_⟩
  field_simp at hk
  push_cast
  linarith

variable (F) in
/-- The simple closed curves of period one are the smooth embeddings of the unit circle. -/
def simpleClosedCurveEquiv :
    SimpleClosedCurve (𝓡 2) F ≃
      {f : Circle → F // Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ f} where
  toFun γ := ⟨circleOfCurve γ, isSmoothEmbedding_circleOfCurve γ⟩
  invFun f := SimpleClosedCurve.ofCircle f.1 f.2
  left_inv γ := curve_ext (circleOfCurve_exp γ)
  right_inv f := Subtype.ext <| funext fun z => by
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    rw [← mul_inv_cancel_left₀ (by positivity : 2 * π ≠ 0) s]
    exact circleOfCurve_exp (SimpleClosedCurve.ofCircle f.1 f.2) _

/-- The curves of embedded circles run through these circles. -/
theorem circleOfCurve_ofCircle {f : Circle → F}
    (hf : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ f) :
    circleOfCurve (SimpleClosedCurve.ofCircle f hf) = f :=
  congrArg Subtype.val ((simpleClosedCurveEquiv F).apply_symm_apply ⟨f, hf⟩)

end Curve

section CutSystem

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] {n : ℕ}

/-- Vertices with the same curves are equal. -/
theorem cutVertex_ext {x y : CutVertex n F} (h : ∀ i t, x.curve i t = y.curve i t) : x = y := by
  cases x
  cases y
  congr
  exact funext fun i => curve_ext (h i)

variable [IsManifold (𝓡 2) ∞ F] [T2Space F]

/-- Periodic curves form a cut system which no further curve extends exactly when the embedded
circles that they run through form a maximal cut system. -/
theorem isMaximalCutSystem_iff {c : Fin n → SimpleClosedCurve (𝓡 2) F} :
    Surface.IsMaximalCutSystem (𝓡 2) (fun i => circleOfCurve (c i)) ↔
      IsCutSystem c ∧ ∀ δ : SimpleClosedCurve (𝓡 2) F, (∀ i, Disjoint (c i).range δ.range) →
        ¬ IsPreconnected ((⋃ i, (c i).range)ᶜ \ δ.range) := by
  have hmax : ∀ δ : SimpleClosedCurve (𝓡 2) F, (⋃ i, (c i).range)ᶜ.Nonempty →
      (IsConnected ((⋃ i, (c i).range) ∪ δ.range)ᶜ ↔
        IsPreconnected ((⋃ i, (c i).range)ᶜ \ δ.range)) := fun δ hne => by
    rw [compl_union, ← sdiff_eq]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    exact (dense_compl_range_curve δ).inter_open_nonempty _
      (isClosed_iUnion_of_finite fun i => (c i).isCompact_range.isClosed).isOpen_compl hne
  simp only [Surface.IsMaximalCutSystem, range_circleOfCurve, IsCutSystem]
  constructor
  · rintro ⟨-, hd, hc, hm⟩
    refine ⟨⟨hd, hc⟩, fun δ hδ hp => hm (circleOfCurve δ) (isSmoothEmbedding_circleOfCurve δ) ?_ ?_⟩
    · rw [range_circleOfCurve, disjoint_iUnion_right]
      exact fun i => (hδ i).symm
    · rw [range_circleOfCurve]
      exact (hmax δ hc.nonempty).2 hp
  · rintro ⟨⟨hd, hc⟩, hm⟩
    refine ⟨fun i => isSmoothEmbedding_circleOfCurve (c i), hd, hc, fun f hf hdf hcf => ?_⟩
    have hr := SimpleClosedCurve.range_ofCircle hf
    rw [disjoint_iUnion_right] at hdf
    refine hm (SimpleClosedCurve.ofCircle f hf) (fun i => hr ▸ (hdf i).symm) ?_
    exact (hmax _ hc.nonempty).1 (hr.symm ▸ hcf)

variable (F n) in
/-- **The vertices of the graph of cut systems are the maximal cut systems**: the curves of a vertex
run along the circles of the maximal cut system. -/
def cutVertexEquiv :
    CutVertex n F ≃ {γ : Fin n → Circle → F // Surface.IsMaximalCutSystem (𝓡 2) γ} where
  toFun x := ⟨fun i => circleOfCurve (x.curve i),
    isMaximalCutSystem_iff.2 ⟨x.isCutSystem, x.maximal⟩⟩
  invFun γ :=
    have h : IsCutSystem (fun i => SimpleClosedCurve.ofCircle (γ.1 i) (γ.2.1 i)) ∧ _ :=
      isMaximalCutSystem_iff.1 (by simpa only [circleOfCurve_ofCircle] using γ.2)
    ⟨_, h.1, h.2⟩
  left_inv x := cutVertex_ext fun i => circleOfCurve_exp (x.curve i)
  right_inv γ := Subtype.ext <| funext fun i => circleOfCurve_ofCircle (γ.2.1 i)

/-- The circles of a vertex, read along `t ↦ exp (2πit)`, are its curves. -/
@[simp]
theorem cutVertexEquiv_apply_exp (x : CutVertex n F) (i : Fin n) (t : ℝ) :
    (cutVertexEquiv F n x).1 i (Circle.exp (2 * π * t)) = x.curve i t :=
  circleOfCurve_exp _ _

/-- Maps of the circle into a surface form a maximal cut system exactly when, read along
`t ↦ exp (2πit)`, they are the curves of a vertex. -/
theorem isMaximalCutSystem_iff_exists_cutVertex {γ : Fin n → Circle → F} :
    Surface.IsMaximalCutSystem (𝓡 2) γ ↔
      ∃ x : CutVertex n F, ∀ i t, x.curve i t = γ i (Circle.exp (2 * π * t)) := by
  refine ⟨fun h => ⟨(cutVertexEquiv F n).symm ⟨γ, h⟩, fun i t => rfl⟩, fun ⟨x, hx⟩ => ?_⟩
  convert (cutVertexEquiv F n x).2 using 1
  funext i z
  obtain ⟨s, rfl⟩ := Circle.exp_surjective z
  rw [← mul_inv_cancel_left₀ (by positivity : 2 * π ≠ 0) s, cutVertexEquiv_apply_exp, hx]

end CutSystem

end Published3.Links
