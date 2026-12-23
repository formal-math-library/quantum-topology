/-
The round circles of the half-plane bound discs.
-/
import Canon.Lemmas.SurfaceDiagram.Circle
import Canon.Surface.Curve

/-!
# The round circle bounds a disc

The round circle of radius `1` about the point `(2, a)` of the closed half-plane, the circle
`Skein.SurfaceDiagram.Circle.circle a`, is the boundary of the round disc that it encloses: the
translation of the closed unit disc of `ℂ` to that disc is an embedding which maps the unit
circle onto it.

## Main results

* `Skein.SurfaceDiagram.Circle.boundsDisk_circle`: the round circle bounds a disc in the
  half-plane.
-/

open scoped Manifold ContDiff Topology

namespace Skein.SurfaceDiagram.Circle

/-- The round circle of radius `1` about `(2, a)` bounds a disc in the closed half-plane. -/
theorem boundsDisk_circle (a : ℝ) : Surface.BoundsDisk (circle a) := by
  have hT : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  have hpos : ∀ z : Metric.closedBall (0 : ℂ) 1, 0 ≤ 2 + (z : ℂ).re := fun z => by
    have h1 := Complex.abs_re_le_norm (z : ℂ)
    have h3 : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
    have h2 := (abs_le.1 (h1.trans h3)).1
    linarith
  let f : Metric.closedBall (0 : ℂ) 1 → EuclideanHalfSpace 2 := fun z =>
    ⟨!₂[2 + (z : ℂ).re, a + (z : ℂ).im], by
      simp only [Matrix.cons_val_zero]
      exact hpos z⟩
  have hf : Continuous f := Continuous.subtype_mk (by fun_prop) _
  have hinj : Function.Injective f := by
    intro z w hzw
    have h := congrArg Subtype.val hzw
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
    simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    exact Subtype.ext (Complex.ext (by linarith) (by linarith))
  have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  refine ⟨f, (hf.isClosedEmbedding hinj).isEmbedding, ?_⟩
  ext x
  rw [mem_circle_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz' : ‖(z : ℂ)‖ = 1 := hz
    have h := Complex.sq_norm (z : ℂ)
    rw [hz', Complex.normSq_apply] at h
    simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  · intro hx
    have hz : ‖(⟨x.1 0 - 2, x.1 1 - a⟩ : ℂ)‖ = 1 := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      simp only
      rw [hx, Real.sqrt_one]
    refine ⟨⟨⟨x.1 0 - 2, x.1 1 - a⟩, mem_closedBall_zero_iff.2 hz.le⟩, hz, ?_⟩
    apply Subtype.ext
    change (!₂[2 + (x.1 0 - 2), a + (x.1 1 - a)] : EuclideanSpace ℝ (Fin 2)) = x.1
    ext i
    fin_cases i <;> simp

end Skein.SurfaceDiagram.Circle
