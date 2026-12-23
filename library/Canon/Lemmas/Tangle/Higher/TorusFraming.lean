import Canon.Lemmas.Tangle.Higher.ProductFraming
import Canon.Lemmas.Tangle.Higher.SphereFraming

/-!
# The framed torus and its framed circles

The torus `S¹ × S¹` has the product of the framings of its two circles, a `2`-framing with
values in the Euclidean plane `ℝ × ℝ`.  Each circle `S¹ × {b}` of the torus is a framed
submanifold of codimension one in the sense of `HigherTangle.Framing`: its Gauss map is constant,
with value the second axis of the plane, and the constant homotopy frames it.  This is an example
of a framed submanifold of a framed manifold that is not a Euclidean space.

## Main definitions

* `HigherTangle.StableFraming.torus`: the product framing of the torus.
* `HigherTangle.torusCircleFraming b`: the framing of the circle `S¹ × {b}`.

## Main statements

* `HigherTangle.gaussPlane_torus_circle`: the Gauss plane of `S¹ × {b}` at each of its points is
  the second axis.
* `HigherTangle.exists_stableFraming_torus_circle`: the summary, in terms of
  `HigherTangle.StableFraming` and `HigherTangle.Framing` only.
-/

open scoped Manifold ContDiff

namespace HigherTangle

/-- The framing of the torus `S¹ × S¹`: the product of the framings of the two circles, with
values in the Euclidean plane `ℝ × ℝ`.  A tangent vector `(v₁, v₂)` at `(z₁, z₂)` goes to the
pair of the determinants of `z₁` against `v₁` and of `z₂` against `v₂`. -/
noncomputable def StableFraming.torus :
    StableFraming ((𝓡 1).prod (𝓡 1))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
      ((Fin 0 → ℝ) × (Fin 0 → ℝ)) (WithLp 2 (ℝ × ℝ)) :=
  (StableFraming.circle.prod StableFraming.circle).mapEquiv
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm

/-- The value of the framing of the torus. -/
theorem StableFraming.torus_apply
    (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (v : TangentSpace ((𝓡 1).prod (𝓡 1)) z) (w : (Fin 0 → ℝ) × (Fin 0 → ℝ)) :
    StableFraming.torus.1 z (v, w) =
      WithLp.toLp 2 (circleDetMap z.1 v.1, circleDetMap z.2 v.2) :=
  rfl

/-- **The Gauss map of a circle of the framed torus.**  At every point of the circle `S¹ × {b}`
the Gauss plane is the second axis of the Euclidean plane. -/
theorem gaussPlane_torus_circle (a b : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (u : WithLp 2 (ℝ × ℝ)) :
    u ∈ StableFraming.torus.gaussPlane
        {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 | p.2 = b} (a, b) ↔ u.fst = 0 := by
  rw [StableFraming.torus, gaussPlane_slice]
  exact mem_slicePlane_iff_fst_eq_zero StableFraming.circle b u

/-- The circle `S¹ × {b}` of the framed torus is a framed submanifold of codimension one: the
constant homotopy at the second axis frames it. -/
noncomputable def torusCircleFraming (b : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    Framing StableFraming.torus 1
      {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 | p.2 = b}
      (slicePlane (V₁ := ℝ) StableFraming.circle
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm b) :=
  Framing.slice StableFraming.circle StableFraming.circle _ b finrank_euclideanSpace_fin

/-- **The torus has a framing for which its circles are framed submanifolds.**  There is a
`2`-framing of the torus `S¹ × S¹`, with values in the Euclidean plane, such that every circle
`S¹ × {b}` is a framed submanifold of codimension one whose Gauss map is constant. -/
theorem exists_stableFraming_torus_circle :
    ∃ τ : StableFraming ((𝓡 1).prod (𝓡 1))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
        ((Fin 0 → ℝ) × (Fin 0 → ℝ)) (WithLp 2 (ℝ × ℝ)),
      ∀ b : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ∃ P₀ : Submodule ℝ (WithLp 2 (ℝ × ℝ)),
          Nonempty (Framing τ 1
            {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
              Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 | p.2 = b} P₀) ∧
            ∀ a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
              τ.gaussPlane
                {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
                  Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 | p.2 = b} (a, b) = P₀ :=
  ⟨StableFraming.torus, fun b => ⟨_, ⟨torusCircleFraming b⟩, fun a =>
    gaussPlane_slice StableFraming.circle StableFraming.circle _ a b⟩⟩

end HigherTangle
