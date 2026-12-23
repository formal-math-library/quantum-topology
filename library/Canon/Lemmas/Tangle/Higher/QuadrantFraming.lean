import Canon.Lemmas.Tangle.Higher.ProductFraming
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Framed submanifolds through a corner

The quadrant `[0, ∞)^j` is a manifold with corners, and so is its product with `ℝ^c`, framed by
the identity.  This file tests the transversality clause of `HigherTangle.IsLocalEquationAt` at
the corner.

* In the product `[0, ∞)^j × ℝ^c` the slice `[0, ∞)^j × {b}` passes through the corner `(0, b)`
  and is transverse to all the strata: it is a framed submanifold of codimension `c`, with
  constant Gauss plane `0 × ℝ^c`.  These are the identity morphisms of the higher categories of
  tangles, as subsets of a cube times a disk.
* In the quadrant `[0, ∞)^n` itself no subset has a transverse local equation of positive
  codimension at the corner: the stratum of the corner is a point.  In particular the diagonal of
  the quarter plane is not a submanifold in the sense of `HigherTangle.Framing`.

## Main definitions

* `HigherTangle.StableFraming.quadrantProd j c`: the framing of `[0, ∞)^j × ℝ^c`.
* `HigherTangle.quadrantSliceFraming j c b`: the framing of the slice `[0, ∞)^j × {b}`.

## Main statements

* `HigherTangle.gaussPlane_quadrant_slice`: the Gauss plane of the slice, at the corner too.
* `HigherTangle.exists_stableFraming_quadrant_slice`: the summary, in terms of
  `HigherTangle.StableFraming` and `HigherTangle.Framing` only.
* `HigherTangle.not_isLocalEquationAt_quadrant_corner`: nothing of positive codimension is
  transverse to the corner of the quadrant.
-/

open scoped Manifold ContDiff Topology

open Set Filter

namespace HigherTangle

section Slice

/-- The framing of the product `[0, ∞)^j × ℝ^c` of a quadrant and a Euclidean space, with values
in the Euclidean product `ℝ^j × ℝ^c`: the identity at every point, with nothing added to the
tangent bundle. -/
noncomputable def StableFraming.quadrantProd (j c : ℕ) :
    StableFraming ((modelWithCornersEuclideanQuadrant j).prod (𝓡 c))
      (EuclideanQuadrant j × EuclideanSpace ℝ (Fin c)) ((Fin 0 → ℝ) × (Fin 0 → ℝ))
      (WithLp 2 (EuclideanSpace ℝ (Fin j) × EuclideanSpace ℝ (Fin c))) :=
  ((StableFraming.const (modelWithCornersEuclideanQuadrant j)
      (ContinuousLinearEquiv.prodUnique ℝ (EuclideanSpace ℝ (Fin j)) (Fin 0 → ℝ))).prod
    (StableFraming.self (EuclideanSpace ℝ (Fin c)))).mapEquiv
    (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin j))
      (EuclideanSpace ℝ (Fin c))).symm

/-- The framing of `[0, ∞)^j × ℝ^c` is the identity. -/
theorem StableFraming.quadrantProd_apply (j c : ℕ)
    (z : EuclideanQuadrant j × EuclideanSpace ℝ (Fin c))
    (v : TangentSpace ((modelWithCornersEuclideanQuadrant j).prod (𝓡 c)) z)
    (w : (Fin 0 → ℝ) × (Fin 0 → ℝ)) :
    (StableFraming.quadrantProd j c).1 z (v, w) = WithLp.toLp 2 (v.1, v.2) :=
  rfl

/-- At every point of the slice `[0, ∞)^j × {b}` of `[0, ∞)^j × ℝ^c`, the corner `(0, b)`
included, the Gauss plane is the second factor `0 × ℝ^c`. -/
theorem gaussPlane_quadrant_slice (j c : ℕ) (a : EuclideanQuadrant j)
    (b : EuclideanSpace ℝ (Fin c))
    (u : WithLp 2 (EuclideanSpace ℝ (Fin j) × EuclideanSpace ℝ (Fin c))) :
    u ∈ (StableFraming.quadrantProd j c).gaussPlane
        {p : EuclideanQuadrant j × EuclideanSpace ℝ (Fin c) | p.2 = b} (a, b) ↔ u.fst = 0 := by
  rw [StableFraming.quadrantProd, gaussPlane_slice]
  exact mem_slicePlane_iff_fst_eq_zero (StableFraming.self (EuclideanSpace ℝ (Fin c))) b u

/-- The slice `[0, ∞)^j × {b}` of the framed manifold with corners `[0, ∞)^j × ℝ^c` is a framed
submanifold of codimension `c`, through the corner: the constant homotopy at `0 × ℝ^c`. -/
noncomputable def quadrantSliceFraming (j c : ℕ) (b : EuclideanSpace ℝ (Fin c)) :
    Framing (StableFraming.quadrantProd j c) c
      {p : EuclideanQuadrant j × EuclideanSpace ℝ (Fin c) | p.2 = b}
      (slicePlane (V₁ := EuclideanSpace ℝ (Fin j)) (StableFraming.self (EuclideanSpace ℝ (Fin c)))
        (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin j))
          (EuclideanSpace ℝ (Fin c))).symm b) :=
  Framing.slice _ _ _ b finrank_euclideanSpace_fin

/-- **A framed submanifold through a corner.**  The product `[0, ∞)^j × ℝ^c` has a framing for
which every slice `[0, ∞)^j × {b}`, which contains the corner point `(0, b)`, is a framed
submanifold of codimension `c` with constant Gauss map. -/
theorem exists_stableFraming_quadrant_slice (j c : ℕ) :
    ∃ τ : StableFraming ((modelWithCornersEuclideanQuadrant j).prod (𝓡 c))
        (EuclideanQuadrant j × EuclideanSpace ℝ (Fin c)) ((Fin 0 → ℝ) × (Fin 0 → ℝ))
        (WithLp 2 (EuclideanSpace ℝ (Fin j) × EuclideanSpace ℝ (Fin c))),
      ∀ b : EuclideanSpace ℝ (Fin c),
        ∃ P₀ : Submodule ℝ (WithLp 2 (EuclideanSpace ℝ (Fin j) × EuclideanSpace ℝ (Fin c))),
          Nonempty (Framing τ c
            {p : EuclideanQuadrant j × EuclideanSpace ℝ (Fin c) | p.2 = b} P₀) ∧
            ∀ a : EuclideanQuadrant j,
              τ.gaussPlane {p : EuclideanQuadrant j × EuclideanSpace ℝ (Fin c) | p.2 = b}
                (a, b) = P₀ :=
  ⟨StableFraming.quadrantProd j c, fun b => ⟨_, ⟨quadrantSliceFraming j c b⟩, fun a =>
    gaussPlane_slice _ _ _ a b⟩⟩

end Slice

section Corner

variable {n : ℕ}

/-- A vector of the positive tangent cone of the quadrant at a point with `i`-th coordinate zero
has a non-negative `i`-th coordinate. -/
theorem apply_nonneg_of_mem_posTangentConeAt_quadrant {p v : EuclideanSpace ℝ (Fin n)}
    {i : Fin n} (hp : p i = 0)
    (hv : v ∈ posTangentConeAt (range (modelWithCornersEuclideanQuadrant n)) p) : 0 ≤ v i := by
  obtain ⟨α, l, hl, c, d, -, hds, hcd⟩ := exists_fun_of_mem_tangentConeAt hv
  have hcont : Tendsto (fun a => (c a • d a) i) l (𝓝 (v i)) :=
    ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous.tendsto v).comp hcd
  refine ge_of_tendsto hcont ?_
  filter_upwards [hds] with a ha
  obtain ⟨q, hq⟩ := ha
  have h1 : 0 ≤ (p + d a) i := by
    rw [← hq]
    exact q.2 i
  have h2 : 0 ≤ d a i := by
    simpa [hp] using h1
  have h3 : (c a • d a) i = (c a : ℝ) * d a i := rfl
  rw [h3]
  exact mul_nonneg (c a).2 h2

/-- **Nothing of positive codimension is transverse to the corner of the quadrant.**  At the
corner `0` of the quadrant `[0, ∞)^n`, no subset has a transverse local equation with values in
`ℝ^(c+1)`: a vector `v` with `v` and `-v` in the tangent cone of the quadrant at the corner is
zero. -/
theorem not_isLocalEquationAt_quadrant_corner (M₀ : Set (EuclideanQuadrant n)) {c : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Fin (c + 1) → ℝ) :
    ¬ IsLocalEquationAt (modelWithCornersEuclideanQuadrant n) M₀ (0 : EuclideanQuadrant n) F := by
  rintro ⟨-, htr, -⟩
  obtain ⟨v, hv, hnv, hvw⟩ := htr fun _ => 1
  have hp : ∀ i, extChartAt (modelWithCornersEuclideanQuadrant n) (0 : EuclideanQuadrant n)
      (0 : EuclideanQuadrant n) i = 0 := fun i => rfl
  have hv0 : v = 0 := by
    ext i
    have h1 := apply_nonneg_of_mem_posTangentConeAt_quadrant (hp i) hv
    have h2 := apply_nonneg_of_mem_posTangentConeAt_quadrant (hp i) hnv
    have h3 : (-v) i = -(v i) := rfl
    rw [h3] at h2
    show v i = 0
    linarith
  rw [hv0, map_zero] at hvw
  have := congrFun hvw 0
  simp at this

end Corner

end HigherTangle
