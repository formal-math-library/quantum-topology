import Canon.Lemmas.Analysis.SecondDerivative
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Canon.Lemmas.Manifold.BoundaryLine.Basic

/-!
# Real functions read in a chart, along lines and at the boundary of a half-space

Calculus lemmas for a real function `f` on a manifold, read in the preferred chart at a point
`x`, that do not mention critical points.

* `Manifold.fderivWithin_apply_eq_zero_of_eventually_const`,
  `Manifold.fderivWithin_fderivWithin_apply_eq_zero`: the first and the second derivative within
  a set vanish along a line of the set on which the function, respectively its derivative in a
  fixed direction, is constant.
* `Manifold.mdifferentiableAt_of_eventuallyEq`, `Manifold.mfderiv_eq_fderiv_of_eventuallyEq`: if
  `f`, read in the preferred chart at `x`, agrees near the image of `x` with a differentiable
  function `g` on the model vector space, then `f` is differentiable at `x` and its differential
  is the derivative of `g`.
* `Manifold.eventually_add_smul_mem_frontier_range_halfSpace_iff`: the lines that stay in the
  boundary hyperplane of the closed half-space are those in the directions `v` with `v 0 = 0`.
* `Manifold.isBoundaryPoint_halfSpace_iff`: the boundary points of a manifold modelled on the
  closed half-space are the points whose preferred chart has coordinate `0` equal to zero.
* `Manifold.mfderiv_comp_val_halfSpace`, `Manifold.fderivWithin_fderivWithin_comp_val_halfSpace`:
  the differential and the second derivative in the preferred chart of the restriction to the
  closed half-space of a function on `ℝⁿ`.
* `Manifold.fderiv_planeQuadratic`, `Manifold.fderiv_fderiv_planeQuadratic`: the derivatives of
  the polynomial `a x + b y + c x² + d x y + e y²` on the plane.
-/

open scoped Manifold
open Filter Topology Set

namespace Manifold

section Line

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- If the line `t ↦ p + t • u` stays in the set `s` for small `t`, and `g` is constant along
it for small `t`, then a derivative of `g` within `s` at `p` vanishes on `u`. -/
theorem apply_eq_zero_of_eventually_const {s : Set E} {g : E → F} {g' : E →L[ℝ] F} {p u : E}
    {c : F} (hg : HasFDerivWithinAt g g' s p) (hs : ∀ᶠ t : ℝ in 𝓝 0, p + t • u ∈ s)
    (hc : ∀ᶠ t : ℝ in 𝓝 0, g (p + t • u) = c) : g' u = 0 := by
  have hγ : HasDerivAt (fun t : ℝ => p + t • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add p
  have h1 : HasDerivAt (g ∘ fun t : ℝ => p + t • u) (g' u) 0 :=
    hg.comp_hasDerivAt_of_eq 0 hγ hs (by simp)
  have h2 : HasDerivAt (g ∘ fun t : ℝ => p + t • u) 0 0 :=
    (hasDerivAt_const (0 : ℝ) c).congr_of_eventuallyEq hc
  exact h1.unique h2

/-- If the line `t ↦ p + t • u` stays in the set `s` for small `t`, and `g` is constant along
it for small `t`, then the derivative of `g` within `s` at `p` vanishes on `u`. -/
theorem fderivWithin_apply_eq_zero_of_eventually_const {s : Set E} {g : E → F} {p u : E} {c : F}
    (hg : DifferentiableWithinAt ℝ g s p) (hs : ∀ᶠ t : ℝ in 𝓝 0, p + t • u ∈ s)
    (hc : ∀ᶠ t : ℝ in 𝓝 0, g (p + t • u) = c) : fderivWithin ℝ g s p u = 0 :=
  apply_eq_zero_of_eventually_const hg.hasFDerivWithinAt hs hc

/-- If the line `t ↦ p + t • v` stays in the set `s` for small `t`, and the derivative of `g`
within `s` in the direction `u` vanishes along it for small `t`, then the second derivative of
`g` within `s` at `p` vanishes on the pair `(v, u)`. -/
theorem fderivWithin_fderivWithin_apply_eq_zero {s : Set E} {g : E → ℝ} {p u v : E}
    (hs' : UniqueDiffOn ℝ s) (hp : p ∈ s) (hg : ContDiffWithinAt ℝ 2 g s p)
    (hs : ∀ᶠ t : ℝ in 𝓝 0, p + t • v ∈ s)
    (hc : ∀ᶠ t : ℝ in 𝓝 0, fderivWithin ℝ g s (p + t • v) u = 0) :
    fderivWithin ℝ (fderivWithin ℝ g s) s p v u = 0 := by
  have hd : DifferentiableWithinAt ℝ (fderivWithin ℝ g s) s p :=
    (hg.fderivWithin_right (m := 1) hs' (by norm_num) hp).differentiableWithinAt (by norm_num)
  have hψ : HasFDerivWithinAt (fun y => fderivWithin ℝ g s y u)
      ((ContinuousLinearMap.apply ℝ ℝ u).comp (fderivWithin ℝ (fderivWithin ℝ g s) s p)) s p :=
    (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp_hasFDerivWithinAt p hd.hasFDerivWithinAt
  simpa using apply_eq_zero_of_eventually_const (u := v) (c := 0) hψ hs hc

end Line

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

end Chart

section HalfSpace

variable {n : ℕ} [NeZero n]

/-- In the closed half-space `{y | 0 ≤ y 0}` of `ℝⁿ`, the line through a boundary point `p` in
the direction `v` stays in the boundary hyperplane near `p` exactly when `v 0 = 0`. -/
theorem eventually_add_smul_mem_frontier_range_halfSpace_iff {p v : EuclideanSpace ℝ (Fin n)}
    (hp : p 0 = 0) :
    (∀ᶠ t : ℝ in 𝓝 0, p + t • v ∈ frontier (range (𝓡∂ n))) ↔ v 0 = 0 := by
  rw [frontier_range_modelWithCornersEuclideanHalfSpace]
  simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hp, zero_add]
  constructor
  · intro h
    obtain ⟨t, ht, ht'⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := ({0}ᶜ : Set ℝ)))).exists
    rcases mul_eq_zero.1 ht.symm with h0 | h0
    · exact absurd h0 ht'
    · exact h0
  · intro h
    exact Eventually.of_forall fun t => by rw [h, mul_zero]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]

/-- A point of a manifold modelled on the closed half-space `{y | 0 ≤ y 0}` is a boundary point
exactly when the coordinate `0` of its image in the preferred chart vanishes. -/
theorem isBoundaryPoint_halfSpace_iff {x : M} :
    (𝓡∂ n).IsBoundaryPoint x ↔ extChartAt (𝓡∂ n) x x 0 = 0 := by
  rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
  exact eq_comm

/-- The preferred chart of the closed half-space at a point is the inclusion into `ℝⁿ`. -/
theorem extChartAt_halfSpace_self (x : EuclideanHalfSpace n) : extChartAt (𝓡∂ n) x x = x.1 := by
  simp [chartAt_self_eq]

/-- A point of the closed half-space `{y | 0 ≤ y 0}` is a boundary point exactly when its
coordinate `0` vanishes. -/
theorem isBoundaryPoint_halfSpace_self_iff {x : EuclideanHalfSpace n} :
    (𝓡∂ n).IsBoundaryPoint x ↔ x.1 0 = 0 := by
  rw [isBoundaryPoint_halfSpace_iff, extChartAt_halfSpace_self]

/-- The restriction to the closed half-space of a function `F` on `ℝⁿ`, read in the preferred
chart at a point, is `F` on the half-space. -/
theorem comp_val_comp_extChartAt_symm_eventuallyEq (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanHalfSpace n) :
    (fun y : EuclideanHalfSpace n => F y.1) ∘ (extChartAt (𝓡∂ n) x).symm
      =ᶠ[𝓝[range (𝓡∂ n)] (extChartAt (𝓡∂ n) x x)] F :=
  eventuallyEq_of_eventually_eq_comp (Eventually.of_forall fun y => by simp [chartAt_self_eq])

/-- The restriction to the closed half-space of a function `F` on `ℝⁿ` is differentiable at the
points where `F` is. -/
theorem mdifferentiableAt_comp_val_halfSpace {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanHalfSpace n} (hF : DifferentiableAt ℝ F x.1) :
    MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, ℝ) (fun y : EuclideanHalfSpace n => F y.1) x :=
  mdifferentiableAt_of_eventuallyEq (by rw [extChartAt_halfSpace_self]; exact hF)
    (comp_val_comp_extChartAt_symm_eventuallyEq F x)

/-- The differential of the restriction to the closed half-space of a function `F` on `ℝⁿ` is
the derivative of `F`, at boundary points too. -/
theorem mfderiv_comp_val_halfSpace {F : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanHalfSpace n}
    (hF : DifferentiableAt ℝ F x.1) :
    mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) (fun y : EuclideanHalfSpace n => F y.1) x = fderiv ℝ F x.1 := by
  rw [mfderiv_eq_fderiv_of_eventuallyEq (by rw [extChartAt_halfSpace_self]; exact hF)
    (comp_val_comp_extChartAt_symm_eventuallyEq F x), extChartAt_halfSpace_self]

/-- The second derivative, within the half-space and in the preferred chart, of the restriction
to the closed half-space of a function `F` of class `C²` on `ℝⁿ` is the second derivative of
`F`, at boundary points too. -/
theorem fderivWithin_fderivWithin_comp_val_halfSpace {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanHalfSpace n} (hF : ContDiffAt ℝ 2 F x.1) :
    fderivWithin ℝ (fderivWithin ℝ ((fun y : EuclideanHalfSpace n => F y.1) ∘
      (extChartAt (𝓡∂ n) x).symm) (range (𝓡∂ n))) (range (𝓡∂ n)) (extChartAt (𝓡∂ n) x x) =
      fderiv ℝ (fderiv ℝ F) x.1 := by
  have hp : extChartAt (𝓡∂ n) x x = x.1 := extChartAt_halfSpace_self x
  have hF' : ContDiffAt ℝ 2 F (extChartAt (𝓡∂ n) x x) := by rw [hp]; exact hF
  rw [(SecondDerivative.fderivWithin_fderivWithin_eq (𝓡∂ n).uniqueDiffOn
    (p := extChartAt (𝓡∂ n) x x) (mem_range_self _) hF'
    (comp_val_comp_extChartAt_symm_eventuallyEq F x)).2, hp]

end HalfSpace

section Quadratic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative of `v ↦ L v + B v v` at `x` is `v ↦ L v + B x v + B v x`. -/
theorem fderiv_clm_add_bilin_self (L : E →L[ℝ] ℝ) (B : E →L[ℝ] E →L[ℝ] ℝ) :
    fderiv ℝ (fun v => L v + B v v) = fun x => L + (B + B.flip) x := by
  funext x
  exact (L.hasFDerivAt.add (SecondDerivative.hasFDerivAt_bilin_self B x)).fderiv

/-- The second derivative of `v ↦ L v + B v v` is `B + B.flip`. -/
theorem fderiv_fderiv_clm_add_bilin_self (L : E →L[ℝ] ℝ) (B : E →L[ℝ] E →L[ℝ] ℝ) (x : E) :
    fderiv ℝ (fderiv ℝ (fun v => L v + B v v)) x = B + B.flip := by
  rw [fderiv_clm_add_bilin_self]
  exact ((hasFDerivAt_const L x).add (B + B.flip).hasFDerivAt).fderiv.trans (zero_add _)

/-- The function `v ↦ L v + B v v` is smooth. -/
theorem contDiff_clm_add_bilin_self (L : E →L[ℝ] ℝ) (B : E →L[ℝ] E →L[ℝ] ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun v => L v + B v v) :=
  L.contDiff.add (B.isBoundedBilinearMap.contDiff.comp (contDiff_id.prodMk contDiff_id))

/-- The polynomial `a x + b y + c x² + d x y + e y²` of the coordinates `x = z 0` and `y = z 1`
of the plane is of the form `z ↦ L z + B z z`. -/
theorem planeQuadratic_eq (a b c d e : ℝ) :
    (fun z : EuclideanSpace ℝ (Fin 2) =>
      a * z 0 + b * z 1 + c * z 0 ^ 2 + d * (z 0 * z 1) + e * z 1 ^ 2) =
    fun z => (a • (EuclideanSpace.proj (0 : Fin 2) : _ →L[ℝ] ℝ) +
        b • (EuclideanSpace.proj (1 : Fin 2) : _ →L[ℝ] ℝ)) z +
      (c • (EuclideanSpace.proj (0 : Fin 2) : _ →L[ℝ] ℝ).smulRight
          (EuclideanSpace.proj (0 : Fin 2) : _ →L[ℝ] ℝ) +
        d • (EuclideanSpace.proj (0 : Fin 2) : _ →L[ℝ] ℝ).smulRight
          (EuclideanSpace.proj (1 : Fin 2) : _ →L[ℝ] ℝ) +
        e • (EuclideanSpace.proj (1 : Fin 2) : _ →L[ℝ] ℝ).smulRight
          (EuclideanSpace.proj (1 : Fin 2) : _ →L[ℝ] ℝ)) z z := by
  funext z
  simp
  ring

/-- The polynomial `a x + b y + c x² + d x y + e y²` on the plane is smooth. -/
theorem contDiff_planeQuadratic (a b c d e : ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun z : EuclideanSpace ℝ (Fin 2) =>
      a * z 0 + b * z 1 + c * z 0 ^ 2 + d * (z 0 * z 1) + e * z 1 ^ 2) := by
  rw [planeQuadratic_eq]
  exact contDiff_clm_add_bilin_self _ _

/-- The derivative at the origin of the polynomial `a x + b y + c x² + d x y + e y²` on the
plane is `v ↦ a v₀ + b v₁`. -/
theorem fderiv_planeQuadratic (a b c d e : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) =>
      a * z 0 + b * z 1 + c * z 0 ^ 2 + d * (z 0 * z 1) + e * z 1 ^ 2) 0 v =
      a * v 0 + b * v 1 := by
  rw [planeQuadratic_eq, fderiv_clm_add_bilin_self]
  simp

/-- The second derivative of the polynomial `a x + b y + c x² + d x y + e y²` on the plane is
`(u, v) ↦ 2 c u₀ v₀ + d (u₀ v₁ + u₁ v₀) + 2 e u₁ v₁`. -/
theorem fderiv_fderiv_planeQuadratic (a b c d e : ℝ) (x u v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) =>
      a * z 0 + b * z 1 + c * z 0 ^ 2 + d * (z 0 * z 1) + e * z 1 ^ 2)) x u v =
      2 * c * (u 0 * v 0) + d * (u 0 * v 1 + u 1 * v 0) + 2 * e * (u 1 * v 1) := by
  rw [planeQuadratic_eq, fderiv_fderiv_clm_add_bilin_self]
  simp
  ring

end Quadratic

end Manifold
