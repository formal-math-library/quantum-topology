/-
The boundary of a convex body is a locally flat sphere.
-/
import Canon.Lemmas.TopManifold.InwardFrontier
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# The boundary of a convex body

## Main results

* `TopManifold.hasFlatChartAt_frontier_of_convex`: the boundary of a convex body is locally flat.
* `TopManifold.nonempty_frontier_homeomorph_sphere`: it is homeomorphic to the unit sphere.
-/

open Set Metric Topology Filter Module

namespace TopManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}

/-- The vectors that lead to an interior point of a convex body point into this body. -/
theorem isInwardAt_of_convex (hK : Convex ℝ K) {x : E} (hx : x ∈ interior K) (p : E) :
    IsInwardAt K p (x - p) := by
  have h1 : ∀ᶠ y in 𝓝 p, x + (y - p) ∈ interior K := by
    refine (by fun_prop : Continuous fun y => x + (y - p)).continuousAt
      (isOpen_interior.mem_nhds ?_)
    rwa [sub_self, add_zero]
  have h2 : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioo 0 1 := Ioo_mem_nhdsGT one_pos
  filter_upwards [h1.prod_mk h2] with y hy hyK
  have := hK.combo_self_interior_mem_interior hyK hy.1 (sub_nonneg.2 hy.2.2.le) hy.2.1
    (sub_add_cancel 1 y.2)
  convert this using 1
  module

/-- The boundary of a convex body is locally flat. -/
theorem hasFlatChartAt_frontier_of_convex [FiniteDimensional ℝ E] {k : ℕ}
    (hk : finrank ℝ E = k + 1) (hK : Convex ℝ K) (hc : IsClosed K) (hi : (interior K).Nonempty)
    {p : E} (hp : p ∈ frontier K) : HasFlatChartAt (k + 1) k (frontier K) p :=
  let ⟨_, hx⟩ := hi
  (isInwardAt_of_convex hK hx p).hasFlatChartAt_frontier hk hc hp

/-- The boundary of a convex body is homeomorphic to the unit sphere. -/
theorem nonempty_frontier_homeomorph_sphere [FiniteDimensional ℝ E] {n : ℕ} (hn : finrank ℝ E = n)
    (hK : Convex ℝ K) (hc : IsCompact K) (hi : (interior K).Nonempty) :
    Nonempty (frontier K ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  let L : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) := ContinuousLinearEquiv.ofFinrankEq (by simp [hn])
  obtain ⟨h, -, -, hh⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (hK.linear_image L.toLinearMap) (L.toHomeomorph.image_interior K ▸ hi.image L)
    (hc.image L.continuous).isBounded
  refine ⟨((L.toHomeomorph.trans h).image (frontier K)).trans (Homeomorph.setCongr ?_)⟩
  exact (image_comp h L _).trans ((congrArg _ (L.toHomeomorph.image_frontier K)).trans hh)

end TopManifold
