/-
Coefficients of the sums of series across a node, uniformly in the parameter.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Sewing.SeriesFunctions

/-!
# The tuples of a series at small parameters

A series across a node with growth `C S ^ k` off the discs has, at every parameter `z` with
`‖z‖ S ≤ 1 / 2`, coefficients bounded by `2 C` times the powers of the radius, and a coefficient
which vanishes in all higher terms is constant.

## Main results

* `FarTopology.ConformalBlocks.IsNodalSeries.norm_coeff_expansionSum_le`: the bound.
* `FarTopology.ConformalBlocks.IsNodalSeries.coeff_expansionSum_eq_zero`: the constant ones.
-/

open Set Metric CFT
open scoped Manifold

noncomputable section

namespace FarTopology.ConformalBlocks

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {κ : Type*}
  {P : InsertionData X κ} {a b : κ} {r S : ℝ} {u : ℕ → markedFunctions P} {i : κ}

namespace IsNodalSeries

variable (h : IsNodalSeries P a b r S u) (hia : i ≠ a) (hib : i ≠ b)
include h hia hib

/-- A coefficient which vanishes in all higher terms is that of the first term. -/
theorem coeff_expansionSum_eq_zero (z : ℂ) {j : ℤ}
    (hj : ∀ k, 1 ≤ k → (expansionHom P (u k) i).coeff j = 0) :
    (expansionSum P u z i).coeff j = (expansionHom P (u 0) i).coeff j := by
  rw [h.coeff_expansionSum z hia hib,
    tsum_eq_single 0 fun k hk => by rw [hj k (Nat.one_le_iff_ne_zero.2 hk), mul_zero]]
  simp

/-- **The coefficients are bounded uniformly** at small parameters. -/
theorem norm_coeff_expansionSum_le (hr : IsDiscRadius P r) (hS : 0 ≤ S) {C : ℝ} (hC : 0 ≤ C)
    (hu : ∀ k, ∀ y ∈ discExterior P r, ‖(u k).1 y‖ ≤ C * S ^ k) {z : ℂ} (hz : ‖z‖ * S ≤ 1 / 2)
    (j : ℤ) : ‖(expansionSum P u z i).coeff j‖ ≤ 2 * C * (2 * r) ^ (-j) := by
  have hr2 : (0 : ℝ) < 2 * r := by linarith [hr.pos]
  rw [h.coeff_expansionSum z hia hib]
  refine (tsum_of_norm_bounded ((hasSum_geometric_of_lt_one (by positivity)
    (hz.trans_lt one_half_lt_one)).mul_left (C * (2 * r) ^ (-j))) fun k => ?_).trans ?_
  · rw [norm_mul, norm_pow]
    refine (mul_le_mul_of_nonneg_left (norm_coeff_expansionHom_le hr (hu k)
      (by linarith [hr.pos]) le_rfl i j) (by positivity)).trans_eq ?_
    rw [mul_pow]
    ring
  · rw [show 2 * C * (2 * r) ^ (-j) = C * (2 * r) ^ (-j) * 2 by ring]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [inv_le_comm₀ (by linarith) two_pos]
    linarith

end IsNodalSeries

end FarTopology.ConformalBlocks

end
