import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.Topology.UnitInterval

/-! # The time of a point of a topological simplex under a simplex of `Δ[1]`

A `k`-simplex `τ` of `Δ[1]` is a monotone map from the vertices of the `k`-simplex to `{0, 1}`.
It sends a point `p` of the topological `k`-simplex to a point of the topological `1`-simplex,
whose barycentric coordinate at the vertex `1` is the time `t_τ(p) ∈ [0, 1]`.  The time is
continuous in `p` and natural in `k`; on the boundary of `Δ[1]` it is `0` or `1`; under the
nondegenerate edge of `Δ[1]` it is the coordinate of the topological `1`-simplex. -/

universe u

open CategoryTheory Simplicial Opposite

namespace SSet

/-- The time in `[0, 1]` of a point `p` of the topological `k`-simplex under a `k`-simplex `τ` of
`Δ[1]`: the barycentric coordinate at the vertex `1` of the image of `p` in the topological
`1`-simplex. -/
noncomputable def edgeTime {k : SimplexCategoryᵒᵖ} (τ : (Δ[1] : SSet.{u}).obj k)
    (p : _root_.stdSimplex ℝ (Fin (k.unop.len + 1))) : unitInterval :=
  ⟨_root_.stdSimplex.map (stdSimplex.asOrderHom τ) p 1, _root_.stdSimplex.zero_le _ _,
    _root_.stdSimplex.le_one _ _⟩

/-- The time is continuous in the point. -/
theorem continuous_edgeTime {k : SimplexCategoryᵒᵖ} (τ : (Δ[1] : SSet.{u}).obj k) :
    Continuous (edgeTime τ) :=
  ((continuous_apply 1).comp
    (continuous_subtype_val.comp (_root_.stdSimplex.continuous_map _))).subtype_mk _

/-- The time is natural: the time of `p` under a face or degeneracy of `τ` is the time under `τ`
of the image of `p`. -/
theorem edgeTime_map {k l : SimplexCategoryᵒᵖ} (θ : k ⟶ l) (τ : (Δ[1] : SSet.{u}).obj k)
    (p : _root_.stdSimplex ℝ (Fin (l.unop.len + 1))) :
    edgeTime ((Δ[1] : SSet.{u}).map θ τ) p = edgeTime τ (_root_.stdSimplex.map θ.unop p) := by
  apply Subtype.ext
  simp only [edgeTime, _root_.stdSimplex.map_comp_apply]
  rfl

/-- Under a simplex of the boundary of `Δ[1]` the time is `0` or `1`. -/
theorem edgeTime_of_mem_boundary {k : SimplexCategoryᵒᵖ} (τ : (Δ[1] : SSet.{u}).obj k)
    (hτ : τ ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj k)
    (p : _root_.stdSimplex ℝ (Fin (k.unop.len + 1))) : edgeTime τ p = 0 ∨ edgeTime τ p = 1 := by
  obtain ⟨j, hj⟩ : ∃ j, j ∉ Set.range (stdSimplex.asOrderHom τ) := by
    have hτ' : ¬Function.Surjective (stdSimplex.asOrderHom τ) := hτ
    simpa only [Function.Surjective, not_forall, Set.mem_range] using hτ'
  have hz : (_root_.stdSimplex.map (stdSimplex.asOrderHom τ) p).1 j = 0 := by
    classical
    change FunOnFinite.linearMap ℝ ℝ (stdSimplex.asOrderHom τ) p j = 0
    rw [FunOnFinite.linearMap_apply_apply]
    exact Finset.sum_eq_zero fun i hi => (hj ⟨i, (Finset.mem_filter.1 hi).2⟩).elim
  have hs := (_root_.stdSimplex.map (stdSimplex.asOrderHom τ) p).2.2
  rw [Fin.sum_univ_two] at hs
  fin_cases j
  · right
    apply Subtype.ext
    change (_root_.stdSimplex.map (stdSimplex.asOrderHom τ) p).1 1 = 1
    change (_root_.stdSimplex.map (stdSimplex.asOrderHom τ) p).1 0 = 0 at hz
    rw [hz, zero_add] at hs
    exact hs
  · left
    exact Subtype.ext hz

/-- Under the nondegenerate edge of `Δ[1]`, the point of the topological `1`-simplex with
coordinate `t` has time `t`. -/
theorem edgeTime_id (t : unitInterval) :
    edgeTime (k := op ⦋1⦌) (stdSimplex.objEquiv.{u}.symm (𝟙 ⦋1⦌))
      (stdSimplexHomeomorphUnitInterval.symm t) = t := by
  apply Subtype.ext
  change (_root_.stdSimplex.map id (stdSimplexHomeomorphUnitInterval.symm t)).1 1 = t
  rw [_root_.stdSimplex.map_id_apply]
  rfl

end SSet
