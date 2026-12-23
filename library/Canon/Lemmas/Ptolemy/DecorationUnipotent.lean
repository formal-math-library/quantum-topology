/-
A decorated representation of a triangulated manifold is boundary-unipotent.
-/
import Canon.Lemmas.Ptolemy.VertexStabilizer
import Canon.Ptolemy.BoundaryUnipotent

/-!
# Decorated representations are boundary-unipotent

A decorated representation takes the stabiliser of a vertex with the coset `a N` into `a N a⁻¹`. For
a triangulation of a compact manifold with collapsed boundary every peripheral subgroup is the
stabiliser of a vertex, so it is carried into a conjugate of the group `N`.

## Main results

* `Ptolemy.DecoratedRepresentation.conj_mem_unipotentSubgroup`: the image of a stabiliser.
* `Ptolemy.DecoratedRepresentation.isUnipotentOn_boundary`: the representation is
  boundary-unipotent.
-/

open scoped Manifold

universe u v

namespace Ptolemy.DecoratedRepresentation

variable {τ : Type v} {g : TetrahedralGluing τ} {n : ℕ}

/-- The image of the stabiliser of a vertex with the coset `a N` lies in `a N a⁻¹`. -/
theorem conj_mem_unipotentSubgroup {Y : Type u} [TopologicalSpace Y] {ι : C(↥(g.idealVerticesᶜ), Y)}
    {y₀ : Y} (d : DecoratedRepresentation g ι y₀ n) {v : LiftedVertex g ι y₀}
    {a : Matrix.SpecialLinearGroup (Fin n) ℂ} (ha : d.vertexCoset v = a) {p : FundamentalGroup Y y₀}
    (hp : p ∈ MulAction.stabilizer (FundamentalGroup Y y₀) v) :
    a⁻¹ * d.rep p * a ∈ unipotentSubgroup n := by
  have e := d.vertexCoset_smul p v
  rw [MulAction.mem_stabilizer_iff.1 hp, ha] at e
  exact mul_assoc a⁻¹ (d.rep p) a ▸ QuotientGroup.eq.1 e

/-- **A decorated representation is boundary-unipotent.** -/
theorem isUnipotentOn_boundary {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] {h : g.space ≃ₜ BoundaryCollapse M}
    {hcone : BoundaryCollapse.conePoints M ⊆ h '' g.idealVertices} {x₀ : M}
    (d : DecoratedRepresentation g (g.complementMap h hcone) x₀ n) :
    FundamentalGroup.IsUnipotentOn ((𝓡∂ 3).boundary M) d.rep := fun a γ => by
  obtain ⟨v, hv⟩ := LiftedVertex.exists_stabilizer_eq (hcone := hcone) a γ
  exact ⟨_, fun z hz => d.conj_mem_unipotentSubgroup (QuotientGroup.out_eq' _).symm (hv.ge hz)⟩

end Ptolemy.DecoratedRepresentation
