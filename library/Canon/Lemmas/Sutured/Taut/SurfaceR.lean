/-
The surface `R(γ)` of a sutured manifold.
-/
import Canon.Lemmas.Checks.Sutured.CurveSides.Component

/-!
# The surface `R(γ)`

The part `R(γ)` of the boundary of a sutured manifold is a compact topological surface, whose
boundary is its intersection with the annuli.

## Main results

* `Sutured.SuturedManifold.isTopologicalManifold_surfaceR`
* `Sutured.SuturedManifold.mem_boundary_surfaceR_iff`
-/

open scoped Manifold ContDiff
open Set TopManifold Topology

namespace Sutured.SuturedManifold

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  (γ : SuturedManifold o)

/-- `R(γ)` is closed. -/
theorem isClosed_surfaceR : IsClosed γ.surfaceR := γ.isClosed_rPlus.union γ.isClosed_rMinus

/-- Every point of `R(γ)` lies in a side of the sutures that is open in `R(γ)`. -/
theorem exists_isSide_isOpenEmbedding (x : γ.surfaceR) :
    ∃ (σ : ℝ) (P : Set M) (_ : γ.IsSide σ P) (h : P ⊆ γ.surfaceR), (x : M) ∈ P ∧
      IsOpenEmbedding (inclusion h) := by
  have key : ∀ {P Q : Set M} (h : P ⊆ γ.surfaceR), P ∪ Q = γ.surfaceR → Disjoint P Q →
      IsClosed Q → IsOpenEmbedding (inclusion h) := fun {P Q} h hPQ hd hQ => by
    refine ⟨IsEmbedding.inclusion h, ?_⟩
    have h1 : range (inclusion h) = (Subtype.val ⁻¹' Q)ᶜ := by
      rw [range_inclusion]
      ext y
      refine ⟨fun hy hyQ => disjoint_left.1 hd hy hyQ, fun hy => ?_⟩
      exact ((hPQ.superset y.2 : (y : M) ∈ P ∪ Q)).resolve_right hy
    rw [h1]
    exact (hQ.preimage continuous_subtype_val).isOpen_compl
  obtain hx | hx := x.2
  · exact ⟨1, _, γ.isSide_rPlus, subset_union_left, hx,
      key _ rfl γ.disjoint_rPlus_rMinus γ.isClosed_rMinus⟩
  · exact ⟨-1, _, γ.isSide_rMinus, subset_union_right, hx,
      key _ (union_comm _ _) γ.disjoint_rPlus_rMinus.symm γ.isClosed_rPlus⟩

/-- `R(γ)` is a topological surface. -/
theorem isTopologicalManifold_surfaceR : IsTopologicalManifold 2 γ.surfaceR := by
  have : CompactSpace γ.surfaceR := isCompact_iff_compactSpace.1 γ.isClosed_surfaceR.isCompact
  refine isTopologicalManifold_of_compactSpace fun x => ?_
  obtain ⟨σ, P, hP, h, hx, hi⟩ := γ.exists_isSide_isOpenEmbedding x
  have : Nonempty P := ⟨⟨x, hx⟩⟩
  obtain ⟨ψ, hψ⟩ := (Checks.CurveSides.isTopologicalManifold_side hP).exists_halfSpace_chart ⟨x, hx⟩
  refine ⟨(hi.toOpenPartialHomeomorph _).symm.trans ψ, ?_⟩
  rw [OpenPartialHomeomorph.trans_source]
  have h1 : x = inclusion h ⟨x, hx⟩ := rfl
  refine ⟨by simpa using hx, ?_⟩
  rw [mem_preimage, h1, hi.toOpenPartialHomeomorph_left_inv]
  exact hψ

/-- The boundary of `R(γ)` is its intersection with the annuli. -/
theorem mem_boundary_surfaceR_iff (x : γ.surfaceR) :
    x ∈ boundary 2 γ.surfaceR ↔ (x : M) ∈ γ.annuli := by
  obtain ⟨σ, P, hP, h, hx, hi⟩ := γ.exists_isSide_isOpenEmbedding x
  exact (mem_boundary_iff_of_isOpenEmbedding hi ⟨x, hx⟩).trans
    (Checks.CurveSides.mem_boundary_side_iff hP ⟨x, hx⟩)

end Sutured.SuturedManifold
