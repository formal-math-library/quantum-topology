/-
Charts carried forward along open embeddings.
-/
import Canon.Lemmas.TopManifold.Basic

/-!
# Charts along open embeddings

An open embedding `f : Y → X` of a manifold `Y` carries the charts of `Y` to charts of `X`: a
point in the range of `f` lies in the domain of an open partial homeomorphism of `X` to the closed
half-space.  So a second countable Hausdorff space is a manifold as soon as every point lies in
the range of an open embedding of a manifold.

* `TopManifold.IsTopologicalManifold.exists_halfSpace_chart_apply`: the chart around `f y`.
-/

open Set Topology

namespace TopManifold

variable {n : ℕ} [NeZero n] {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The image of a point of a manifold `Y` under an open embedding `f : Y → X` lies in the domain
of an open partial homeomorphism of `X` to the closed half-space. -/
theorem IsTopologicalManifold.exists_halfSpace_chart_apply (h : IsTopologicalManifold n Y)
    {f : Y → X} (hf : IsOpenEmbedding f) (y : Y) :
    ∃ Φ : OpenPartialHomeomorph X (EuclideanHalfSpace n), f y ∈ Φ.source := by
  have : Nonempty Y := ⟨y⟩
  obtain ⟨Φ, hΦ⟩ := h.exists_halfSpace_chart y
  refine ⟨(hf.toOpenPartialHomeomorph f).symm.trans Φ, ?_⟩
  rw [OpenPartialHomeomorph.trans_source]
  refine ⟨by simp, ?_⟩
  rw [mem_preimage, hf.toOpenPartialHomeomorph_left_inv]
  exact hΦ

end TopManifold
