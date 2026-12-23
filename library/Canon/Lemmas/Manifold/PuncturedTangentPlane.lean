import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Punctured tangent planes of a vector space

A real normed space `E` is a manifold over itself, and its tangent space at each point is `E`.
When the dimension of `E` is greater than one, the nonzero tangent vectors at a point form a
connected subset of the space of all nonzero tangent vectors.
-/

open scoped Manifold

/-- In a real normed space of dimension greater than one, viewed as a manifold over itself, the
nonzero tangent vectors at a point `x` form a connected subset of the space of nonzero tangent
vectors. -/
theorem Manifold.isConnected_setOf_proj_eq_of_one_lt_rank {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (h : 1 < Module.rank ℝ E) (x : E) :
    IsConnected {v : {v : TangentBundle 𝓘(ℝ, E) E // v.2 ≠ 0} | v.1.proj = x} := by
  have : ConnectedSpace {w : E // w ≠ 0} :=
    Subtype.connectedSpace (isConnected_compl_singleton_of_one_lt_rank h (0 : E))
  have h1 : {v : {v : TangentBundle 𝓘(ℝ, E) E // v.2 ≠ 0} | v.1.proj = x} =
      Set.range fun w : {w : E // w ≠ 0} =>
        (⟨(⟨x, (w : E)⟩ : TangentBundle 𝓘(ℝ, E) E), w.2⟩ :
          {v : TangentBundle 𝓘(ℝ, E) E // v.2 ≠ 0}) := by
    ext ⟨⟨y, w⟩, hw⟩
    constructor
    · rintro rfl
      exact ⟨⟨w, hw⟩, rfl⟩
    · rintro ⟨w', hw'⟩
      exact (congrArg (fun v : {v : TangentBundle 𝓘(ℝ, E) E // v.2 ≠ 0} => v.1.proj) hw').symm
  rw [h1]
  refine isConnected_range (Continuous.subtype_mk ?_ _)
  exact (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E)).symm.continuous.comp
    (continuous_const.prodMk continuous_subtype_val)
