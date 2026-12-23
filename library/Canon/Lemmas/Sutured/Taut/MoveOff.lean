/-
Surfaces in a sutured manifold can be moved off `R(γ)`.
-/
import Canon.Lemmas.Sutured.Taut.Squeeze
import Canon.Lemmas.Sutured.Taut.SurfaceClass
import Canon.Lemmas.TopManifold.FlatChart
import Canon.Lemmas.TopManifold.SubmanifoldBoundary

/-!
# Moving surfaces off `R(γ)`

A surface properly embedded in a sutured manifold `(M, γ)`, with boundary in `γ`, is moved off
`R(γ)` by an isotopy that keeps its class in `H₂(M, γ; ℤ)`.

## Main results

* `Sutured.SuturedManifold.exists_disjoint_surfaceR`
-/

open scoped Manifold ContDiff
open AlgebraicTopology Set TopManifold unitInterval

noncomputable section

namespace Sutured.SuturedManifold

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}
  {s : relativeHomology ℤ (univ : Set M) (γ.annuli ∪ γ.tori) (subset_univ _) 2}

/-- **A surface with boundary in the annuli and tori can be moved off `R(γ)`**, without changing
its class. -/
theorem exists_disjoint_surfaceR {S : Set M} (hSp : IsProperSubmanifold 3 2 S)
    (h : IsClassOfSurface S s) :
    ∃ T : Set M, IsProperSubmanifold 3 2 T ∧ IsClassOfSurface T s ∧ Disjoint T γ.surfaceR ∧
      Nonempty (S ≃ₜ T) := by
  obtain ⟨F, hF, hF0, hFN, hF1⟩ := γ.exists_isotopy_squeezing
  have hB : IsClosed (boundary 2 ↥S) := by
    rw [hSp.boundary_subtype, boundary_eq_modelBoundary]
    exact ((𝓡∂ 3).isClosed_boundary (M := M) (n := ∞) (by simp)).preimage continuous_subtype_val
  refine ⟨F 1 '' S, hSp.image_homeomorph (F 1), h.of_homotopy hB ((F 1).image S)
    ⟨fun p => F p.2 p.1, hF.comp (continuous_snd.prodMk
      (continuous_subtype_val.comp continuous_fst))⟩ (fun x => hF0 x) (fun _ => rfl)
    fun x hx t => hFN t (h.choose hx), disjoint_left.2 ?_, ⟨(F 1).image S⟩⟩
  rintro _ ⟨x, hx, rfl⟩ hR
  have hxB : x ∈ boundary 3 M := by
    rw [← mem_boundary_iff_of_isOpenEmbedding (F 1).isOpenEmbedding, boundary_eq_modelBoundary]
    exact γ.boundary_eq.superset (.inl (.inl hR))
  exact hF1 x (h.choose ((hSp.mem_boundary_subtype_iff ⟨x, hx⟩).2 hxB)) hR

end Sutured.SuturedManifold
