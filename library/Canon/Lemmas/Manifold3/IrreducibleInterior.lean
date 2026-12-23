/-
A 3-manifold with irreducible interior is irreducible.
-/
import Canon.Lemmas.Manifold3.RoundSphere
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.Double
import Canon.Manifold3.Irreducible

/-!
# Irreducibility from the interior

A bicollared sphere in a 3-manifold lies off the boundary, by invariance of domain, so it bounds
a ball when the interior is irreducible.

## Main results

* `Manifold3.isIrreducible_of_compl_boundary`: irreducible interior gives irreducibility.
-/

open Set Metric Topology

namespace Manifold3

/-- **A 3-manifold with boundary is irreducible when its interior is.** -/
theorem isIrreducible_of_compl_boundary {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M]
    (h : IsIrreducible ↥(TopManifold.boundary 3 M)ᶜ) : IsIrreducible M := by
  intro c hc
  let E := EuclideanSpace ℝ (Fin 3)
  have hoff : ∀ p, c p ∉ TopManifold.boundary 3 M := fun p hp => by
    obtain ⟨r, -⟩ := RoundSphere.exists_homeomorph_radial E
    let e : sphere (0 : E) 1 × ℝ → E := fun a => (r a : E)
    have he : IsOpenEmbedding e :=
      (isOpen_compl_singleton.isOpenEmbedding_subtypeVal).comp r.isOpenEmbedding
    have : Nonempty (sphere (0 : E) 1 × ℝ) := ⟨p⟩
    exact TopManifold.notMem_boundary_of_mem_source (he.toOpenPartialHomeomorph e) (mem_univ p)
      ((TopManifold.mem_boundary_iff_of_isOpenEmbedding hc p).1 hp)
  have hopen : IsOpen (TopManifold.boundary 3 M)ᶜ :=
    (TopManifold.isClosed_boundary_of_forall_exists_chart fun x =>
      ⟨chartAt (EuclideanHalfSpace 3) x, mem_chart_source _ x⟩).isOpen_compl
  let c' : sphere (0 : E) 1 × ℝ → ↥(TopManifold.boundary 3 M)ᶜ := fun p => ⟨c p, hoff p⟩
  obtain ⟨f, hf, hfo, hfS⟩ :=
    h c' (IsOpenEmbedding.of_comp c' hopen.isOpenEmbedding_subtypeVal hc)
  refine ⟨Subtype.val ∘ f, IsEmbedding.subtypeVal.comp hf, ?_, ?_⟩
  · rw [image_comp]
    exact hopen.isOpenEmbedding_subtypeVal.isOpenMap _ hfo
  · rw [image_comp, hfS, ← range_comp]
    rfl

end Manifold3
