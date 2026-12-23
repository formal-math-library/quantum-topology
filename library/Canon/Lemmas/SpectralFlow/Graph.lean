/-
Eigenvectors of operators given by their graphs.
-/
import Canon.Lemmas.SpectralFlow.CompactResolvent.Flow

/-!
# Eigenvectors of operators given by their graphs

## Main results

* `SpectralFlow.eigenspace_span_eq_map`: the eigenvectors of an operator given by its graph.
* `SpectralFlow.smul_eq_or_of_mem_eigenspace`: the value of such an operator at an eigenvector.
-/

open Module

namespace SpectralFlow

variable {E V : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup V] [Module ℝ V]

/-- **The eigenvectors of an operator given by its graph** are the images of those of an operator
which an injective map carries to it. -/
theorem eigenspace_span_eq_map {f : E →ₗ[ℝ] V} (hf : Function.Injective f) (D : End ℝ E)
    {G : Set (V × V)} (hG : G = Set.range fun v => (f v, f (D v))) (μ : ℝ) :
    eigenspace (Submodule.span ℝ G).toLinearPMap μ = (eigenspace (D.toPMap ⊤) μ).map f := by
  have h1 : G = LinearMap.range (f.prod (f ∘ₗ D)) := hG
  have h2 : LinearMap.ker (f ∘ₗ D - μ • f) = eigenspace (D.toPMap ⊤) μ := by
    ext v
    rw [mem_eigenspace, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, LinearMap.smul_apply,
      ← map_smul, LinearMap.comp_apply, hf.eq_iff]
    exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  rw [h1, Submodule.span_eq, eigenspace_range_prod f _ hf, h2]

/-- The value of an operator given by its graph at an eigenvector is the multiple of the
eigenvector, unless the graph is that of no operator. -/
theorem smul_eq_or_of_mem_eigenspace {G : Submodule ℝ (V × V)} {x y : V} (hxy : (x, y) ∈ G) {μ : ℝ}
    (h : x ∈ eigenspace G.toLinearPMap μ) : μ • x = y ∨ μ • x = 0 := by
  obtain ⟨hx, h⟩ := mem_eigenspace.1 h
  rw [← h]
  by_cases hg : ∀ p ∈ G, p.1 = 0 → p.2 = 0
  · exact .inl (sub_eq_zero.1 (hg _ (G.sub_mem (G.mem_graph_toLinearPMap hg ⟨x, hx⟩) hxy)
      (sub_self x)))
  · have h0 (v : G.toLinearPMap.domain) : G.toLinearPMap v = 0 :=
      LinearMap.congr_fun (dif_neg hg) v
    exact .inr (h0 _)

end SpectralFlow
