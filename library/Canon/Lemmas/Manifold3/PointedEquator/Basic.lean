/-
First lemmas: a pointed Heegaard diagram of genus zero with two basepoints.
-/
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Manifold3.PointedHeegaardDiagram

/-!
# A pointed Heegaard diagram of genus zero with two basepoints: first lemmas

## Main results

* `Manifold3.IsCrossingChart.exists_image`: crossing charts are carried along embeddings.
-/

open Set Topology Metric Complex HeegaardFloer
open scoped RealInnerProductSpace

namespace Manifold3

/-! ### Embeddings -/

section Embedding

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] {f : X → M}

/-- Crossing charts are carried along embeddings. -/
theorem IsCrossingChart.exists_image (hf : IsEmbedding f) {S A B : Set X} {p : X}
    {c : OpenPartialHomeomorph S ℂ} (hc : IsCrossingChart S A B p c) :
    ∃ c' : OpenPartialHomeomorph (f '' S) ℂ,
      IsCrossingChart (f '' S) (f '' A) (f '' B) (f p) c' := by
  refine ⟨(hf.homeomorphImage S).symm.transOpenPartialHomeomorph c, hc.1, ?_, fun z hz => ?_⟩
  · change f (c.symm 0 : X) = f p
    rw [hc.2.1]
  · have h := hc.2.2 z hz
    change (f (c.symm z : X) ∈ f '' A ↔ z.im = 0) ∧ (f (c.symm z : X) ∈ f '' B ↔ z.re = 0)
    rw [hf.injective.mem_set_image, hf.injective.mem_set_image]
    exact h

end Embedding

end Manifold3
