/-
The gluing map of a Heegaard splitting.
-/
import Canon.Lemmas.Manifold3.HeegaardEmbedding
import Canon.Lemmas.Manifold3.HeegaardGluing

/-!
# The gluing map of a Heegaard splitting

The embeddings `fstEmbedding` and `sndEmbedding` of the standard handlebody onto the two pieces
of a Heegaard splitting differ on the boundary surface by a homeomorphism, the gluing map.

## Main definitions

* `Manifold3.IsHeegaardSplitting.gluingMap`: the gluing map of the two embeddings.
-/

noncomputable section

namespace Manifold3.IsHeegaardSplitting

variable {M : Type*} [TopologicalSpace M] [T2Space M] {g : ℕ} {H₁ H₂ : Set M}
  (h : IsHeegaardSplitting g H₁ H₂)

/-- The gluing map of a Heegaard splitting: the homeomorphism of the boundary surface of the
standard handlebody which carries `fstEmbedding` to `sndEmbedding`. -/
def gluingMap : {x : handlebody g // (x : ℂ × ℝ) ∈ frontier (handlebody g)} ≃ₜ
    {x : handlebody g // (x : ℂ × ℝ) ∈ frontier (handlebody g)} :=
  Classical.choose (exists_gluing_homeomorph h.isEmbedding_fstEmbedding
    h.isEmbedding_sndEmbedding h.fstEmbedding_mem_range_iff h.sndEmbedding_mem_range_iff)

/-- The second embedding after the gluing map is the first embedding on the boundary surface. -/
theorem sndEmbedding_gluingMap
    (x : {x : handlebody g // (x : ℂ × ℝ) ∈ frontier (handlebody g)}) :
    h.sndEmbedding (h.gluingMap x) = h.fstEmbedding x :=
  Classical.choose_spec (exists_gluing_homeomorph h.isEmbedding_fstEmbedding
    h.isEmbedding_sndEmbedding h.fstEmbedding_mem_range_iff h.sndEmbedding_mem_range_iff) x

end Manifold3.IsHeegaardSplitting
