/-
Heegaard splittings of the 3-sphere from two pieces and a two-sided collar.
-/
import Canon.WRT.HeegaardSplitting
import Canon.Lemmas.Manifold3.HeegaardGluingMap

/-!
# Splittings from two pieces

Two open subsets of the 3-sphere whose complements form a Heegaard splitting, with a two-sided
collar of the common boundary, give a `WRT.HeegaardSplitting`: the two embeddings and the gluing
map are those of `Manifold3.IsHeegaardSplitting`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace WRT

open Skein

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ}

/-- The Heegaard splitting with the given open sides, orientation and two-sided collar, with
embeddings of the standard handlebody chosen onto the two closed sides. -/
abbrev HeegaardSplitting.ofIsHeegaardSplitting
    (oN : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (L U : TopologicalSpace.Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (b : F × ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (h : Manifold3.IsHeegaardSplitting g (U : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ
      (L : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ)
    (h1 : IsLocalDiffeomorph (J.prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ b) (h2 : Function.Injective b)
    (h3 : (thickenedOrientation oF).Preserves oN b)
    (h4 : b '' (Set.univ ×ˢ {0}) =
      ((L : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ∪ U)ᶜ)
    (h5 : ∀ p t, t < 0 → b (p, t) ∈ L) (h6 : ∀ p t, 0 < t → b (p, t) ∈ U) :
    HeegaardSplitting oF g where
  gluing := h.gluingMap
  fstEmbedding := h.fstEmbedding
  sndEmbedding := h.sndEmbedding
  isEmbedding_fstEmbedding := h.isEmbedding_fstEmbedding
  isEmbedding_sndEmbedding := h.isEmbedding_sndEmbedding
  range_union_range := h.range_union_range
  fstEmbedding_mem_range_iff := h.fstEmbedding_mem_range_iff
  sndEmbedding_mem_range_iff := h.sndEmbedding_mem_range_iff
  sndEmbedding_gluing := h.sndEmbedding_gluingMap
  lower := L
  upper := U
  range_fstEmbedding := h.range_fstEmbedding
  range_sndEmbedding := h.range_sndEmbedding
  orientation := oN
  bicollar := b
  isLocalDiffeomorph := h1
  injective := h2
  preserves := h3
  image_zero := h4
  mem_lower := h5
  mem_upper := h6

end WRT
