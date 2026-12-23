/-
The image of a framed link under a diffeomorphism which keeps every closed curve in its free
homotopy class has the same class among the tangles with ends.
-/
import Canon.Lemmas.QuantumTrace.Reindex.SkeinTrivial
import Canon.Lemmas.Skein.MullerEmbedding

/-!
# Framed links and diffeomorphisms homotopic to the identity, on surfaces with boundary

Let `φ` be an orientation-preserving diffeomorphism of an oriented surface `S`, with or without
boundary, which carries every smooth closed curve to a freely homotopic curve.  It acts as the
identity on the Kauffman bracket skein algebra of the thickened surface
(`Skein.SkeinModule.map_prodMap_id_eq_id_of_loopHomotopic`).  For every end locus `X` and every
type of labels, the framed links of `S × ℝ` are tangles without ends, and their classes are the
image of the skein algebra under the bridge map (`Skein.exists_algHom_skeinModule_tangleSkein`).
Hence a framed link and its image under `(x, t) ↦ (φ x, t)` have the same class in the skein
module of tangles with ends in `X`.

## Main statements

* `Skein.TangleSkein.mk_ofLink_map_prodMap_id_of_loopHomotopic`: the tangle of the image of a
  framed link has the class of the tangle of the link.
* `Skein.TangleSkein.mk_eq_mk_ofLink_of_image_of_loopHomotopic`: the same for any tangle without
  ends whose points are the image of the link.
* `Skein.TangleSkein.mk_mapEmbedding_ofLink_of_loopHomotopic`: the same for the image of the
  tangle of the link under an embedding of marked surfaces with a smooth inverse.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

open Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S]

/-- **The image of a framed link under a diffeomorphism which keeps closed curves in their free
homotopy classes has the same class among the tangles.**  Let `φ` be an orientation-preserving
diffeomorphism of an oriented surface, with or without boundary, which carries every smooth
closed curve of period `1` to a freely homotopic curve.  Then for every end locus `X` and every
type `L` of labels, the tangle of a framed link `K` of the thickened surface and the tangle of
the image of `K` under `(x, t) ↦ (φ x, t)` have the same class in the skein module of tangles
with ends in `X` labelled by `L`. -/
theorem TangleSkein.mk_ofLink_map_prodMap_id_of_loopHomotopic (X : Set S) (L : Type*)
    (o : Manifold.Orientation (𝓡∂ 2) S) (R : Type*) [CommRing R] (A : Rˣ)
    (φ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S) (ho : o.Preserves o φ)
    (hφ : ∀ γ : ℝ → S, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ → Function.Periodic γ 1 →
      LoopHomotopic γ (φ ∘ γ))
    (K : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) :
    TangleSkein.mk o X L R A (RibbonCurl.ofLink X L (K.map (Prod.map φ id))) =
      TangleSkein.mk o X L R A (RibbonCurl.ofLink X L K) := by
  obtain ⟨B, hB⟩ := exists_algHom_skeinModule_tangleSkein X L
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) o R A
  rw [← hB, ← hB, ← SkeinModule.map_prodMap_id_mk φ.contMDiff φ.injective ho,
    SkeinModule.map_prodMap_id_eq_id_of_loopHomotopic o R A φ ho hφ, LinearMap.id_apply]

/-- Relational form of `Skein.TangleSkein.mk_ofLink_map_prodMap_id_of_loopHomotopic`: a tangle
without ends whose points are the image of a framed link `K` under `(x, t) ↦ (φ x, t)` has the
class of the tangle of `K`. -/
theorem TangleSkein.mk_eq_mk_ofLink_of_image_of_loopHomotopic {X : Set S} {L : Type*}
    (o : Manifold.Orientation (𝓡∂ 2) S) (R : Type*) [CommRing R] (A : Rˣ)
    (φ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S) (ho : o.Preserves o φ)
    (hφ : ∀ γ : ℝ → S, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ → Function.Periodic γ 1 →
      LoopHomotopic γ (φ ∘ γ))
    (K : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) {K' : StatedTangle (𝓡∂ 2) X L}
    (hK : K'.1.1 = Prod.map φ id '' (K : Set (S × ℝ))) (he : K'.1.2 = fun _ => ∅) :
    TangleSkein.mk o X L R A K' = TangleSkein.mk o X L R A (RibbonCurl.ofLink X L K) := by
  have hK' : K' = RibbonCurl.ofLink X L (K.map (Prod.map φ id)) :=
    Subtype.ext (Prod.ext
      (hK.trans (FramedLink.coe_map_prodMap_id φ.contMDiff φ.injective ho K).symm) he)
  rw [hK', TangleSkein.mk_ofLink_map_prodMap_id_of_loopHomotopic X L o R A φ ho hφ K]

/-- **The image of the tangle of a framed link under an embedding homotopic to the identity on
closed curves has the same class.**  Let `j` be an embedding of the marked surface `(S, X)` into
itself with a smooth inverse `k`, which carries every smooth closed curve of period `1` to a
freely homotopic curve.  Then the image under `j` of the tangle of a framed link `K` has the
class of the tangle of `K` in the skein module of tangles with ends in `X`. -/
theorem TangleSkein.mk_mapEmbedding_ofLink_of_loopHomotopic {X : Set S} {L : Type*}
    {o : Manifold.Orientation (𝓡∂ 2) S} (R : Type*) [CommRing R] (A : Rˣ) {j k : S → S}
    (h1 : ∀ x, k (j x) = x) (h2 : ∀ y, j (k y) = y) (hk : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ k)
    (h : IsMarkedEmbedding o o X X j)
    (hj : ∀ γ : ℝ → S, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ → Function.Periodic γ 1 →
      LoopHomotopic γ (j ∘ γ))
    (K : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) :
    TangleSkein.mk o X L R A ((RibbonCurl.ofLink X L K).mapEmbedding h) =
      TangleSkein.mk o X L R A (RibbonCurl.ofLink X L K) :=
  TangleSkein.mk_eq_mk_ofLink_of_image_of_loopHomotopic o R A
    ⟨⟨j, k, h1, h2⟩, h.contMDiff, hk⟩ h.preserves hj K rfl
    (funext fun _ => image_empty _)

end Skein
