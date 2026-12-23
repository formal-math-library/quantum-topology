import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FillingUnique
import Canon.Other.Proofs.Lemmas.Topology.FibreHomeomorph

/-!
# Fillings of images with the same fibres

Two spaces which are fillings, along the same slopes, of images of one compact set under maps
with the same fibres are homeomorphic by a map which carries the one image to the other.

## Main results

* `Canon.IsDehnFillingBy.comp_homeomorph`: a filling seen from a homeomorphic space;
* `Canon.exists_homeomorph_of_fillings_of_fibres`.
-/

noncomputable section

open Set Topology

namespace Canon

/-- A filling of a space is a filling of every space homeomorphic to it. -/
theorem IsDehnFillingBy.comp_homeomorph {ι M M' N : Type*} [Finite ι] [TopologicalSpace M]
    [TopologicalSpace M'] [TopologicalSpace N] {e : ι → Torus → M} {s : ι → Slope} {j : M → N}
    {h : ι → SolidTorus → N} (hf : IsDehnFillingBy e s j h) (φ : M ≃ₜ M') :
    IsDehnFillingBy (fun i => φ ∘ e i) s (j ∘ φ.symm) h where
  isEmbedding i := φ.isEmbedding.comp (hf.isEmbedding i)
  isClosedEmbedding := hf.isClosedEmbedding.comp φ.symm.isClosedEmbedding
  isClosedEmbedding_solidTorus := hf.isClosedEmbedding_solidTorus
  disjoint := hf.disjoint
  union_eq_univ := by rw [φ.symm.surjective.range_comp]; exact hf.union_eq_univ
  inter_eq i := by rw [φ.symm.surjective.range_comp]; exact hf.inter_eq i
  image_torus i := by
    rw [← range_comp, ← hf.image_torus i, ← range_comp]
    exact congrArg range (funext fun t => congrArg j (φ.symm_apply_apply _))
  meridian_slope i := by
    convert hf.meridian_slope i using 3
    exact funext fun t => congrArg j (φ.symm_apply_apply _)

variable {ι A N M : Type*} [Finite ι] [TopologicalSpace A] [TopologicalSpace N]
  [TopologicalSpace M] [T2Space N] [T2Space M] {K : Set A} {f : A → N} {g : A → M}

/-- Fillings along the same slopes of the images of a compact set under two maps with the same
fibres are homeomorphic by a map that carries the one map to the other. -/
theorem exists_homeomorph_of_fillings_of_fibres (hK : IsCompact K) (hf : ContinuousOn f K)
    (hg : ContinuousOn g K) (hfib : ∀ x ∈ K, ∀ y ∈ K, f x = f y ↔ g x = g y)
    {e : ι → Torus → A} (he : ∀ i t, e i t ∈ K) {s : ι → Slope} {F : ι → SolidTorus → N}
    {G : ι → SolidTorus → M}
    (hF : IsDehnFillingBy
      (fun i t => (⟨f (e i t), mem_image_of_mem f (he i t)⟩ : f '' K)) s Subtype.val F)
    (hG : IsDehnFillingBy
      (fun i t => (⟨g (e i t), mem_image_of_mem g (he i t)⟩ : g '' K)) s Subtype.val G) :
    ∃ Φ : N ≃ₜ M, ∀ x ∈ K, Φ (f x) = g x := by
  obtain ⟨φ, hφ⟩ := exists_homeomorph_image_of_fibres hK hf hg hfib
  have he' : (fun i => φ ∘ fun t => (⟨f (e i t), mem_image_of_mem f (he i t)⟩ : f '' K)) =
      fun i t => (⟨g (e i t), mem_image_of_mem g (he i t)⟩ : g '' K) :=
    funext fun i => funext fun t => Subtype.ext (hφ _ (he i t))
  obtain ⟨Φ, hΦ⟩ := (he' ▸ hF.comp_homeomorph φ).exists_homeomorph hG
  refine ⟨Φ, fun x hx => ?_⟩
  have := hΦ (φ ⟨f x, mem_image_of_mem f hx⟩)
  rw [Function.comp_apply, φ.symm_apply_apply] at this
  exact this.trans (hφ x hx)

end Canon

end
