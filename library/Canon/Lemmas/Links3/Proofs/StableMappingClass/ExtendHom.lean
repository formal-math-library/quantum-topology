/-
Extending diffeomorphisms by the identity and the homomorphism of mapping class groups.
-/
import Canon.Lemmas.StableMappingClass.Gluing.InducedHom

/-!
# Extension by the identity

Let `e : S → X` be an orientation-preserving smooth closed embedding of surfaces, `S` compact.  A
diffeomorphism of `S` that is the identity near the boundary extends by the identity to `X`.  The
homomorphism of mapping class groups induced by `e` is the one that sends the class of such a
diffeomorphism to the class of its extension.

## Main results

* `Published3.Links.ExtendHom.isExtensionHom_iff_mk`: the induced homomorphism by extensions.
-/

open Set
open scoped Manifold ContDiff
open Surface (Mod)
open StableMappingClass (IsExtensionHom nearFixing nearFixing_le extendHom
  bijective_mfderiv_of_preserves exists_mem_nearFixing_mk_eq existsUnique_isExtensionHom)

namespace Published3.Links.ExtendHom

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S} {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H} {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace H X] [IsManifold I ∞ X] {o' : Manifold.Orientation I X} {e : S → X}

/-- **The induced homomorphism.**  A homomorphism of mapping class groups is induced by the
inclusion `e` exactly when it sends the class of every diffeomorphism that is the identity near
the boundary to the class of its extension by the identity. -/
theorem isExtensionHom_iff_mk (he : Topology.IsClosedEmbedding e) (hes : ContMDiff (𝓡∂ 2) I ∞ e)
    (heo : o.Preserves o' e) (φ : Mod o (∅ : Set S) →* Mod o' (∅ : Set X)) :
    IsExtensionHom o o' e φ ↔ ∀ f : nearFixing o,
      φ (QuotientGroup.mk ⟨f, nearFixing_le f.2⟩) = QuotientGroup.mk
        (extendHom hes he.injective (bijective_mfderiv_of_preserves heo) heo f) := by
  refine ⟨fun h => h.apply_mk hes he.injective heo, fun h => ?_⟩
  obtain ⟨ψ, hψ, -⟩ := existsUnique_isExtensionHom he hes heo
  convert hψ
  refine MonoidHom.ext fun x => ?_
  obtain ⟨f, rfl⟩ := exists_mem_nearFixing_mk_eq x
  exact (h f).trans (hψ.apply_mk hes he.injective heo f).symm

end Published3.Links.ExtendHom
