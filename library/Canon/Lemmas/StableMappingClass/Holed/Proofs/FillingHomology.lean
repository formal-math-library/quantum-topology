/-
Filling a hole on the homology of mapping class groups.
-/
import Canon.Lemmas.StableMappingClass.Assembly.Transfer
import Canon.Lemmas.StableMappingClass.Closing.FaceIso
import Canon.Lemmas.StableMappingClass.Gluing.Composite
import Canon.Lemmas.StableMappingClass.Holed.Proofs.Iso
import Canon.Lemmas.StableMappingClass.Tower.Exactness

/-!
# Filling a hole in the stable range

Through markings filling a hole is the map of the models that omits the last hole, so it is a
bijection on integral homology in the stable range.  Along an embedding into the interior, the
composite of the induced homomorphism with filling is induced by the composite embedding.

## Main results

* `StableMappingClass.HoledMarking.bijective_trivialMap_fill`: the bijection.
* `StableMappingClass.DiscFilling.isExtensionHom_fill_comp`: the composite.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass

open CategoryTheory GroupStability

/-- Isomorphisms carry a bijection on integral homology to a bijection. -/
theorem bijective_trivialMap_of_intertwine {L G L' G' : Type} [Group L] [Group G] [Group L']
    [Group G'] (φ : L →* G) (ψ : L' →* G') (E : L ≃* L') (E' : G ≃* G')
    (hcomm : ∀ x, E' (φ x) = ψ (E x)) {i : ℕ} (hψ : Bijective (trivialMap ψ i)) :
    Bijective (trivialMap φ i) := by
  rw [← ConcreteCategory.isIso_iff_bijective]
  have h := Assembly.isIso_map_of_intertwine φ ψ E E' hcomm i hψ
  rwa [show groupHomology.map (A := Rep.trivial ℤ L ℤ) (B := Rep.trivial ℤ G ℤ) φ (𝟙 _) i =
    trivialMap φ i from groupHomology.map_congr rfl rfl i] at h

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}
  {S' : Type} [TopologicalSpace S'] [ChartedSpace (EuclideanHalfSpace 2) S']
  [IsManifold (𝓡∂ 2) ∞ S'] {o' : Manifold.Orientation (𝓡∂ 2) S'}
  {Φ : DiscFilling o o'} [T2Space S] [CompactSpace S] [T2Space S']

/-- **Filling a hole is a bijection on integral homology in the stable range.** -/
theorem HoledMarking.bijective_trivialMap_fill {h q i : ℕ}
    {M : HoledMarking (𝓡∂ 2) S h (q + 1)}
    (hlast : Φ.map '' range (M.circle (Fin.last (q + 1))) = Φ.disc '' sphere 0 1)
    (hS : Surface.IsOfType S h (q + 2) 0) (hS' : Surface.IsOfType S' h (q + 1) 0)
    (hbd : (𝓡∂ 2).boundary S' =
      Φ.map '' ((𝓡∂ 2).boundary S \ range (M.circle (Fin.last (q + 1)))))
    (hi : 3 * i + 3 ≤ h) : Bijective (trivialMap Φ.fill i) :=
  bijective_trivialMap_of_intertwine _ (Closing.discMap h (Closing.fillMap q))
    (M.actionEquiv (by omega) hS)
    ((fillMarking hlast hS hS' hbd).actionEquiv (by omega) hS')
    (fun φ => action_fill hlast hS hS' hbd φ)
    (Closing.bijective_discMap_skip Tower.isExactInRange hi (Fin.last (q + 1)))

/-- **Filling after extending along an interior embedding** is extending along the composite. -/
theorem DiscFilling.isExtensionHom_fill_comp {S₀ : Type} [TopologicalSpace S₀]
    [ChartedSpace (EuclideanHalfSpace 2) S₀] [IsManifold (𝓡∂ 2) ∞ S₀]
    [CompactSpace S₀] [T2Space S₀]
    {o₀ : Manifold.Orientation (𝓡∂ 2) S₀} {A : S₀ → S}
    (hcl : IsClosedEmbedding A) (hes : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ A) (heo : o₀.Preserves o A)
    (hd : Disjoint (range A) ((𝓡∂ 2).boundary S))
    {φ : Surface.Mod o₀ (∅ : Set S₀) →* Surface.Mod o (∅ : Set S)}
    (hφ : IsExtensionHom o₀ o A φ) : IsExtensionHom o₀ o' (Φ.map ∘ A) (Φ.fill.comp φ) := by
  have hes' := Φ.contMDiff_map.comp hes
  have hinj := Φ.injective_map.comp hcl.injective
  have heo' : o₀.Preserves o' (Φ.map ∘ A) := fun x =>
    (Φ.preserves (A x)).comp (heo x) ((Φ.contMDiff_map _).mdifferentiableAt (by simp))
      ((hes _).mdifferentiableAt (by simp))
  obtain ⟨ψ, hψ, -⟩ := existsUnique_isExtensionHom (o := o₀) (o' := o')
    (Φ.isClosedEmbedding_map.comp hcl) hes' heo'
  suffices h : Φ.fill.comp φ = ψ from h ▸ hψ
  refine MonoidHom.ext fun x => ?_
  obtain ⟨k, rfl⟩ := DiscFilling.classHom_surjective o₀ x
  set F := extendHom hes hcl.injective (bijective_mfderiv_of_preserves heo) heo k
  have hF : (F : S ≃ₜ S) ∈ nearFixing o := ⟨F.2, fun b hb => by
    filter_upwards [hcl.isClosed_range.isOpen_compl.mem_nhds
      (fun h => disjoint_left.1 hd h hb)] with y hy
    exact extendMap_of_notMem A _ hy⟩
  show Φ.fill (φ (QuotientGroup.mk ⟨k, nearFixing_le k.2⟩)) =
    ψ (QuotientGroup.mk ⟨k, nearFixing_le k.2⟩)
  rw [hφ.apply_mk hes hcl.injective heo k, hψ.apply_mk hes' hinj heo' k]
  refine (Φ.fill_mk ⟨_, hF⟩).trans (congrArg QuotientGroup.mk (Subtype.ext
    (Homeomorph.ext fun y => ?_)))
  exact extendMap_comp hcl.injective Φ.injective_map (k : S₀ ≃ₜ S₀) y

end StableMappingClass
