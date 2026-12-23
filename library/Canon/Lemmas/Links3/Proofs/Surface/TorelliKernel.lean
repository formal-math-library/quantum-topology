import Canon.Lemmas.Links3.Proofs.StableMappingClass.WordTorelli
import Canon.Lemmas.StableMappingClass.Assembly.Proofs.BoundaryCircle
import Canon.Lemmas.StableMappingClass.Bridge.Proofs.BoundaryMarking
import Canon.Lemmas.StableMappingClass.TorelliAbelianisation.Additivity

/-!
# The Torelli group inside the stabiliser of the surface word

The computation of the abelianised Torelli group works in the group of the automorphisms of the free
group on `a i`, `b i` that fix the product of the commutators `[a i, b i]`, and with the subgroup
`StableMappingClass.Torelli.kernel` of those that act trivially on the exponents.  For a surface of
genus `g` with one boundary circle the fundamental group at a boundary point is that free group, and
the action of the mapping classes on it takes the Torelli group `Surface.torelli` to this subgroup.

## Main results

* `Published3.Links.TorelliKernel.mem_torelli_iff`: for every genus.
* `Published3.Links.TorelliKernel.exists_mulEquiv_map_torelli`: for `g ≥ 2` the action is an
  isomorphism, and the two groups correspond under it.
-/

open StableMappingClass
open scoped Manifold ContDiff
open Surface.Johnson (wordStabilizer)

noncomputable section

namespace Published3.Links.TorelliKernel

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {g : ℕ} {x₀ : S}

/-- A mapping class is in the Torelli group exactly when its action on the fundamental group, read
in a marking, is in the kernel. -/
theorem mem_torelli_iff [PathConnectedSpace S] (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S)
    (μ : FundamentalGroup S x₀ ≃* FreeGroup (Fin g ⊕ Fin g))
    (hz : ∀ φ : Surface.Mod o (∅ : Set S), markedAction hx₀ μ φ ∈ wordStabilizer g)
    (φ : Surface.Mod o (∅ : Set S)) :
    φ ∈ Surface.torelli o ∅ ↔
      (⟨markedAction hx₀ μ φ, hz φ⟩ : wordStabilizer g) ∈ Torelli.kernel g := by
  rw [WordTorelli.torelli_empty, Johnson.mem_torelliGroup_iff hx₀ hz, Torelli.mem_kernel_iff]

variable (o) in
/-- **The Torelli group of a surface with one boundary circle.**  For `g ≥ 2` the action on the
fundamental group, read in a marking, is an isomorphism of the mapping class group with the
stabiliser of the surface word, and it takes the Torelli group to the kernel. -/
theorem exists_mulEquiv_map_torelli (hS : Surface.IsOfType S g 1 0) (hg : 2 ≤ g) :
    ∃ (x₀ : S) (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S)
      (μ : FundamentalGroup S x₀ ≃* FreeGroup (Fin g ⊕ Fin g))
      (e : Surface.Mod o (∅ : Set S) ≃* wordStabilizer g),
      (∀ φ, (e φ).1 = markedAction hx₀ μ φ) ∧
        (Surface.torelli o ∅).map e.toMonoidHom = Torelli.kernel g := by
  have := hS.pathConnectedSpace
  obtain ⟨c, hci, hcr⟩ := Assembly.exists_boundaryCircle_of_isOfType o hS
  have hx₀ : c 1 ∈ (𝓡∂ 2).boundary S := hcr ▸ Set.mem_range_self 1
  obtain ⟨μ, hμ⟩ := exists_marking_circleClass hS c hci fun z => hcr ▸ Set.mem_range_self z
  obtain ⟨e, he⟩ := exists_modEquiv (o := o) hS hg hx₀ μ c rfl hci hcr (ε := 1)
    (by rw [Units.val_one, zpow_one]; exact hμ)
  have hz : ∀ φ : Surface.Mod o (∅ : Set S), markedAction hx₀ μ φ ∈ wordStabilizer g :=
    fun φ => he φ ▸ (e φ).2
  refine ⟨c 1, hx₀, μ, e, he, Subgroup.ext fun α => ?_⟩
  obtain ⟨φ, rfl⟩ := e.surjective α
  have h : (⟨markedAction hx₀ μ φ, hz φ⟩ : wordStabilizer g) = e φ := Subtype.ext (he φ).symm
  rw [← h, ← mem_torelli_iff hx₀ μ hz, h]
  exact Subgroup.mem_map_iff_mem e.injective

end Published3.Links.TorelliKernel
