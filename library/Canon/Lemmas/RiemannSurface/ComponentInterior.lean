/-
The interior of a component of a bordered Riemann surface is connected.
-/
import Canon.Lemmas.RiemannSurface.BorderedInterior

/-!
# The interior of a component

In a Riemann surface with boundary the components are open and their interior points form
connected sets.

## Main results

* `BorderedRiemannSurface.isOpen_connectedComponent`.
* `BorderedRiemannSurface.isPreconnected_connectedComponent_inter_interior`.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace BorderedRiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold (𝓡∂ 2) ∞ X]

/-- Every point of a component has a neighbourhood in the component whose interior part is
connected and dense in it. -/
theorem exists_nhds_connected_inter_interior {p q : X} (hp : p ∈ connectedComponent q) :
    ∃ U, IsOpen U ∧ p ∈ U ∧ U ⊆ connectedComponent q ∧ IsPreconnected (U ∩ (𝓡∂ 2).interior X) ∧
      U ⊆ closure (U ∩ (𝓡∂ 2).interior X) := by
  obtain ⟨U, -, hUo, hpU, -, e, he, -, A, hA, hAo, hconv, -, hAU, hcl⟩ :=
    exists_halfDisc (q := p) univ_mem
  have hpre : IsPreconnected (U ∩ (𝓡∂ 2).interior X) := hAU ▸ hconv.isPreconnected.image _
    fun w hw => (continuousAt_insideParam (hA hw).2).continuousWithinAt
  have hUpre : IsPreconnected U := hpre.subset_closure inter_subset_left (hAU ▸ hcl)
  refine ⟨U, hUo, hpU, ?_, hpre, hAU ▸ hcl⟩
  rw [connectedComponent_eq hp]
  exact hUpre.subset_connectedComponent hpU

/-- The components are open. -/
theorem isOpen_connectedComponent (q : X) : IsOpen (connectedComponent q) :=
  isOpen_iff_mem_nhds.2 fun _ hp =>
    let ⟨_, hUo, hpU, hUC, _⟩ := exists_nhds_connected_inter_interior hp
    mem_of_superset (hUo.mem_nhds hpU) hUC

/-- **The interior points of a component form a connected set.** -/
theorem isPreconnected_connectedComponent_inter_interior (q : X) :
    IsPreconnected (connectedComponent q ∩ (𝓡∂ 2).interior X) := by
  intro s t hs ht hcov ⟨a, haK, has⟩ ⟨b, hbK, hbt⟩
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  set K := connectedComponent q ∩ (𝓡∂ 2).interior X
  let P : Set X → Set X := fun r => {p | ∃ U, IsOpen U ∧ p ∈ U ∧ U ⊆ connectedComponent q ∧
    U ⊆ closure (U ∩ (𝓡∂ 2).interior X) ∧ U ∩ (𝓡∂ 2).interior X ⊆ r}
  have hPo : ∀ r, IsOpen (P r) := fun r => isOpen_iff_mem_nhds.2 fun p ⟨U, hUo, hpU, h⟩ =>
    mem_of_superset (hUo.mem_nhds hpU) fun p' hp' => ⟨U, hUo, hp', h⟩
  have hcovC : connectedComponent q ⊆ P s ∪ P t := by
    intro p hp
    obtain ⟨U, hUo, hpU, hUC, hpre, hdense⟩ := exists_nhds_connected_inter_interior hp
    have hsub : U ∩ (𝓡∂ 2).interior X ⊆ s ∪ t := fun z hz => hcov ⟨hUC hz.1, hz.2⟩
    rcases (isPreconnected_iff_subset_of_disjoint.1 hpre s t hs ht hsub (subset_empty_iff.1
      fun z hz => hne.subset ⟨⟨hUC hz.1.1, hz.1.2⟩, hz.2⟩)) with h | h
    · exact .inl ⟨U, hUo, hpU, hUC, hdense, h⟩
    · exact .inr ⟨U, hUo, hpU, hUC, hdense, h⟩
  have hmeet : ∀ {r r' : Set X} {p : X},
      p ∈ P r → p ∈ r' → IsOpen r' → (K ∩ (r ∩ r')).Nonempty := by
    rintro r r' p ⟨U, hUo, hpU, hUC, hdense, hUr⟩ hp' hr'
    obtain ⟨z, hz, hzU, hzi⟩ := mem_closure_iff.1 (hdense hpU) r' hr' hp'
    exact ⟨z, ⟨hUC hzU, hzi⟩, hUr ⟨hzU, hzi⟩, hz⟩
  have hnot : ∀ p ∈ connectedComponent q, ¬(p ∈ P s ∧ p ∈ P t) := by
    rintro p - ⟨h1, U, hUo, hpU, -, -, hUt⟩
    obtain ⟨z, hzK, hzs, hzU⟩ := hmeet h1 hpU hUo
    exact (hne.subset ⟨hzK, hzs, hUt ⟨hzU, hzK.2⟩⟩ : z ∈ (∅ : Set X))
  have has' : a ∈ P s := (hcovC haK.1).resolve_right fun h => by
    obtain ⟨z, hzK, hzt, hzs⟩ := hmeet h has hs
    exact (hne.subset ⟨hzK, hzs, hzt⟩ : z ∈ (∅ : Set X))
  have hbt' : b ∈ P t := (hcovC hbK.1).resolve_left fun h => by
    obtain ⟨z, hzK, hzs, hzt⟩ := hmeet h hbt ht
    exact (hne.subset ⟨hzK, hzs, hzt⟩ : z ∈ (∅ : Set X))
  obtain ⟨p, hpC, hp⟩ := isPreconnected_connectedComponent (P s) (P t) (hPo s) (hPo t) hcovC
    ⟨a, haK.1, has'⟩ ⟨b, hbK.1, hbt'⟩
  exact hnot p hpC hp

end BorderedRiemannSurface
