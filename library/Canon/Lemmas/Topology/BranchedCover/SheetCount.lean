import Canon.Lemmas.Topology.BranchedCover.Restriction
import Canon.Topology.BranchedCover.BranchingIndex

/-!
# The index of branching as a number of sheets

* `HasIndexOfBranching.exists_isConnected`: the index of branching is the number of sheets over
  small connected neighbourhoods.
* `IsBranchedCovering.hasIndexOfBranching_iff`: in a proper branched covering this property
  characterises it.
-/

open Set Topology

variable {M X : Type*} [TopologicalSpace M] [TopologicalSpace X] {p : M → X} {B : Set X} {x : M}
  {m : ℕ}

/-- Over small connected neighbourhoods of `p x` the component of `x` has as many sheets as the
index of branching at `x` says. -/
theorem HasIndexOfBranching.exists_isConnected (h : HasIndexOfBranching p B x m) {W : Set X}
    (hW : W ∈ 𝓝 (p x)) : ∃ V ⊆ W, IsOpen V ∧ p x ∈ V ∧ IsConnected V ∧
      ∀ v ∈ V, v ∉ B → (connectedComponentIn (p ⁻¹' V) x ∩ p ⁻¹' {v}).ncard = m := by
  obtain ⟨V, O, hm, hVW, hV, hx, rfl, -, hb, hc⟩ := h.2.2 W hW
  refine ⟨V, hVW, hV, hx, ⟨⟨_, hx⟩, isPreconnected_iff_preconnectedSpace.2 ⟨?_⟩⟩, hc⟩
  have := isPreconnected_iff_preconnectedSpace.1
    (isPreconnected_connectedComponentIn (F := p ⁻¹' V) (x := x))
  exact hb.surjective.range_eq ▸ isPreconnected_range hb.continuous

/-- **In a proper branched covering the index of branching is the number of sheets** over small
connected neighbourhoods. -/
theorem IsBranchedCovering.hasIndexOfBranching_iff [T2Space M] (h : IsBranchedCovering p B)
    (hp : IsProperMap p) : HasIndexOfBranching p B x m ↔
      0 < m ∧ p x ∈ B ∧ ∀ W ∈ 𝓝 (p x), ∃ V ⊆ W, IsOpen V ∧ p x ∈ V ∧ IsConnected V ∧
        ∀ v ∈ V, v ∉ B → (connectedComponentIn (p ⁻¹' V) x ∩ p ⁻¹' {v}).ncard = m := by
  refine ⟨fun h => ⟨h.1, h.2.1, fun W hW => h.exists_isConnected hW⟩, fun ⟨hm, hx, hW⟩ =>
    ⟨hm, hx, fun W hW' => ?_⟩⟩
  obtain ⟨V, hVW, hV, hx, hVc, hc⟩ := hW W hW'
  have hm : MapsTo p (connectedComponentIn (p ⁻¹' V) x) V := fun y hy =>
    connectedComponentIn_subset (p ⁻¹' V) x hy
  exact ⟨V, _, hm, hVW, hV, hx, rfl, h.isOpen_connectedComponentIn x hV,
    h.restrict_component hp hV hVc.isPreconnected hx hm, hc⟩
