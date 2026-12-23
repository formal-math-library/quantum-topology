/-
The decomposition of a space into connected open subsets is unique.
-/
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Sets.Opens

/-!
# Decompositions into connected open subsets

A family of connected open subsets of a topological space, exactly one of which contains each
point, consists of the connected components, each of them once.  So two such families agree up to
their numbering, and a sum or product over the family depends on the space alone.

## Main results

* `TopologicalSpace.Opens.coe_eq_connectedComponent`: the members are connected components.
* `TopologicalSpace.Opens.exists_equiv_of_isConnected`: two such families agree up to numbering.
-/

namespace TopologicalSpace.Opens

variable {X ι κ : Type*} [TopologicalSpace X]

/-- A connected member of a family of open sets, exactly one of which contains each point, is the
connected component of each of its points. -/
theorem coe_eq_connectedComponent {U : ι → Opens X} (hU : ∀ x, ∃! i, x ∈ U i) {i : ι}
    (hc : IsConnected (U i : Set X)) {x : X} (hx : x ∈ U i) :
    (U i : Set X) = connectedComponent x := by
  have hcompl : (U i : Set X)ᶜ = ⋃ j ∈ {j | j ≠ i}, (U j : Set X) := by
    ext y
    simp only [Set.mem_compl_iff, Set.mem_iUnion₂, Set.mem_ofPred_eq, exists_prop]
    exact ⟨fun hy => (hU y).exists.imp fun j hj => ⟨fun e => hy (e ▸ hj), hj⟩,
      fun ⟨j, hji, hj⟩ hi => hji ((hU y).unique hj hi)⟩
  have hclopen : IsClopen (U i : Set X) :=
    ⟨⟨hcompl ▸ isOpen_biUnion fun j _ => (U j).isOpen⟩, (U i).isOpen⟩
  exact (hc.isPreconnected.subset_connectedComponent hx).antisymm
    (hclopen.connectedComponent_subset hx)

/-- **The decomposition of a space into connected open subsets is unique.** Two families of
connected open subsets, exactly one of which contains each point, agree up to numbering. -/
theorem exists_equiv_of_isConnected {U : ι → Opens X} {V : κ → Opens X}
    (hU : ∀ x, ∃! i, x ∈ U i) (hV : ∀ x, ∃! j, x ∈ V j)
    (hU' : ∀ i, IsConnected (U i : Set X)) (hV' : ∀ j, IsConnected (V j : Set X)) :
    ∃ e : ι ≃ κ, ∀ i, V (e i) = U i := by
  choose p hp using fun i => (hU' i).nonempty
  choose f hf using fun i => (hV (p i)).exists
  have key : ∀ i, V (f i) = U i := fun i => SetLike.coe_injective <|
    (coe_eq_connectedComponent hV (hV' _) (hf i)).trans
      (coe_eq_connectedComponent hU (hU' i) (hp i)).symm
  refine ⟨Equiv.ofBijective f ⟨fun i i' h => ?_, fun j => ?_⟩, key⟩
  · have : U i = U i' := (key i).symm.trans ((congrArg V h).trans (key i'))
    exact (hU (p i)).unique (hp i) (this ▸ hp i)
  · obtain ⟨q, hq⟩ := (hV' j).nonempty
    obtain ⟨i, hi, -⟩ := hU q
    refine ⟨i, (hV q).unique ?_ hq⟩
    rw [key i]
    exact hi

end TopologicalSpace.Opens
