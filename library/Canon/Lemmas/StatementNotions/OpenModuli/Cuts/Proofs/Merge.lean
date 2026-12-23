/-
Joining simply connected regions across a wall.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Cuts.Proofs.Separate
import Canon.Lemmas.Topology.SimplyConnectedCover

/-!
# Joining regions

If the components of an open set are simply connected and a simply connected open set `B` meets it
in two connected sets, in different components, then the components of the union are simply
connected.

## Main results

* `StatementNotions.OpenModuli.isSimplyConnected_union`
* `StatementNotions.OpenModuli.isSimplyConnected_component_union`
-/

open Set Topology

namespace StatementNotions.OpenModuli

variable {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X]

theorem isSimplyConnected_union {A B : Set X} (hA : IsOpen A) (hB : IsOpen B)
    (hAs : IsSimplyConnected A) (hBs : IsSimplyConnected B) (hAB : IsConnected (A ∩ B)) :
    IsSimplyConnected (A ∪ B) := by
  obtain ⟨a, haA, haB⟩ := hAB.nonempty
  have hAc := hAs.isPathConnected.isConnected
  have hBc := hBs.isPathConnected.isConnected
  rw [union_eq_iUnion]
  refine isSimplyConnected_iUnion_of_cocycles _ (Bool.forall_bool.2 ⟨hB, hA⟩)
    (Bool.forall_bool.2 ⟨hBs, hAs⟩) (Bool.forall_bool.2 ⟨Bool.forall_bool.2 ⟨?_, ?_⟩,
      Bool.forall_bool.2 ⟨?_, ?_⟩⟩) ?_ fun H _ ω hω => ⟨ω true, fun i j hij => ?_⟩
  · simpa using hBc.isPreconnected
  · simpa [inter_comm] using hAB.isPreconnected
  · simpa using hAB.isPreconnected
  · simpa using hAc.isPreconnected
  · rw [← union_eq_iUnion]
    exact hAc.union ⟨a, haA, haB⟩ hBc
  · refine eq_inv_mul_of_mul_eq (hω true i j ?_)
    cases i <;> cases j <;> exact ⟨a, ⟨haA, by assumption⟩, by assumption⟩

/-- If the components of an open set are simply connected, they stay so when a simply connected
open set is added that meets the open set in two connected sets, in different components. -/
theorem isSimplyConnected_component_union {U B B₁ B₂ : Set X} (hU : IsOpen U)
    (hsc : ∀ x ∈ U, IsSimplyConnected (connectedComponentIn U x)) (hB : IsOpen B)
    (hBs : IsSimplyConnected B) (hBU : B ∩ U = B₁ ∪ B₂) (h₁ : IsPreconnected B₁)
    (h₂ : IsPreconnected B₂) {y z : X} (hy : y ∈ B₁) (hz : z ∈ B₂)
    (hyz : connectedComponentIn U y ≠ connectedComponentIn U z) {x : X} (hx : x ∈ U ∪ B) :
    IsSimplyConnected (connectedComponentIn (U ∪ B) x) := by
  have hsub : B₁ ∪ B₂ ⊆ U := hBU ▸ inter_subset_right
  set V := connectedComponentIn U y
  set W := connectedComponentIn U z
  have hV : IsOpen V := hU.connectedComponentIn
  have hW : IsOpen W := hU.connectedComponentIn
  have h₁V : B₁ ⊆ V := h₁.subset_connectedComponentIn hy (subset_union_left.trans hsub)
  have h₂W : B₂ ⊆ W := h₂.subset_connectedComponentIn hz (subset_union_right.trans hsub)
  have hVW : Disjoint V W := disjoint_left.2 fun w hV hW =>
    hyz ((connectedComponentIn_eq hV).trans (connectedComponentIn_eq hW).symm)
  have hVU : V ∪ W ⊆ U := union_subset (connectedComponentIn_subset _ _)
    (connectedComponentIn_subset _ _)
  have e1 : V ∩ B = B₁ := Subset.antisymm (fun w hw =>
    (hBU.subset ⟨hw.2, hVU (.inl hw.1)⟩).resolve_right fun h => disjoint_left.1 hVW hw.1 (h₂W h))
    fun w hw => ⟨h₁V hw, (hBU.superset (.inl hw)).1⟩
  have e2 : (V ∪ B) ∩ W = B₂ := Subset.antisymm (fun w ⟨hw, hwW⟩ =>
    (hBU.subset ⟨hw.resolve_left (disjoint_right.1 hVW hwW), hVU (.inr hwW)⟩).resolve_left
      fun h => disjoint_left.1 hVW (h₁V h) hwW)
    fun w hw => ⟨.inr (hBU.superset (.inr hw)).1, h₂W hw⟩
  have hY : IsSimplyConnected (V ∪ B ∪ W) :=
    isSimplyConnected_union (hV.union hB) hW (isSimplyConnected_union hV hB
      (hsc y (hsub (.inl hy))) hBs (e1 ▸ ⟨⟨y, hy⟩, h₁⟩)) (hsc z (hsub (.inr hz)))
      (e2 ▸ ⟨⟨z, hz⟩, h₂⟩)
  have hYo : IsOpen (V ∪ B ∪ W) := (hV.union hB).union hW
  have hR : IsOpen ((U \ V) ∩ (U \ W)) :=
    (isOpen_sdiff_connectedComponentIn hU y).inter (isOpen_sdiff_connectedComponentIn hU z)
  have hYR : Disjoint (V ∪ B ∪ W) ((U \ V) ∩ (U \ W)) := disjoint_left.2 fun w hw hwR =>
    hw.elim (fun hw => hw.elim hwR.1.2 fun hwB => (hBU.subset ⟨hwB, hwR.1.1⟩).elim
      (fun h => hwR.1.2 (h₁V h)) fun h => hwR.2.2 (h₂W h)) hwR.2.2
  have hcov : V ∪ B ∪ W ∪ (U \ V) ∩ (U \ W) = U ∪ B := by
    ext w
    have := @hVU w
    simp only [mem_union, mem_inter_iff, mem_sdiff] at this ⊢
    tauto
  rcases hcov.ge hx with h | h
  · rw [connectedComponentIn_eq_of_isOpen hYo hR hYR hcov
      hY.isPathConnected.isConnected.isPreconnected h]
    exact hY
  · have hc := isPreconnected_connectedComponentIn.subset_right_of_subset_union hYo hR hYR
      ((connectedComponentIn_subset (U ∪ B) x).trans hcov.ge) ⟨x, mem_connectedComponentIn hx, h⟩
    rw [(isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hx) fun w hw => (hc hw).1.1).antisymm
      (connectedComponentIn_mono x subset_union_left)]
    exact hsc x h.1.1

end StatementNotions.OpenModuli
