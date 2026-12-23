/-
The components of a finite union of disjoint connected closed sets.
-/
import Canon.Lemmas.Topology.FinitePieces

/-!
# Components of finite unions

## Main result

* `FinitePieces.exists_equiv_connectedComponents`: finitely many disjoint connected closed sets are
  the components of their union.
-/

open Set Function

namespace FinitePieces

/-- A set which is a finite union of disjoint connected closed pieces has these pieces as its
connected components. -/
theorem exists_equiv_connectedComponents {M ι : Type*} [TopologicalSpace M] [Finite ι]
    {C : ι → Set M} (hC : ∀ i, IsConnected (C i)) (hcl : ∀ i, IsClosed (C i))
    (hd : Pairwise (Disjoint on C)) {B : Set M} (hB : B = ⋃ i, C i) :
    ∃ e : ι ≃ ConnectedComponents B, ∀ i, ∀ x : B, x.1 ∈ C i → e i = ConnectedComponents.mk x := by
  have hsub : ∀ i, C i ⊆ B := fun i => hB ▸ subset_iUnion C i
  have heq : ∀ i, ∀ x y : B, x.1 ∈ C i → y.1 ∈ C i →
      ConnectedComponents.mk x = ConnectedComponents.mk y := by
    intro i x y hx hy
    have hp : IsPreconnected (Subtype.val ⁻¹' C i : Set B) := by
      rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
        inter_eq_right.2 (hsub i)]
      exact (hC i).isPreconnected
    exact ConnectedComponents.coe_eq_coe'.2 (hp.subset_connectedComponent hy hx)
  have hne : ∀ i j, ∀ x y : B, x.1 ∈ C i → y.1 ∈ C j →
      ConnectedComponents.mk x = ConnectedComponents.mk y → i = j := by
    intro i j x y hx hy h
    have hs := subset_of_inter_nonempty hcl hd
      (isPreconnected_connectedComponent.image Subtype.val continuous_subtype_val.continuousOn)
      (s := Subtype.val '' connectedComponent y) (by
        rintro _ ⟨z, -, rfl⟩
        exact hB ▸ z.2) (i := j) ⟨y.1, mem_image_of_mem _ mem_connectedComponent, hy⟩
    by_contra hij
    exact disjoint_left.1 (hd hij) hx
      (hs (mem_image_of_mem _ (ConnectedComponents.coe_eq_coe'.1 h)))
  choose p hp using fun i => (hC i).nonempty
  refine ⟨Equiv.ofBijective (fun i => ConnectedComponents.mk ⟨p i, hsub i (hp i)⟩)
    ⟨fun i j h => hne i j _ _ (hp i) (hp j) h, fun q => ?_⟩,
    fun i x hx => heq i _ x (hp i) hx⟩
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe q
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hB.subset x.2)
  exact ⟨i, heq i _ x (hp i) hi⟩

end FinitePieces
