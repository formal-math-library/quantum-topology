import Canon.Other.Proofs.Lemmas.Manifold.ConnectedComponents
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.RimNullhomotopic
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.IsotopicCut
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Position.FromCrossing

/-!
# Removing the circles of a crossing position

A surface and its image are in crossing position when they are the parts in the side of two sets
that cross, adapted to the edge, in an open set around the side. If from every such position with
common points off the edge an isotopy relative to the edge leads to one that has lost some circles
off the edge and gained none, then one leads to a position with common points on the edge only, as
there are finitely many circles; that these carry the group into the side is kept. The count is the
same for any property of the homeomorphism that the pushes keep.

## Main definitions

* `Canon.IsEdgePosition`

## Main results

* `Canon.exists_circle_of_isClopen`
* `Canon.IsEdgePosition.finite_components`
* `Canon.exists_image_disjoint_of_push`
* `Canon.exists_isEdgePosition_disjoint`
-/

noncomputable section

open Set Function Topology

namespace Canon

/-- A compact locally connected space has more components than a proper clopen subset. -/
theorem natCard_connectedComponents_lt {α : Type*} [TopologicalSpace α] [CompactSpace α]
    [LocallyConnectedSpace α] {B : Set α} (hB : IsClopen B) (hne : B ≠ univ) :
    Nat.card (ConnectedComponents B) < Nat.card (ConnectedComponents α) := by
  have := finite_connectedComponents α
  obtain ⟨z, hz⟩ := (ne_univ_iff_exists_notMem B).1 hne
  have hsub : ∀ x : B, connectedComponent (x : α) ⊆ B := fun x => hB.connectedComponent_subset x.2
  let j := (continuous_subtype_val (p := (· ∈ B))).connectedComponentsMap
  have hj : Injective j := by
    intro c d h
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe d
    have hy : (y : α) ∈ connectedComponent (x : α) := ConnectedComponents.coe_eq_coe'.1 h.symm
    have hc : IsPreconnected (Subtype.val ⁻¹' connectedComponent (x : α) : Set B) := by
      rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
        inter_eq_right.2 (hsub x)]
      exact isPreconnected_connectedComponent
    exact (ConnectedComponents.coe_eq_coe'.2 (hc.subset_connectedComponent
      (x := x) mem_connectedComponent hy)).symm
  have := Finite.of_injective j hj
  have := Fintype.ofFinite (ConnectedComponents B)
  have := Fintype.ofFinite (ConnectedComponents α)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  refine Fintype.card_lt_of_injective_not_surjective j hj fun hsurj => ?_
  obtain ⟨c, hc⟩ := hsurj (ConnectedComponents.mk z)
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  exact hz (hsub x (ConnectedComponents.coe_eq_coe'.1 hc.symm))

/-- In a union of circles a part open and closed in it is one too. -/
theorem exists_circle_of_isClopen {α : Type*} [TopologicalSpace α] {A A' : Set α}
    (hA : ∀ p ∈ A, ∃ γ : C(Circle, α), Injective γ ∧ p ∈ range γ ∧ range γ ⊆ A) (hsub : A' ⊆ A)
    (hA' : IsClopen (Subtype.val ⁻¹' A' : Set A)) :
    ∀ p ∈ A', ∃ γ : C(Circle, α), Injective γ ∧ p ∈ range γ ∧ range γ ⊆ A' := fun p hp => by
  obtain ⟨γ, hγ, ⟨z, hz⟩, hr⟩ := hA p (hsub hp)
  refine ⟨γ, hγ, ⟨z, hz⟩, ?_⟩
  let γ' : Circle → A := fun w => ⟨γ w, hr (mem_range_self w)⟩
  rintro _ ⟨w, rfl⟩
  exact (isPreconnected_range (f := γ') (γ.continuous.subtype_mk _)).subset_isClopen hA'
    ⟨γ' z, mem_range_self z, show γ z ∈ A' from hz ▸ hp⟩ (mem_range_self w)

variable {X : Type*} [TopologicalSpace X] {h : X → ℝ}

/-- The parts in the side of two sets that have plane charts and cross in circles, adapted to the
edge, in an open set around the side. -/
def IsEdgePosition (h : X → ℝ) (S T : Set {x // 0 ≤ h x}) : Prop :=
  ∃ O S' T' : Set X, IsOpen O ∧ {x | 0 ≤ h x} ⊆ O ∧ Subtype.val ⁻¹' S' = S ∧
    Subtype.val ⁻¹' T' = T ∧ HasPlaneCharts ↥(S' ∩ O) ∧ HasPlaneCharts ↥(T' ∩ O) ∧
      (∀ p ∈ S' ∩ T' ∩ O, ∃ γ : C(Circle, X), Injective γ ∧ p ∈ range γ ∧
        range γ ⊆ S' ∩ T' ∩ O) ∧
      ∃ C : Crossing S' T' O, C.IsEdgeAdapted h

/-- The common points off the edge form a compact locally connected space. -/
theorem IsEdgePosition.finite_components [LocallyPathConnectedSpace {x // 0 ≤ h x}]
    (hh : Continuous h) {S T : Set {x // 0 ≤ h x}} (hp : IsEdgePosition h S T) :
    CompactSpace ↥((S ∩ T) \ {x | h x.1 = 0}) ∧
      LocallyConnectedSpace ↥((S ∩ T) \ {x | h x.1 = 0}) := by
  obtain ⟨O, S', T', -, hO, hS, hT, -, -, -, C₀, hC⟩ := hp
  obtain ⟨C, -⟩ := C₀.exists_sideCrossing hh hC hO hS hT
  have := C.locallyPathConnectedSpace_inter
  have := isCompact_iff_compactSpace.1 C.isCompact_inter
  set E : Set {x // 0 ≤ h x} := {x | h x.1 = 0}
  have he : (Subtype.val '' (Subtype.val ⁻¹' E : Set ↥(S ∩ T))ᶜ) = (S ∩ T) \ E := by
    rw [← preimage_compl, Subtype.image_preimage_coe, sdiff_eq]
  let e : ↥(Subtype.val ⁻¹' E : Set ↥(S ∩ T))ᶜ ≃ₜ ↥((S ∩ T) \ E) :=
    (IsEmbedding.subtypeVal.homeomorphImage _).trans (Homeomorph.setCongr he)
  have : CompactSpace ↥(Subtype.val ⁻¹' E : Set ↥(S ∩ T))ᶜ :=
    isCompact_iff_compactSpace.1 C.isClopen_edge.compl.isClosed.isCompact
  have := C.isClopen_edge.compl.isOpen.locallyPathConnectedSpace
  exact ⟨e.compactSpace, e.symm.isOpenEmbedding.locallyConnectedSpace⟩

/-- When each image of a set under a homeomorphism with a property, with π₁-injective common
points off `E`, can be moved, keeping the property, to one that has lost some components of these
points and gained none, one can be moved to an image with common points in `E` only. -/
theorem exists_image_disjoint_of_push {M : Type*} [TopologicalSpace M] {E S : Set M}
    (R : (M ≃ₜ M) → Prop)
    (hfin : ∀ g, R g →
      CompactSpace ↥((S ∩ g '' S) \ E) ∧ LocallyConnectedSpace ↥((S ∩ g '' S) \ E))
    (hpush : ∀ g, R g → IsPi1Injective ((S ∩ g '' S) \ E) → ((S ∩ g '' S) \ E).Nonempty →
      ∃ φ : M ≃ₜ M, IsIsotopicToIdRel E φ ∧ R (g.trans φ) ∧ ∃ W : Set M,
        IsClopen (Subtype.val ⁻¹' W : Set ↥((S ∩ g '' S) \ E)) ∧
          (W ∩ ((S ∩ g '' S) \ E)).Nonempty ∧
          (S ∩ φ '' (g '' S)) \ E = ((S ∩ g '' S) \ E) \ W)
    {g : M ≃ₜ M} (hg : R g) (hinj : IsPi1Injective ((S ∩ g '' S) \ E)) :
    ∃ φ : M ≃ₜ M, IsIsotopicToIdRel E φ ∧ R (g.trans φ) ∧ (S ∩ φ '' (g '' S)) \ E = ∅ := by
  induction hn : Nat.card (ConnectedComponents ↥((S ∩ g '' S) \ E)) using Nat.strong_induction_on
    generalizing g with
  | _ n ih => ?_
  rcases eq_empty_or_nonempty ((S ∩ g '' S) \ E) with h0 | h0
  · refine ⟨Homeomorph.refl _, isIsotopicToIdRel_refl E, ?_, by simpa using h0⟩
    convert hg using 1
    exact Homeomorph.ext fun _ => rfl
  obtain ⟨φ, hφ, hφR, W, hW, hWne, hmeet⟩ := hpush g hg hinj h0
  obtain ⟨hcpt, hloc⟩ := hfin g hg
  have he : (g.trans φ) '' S = φ '' (g '' S) := image_comp φ g S
  set A := (S ∩ g '' S) \ E
  have hlt : Nat.card (ConnectedComponents ↥((S ∩ (g.trans φ) '' S) \ E)) < n := by
    rw [he, hmeet, ← hn]
    let B : Set A := (Subtype.val ⁻¹' W)ᶜ
    have hB : Subtype.val '' B = A \ W := by
      rw [show B = Subtype.val ⁻¹' Wᶜ from rfl, Subtype.image_preimage_coe, sdiff_eq]
    let k := (IsEmbedding.subtypeVal.homeomorphImage B).trans (Homeomorph.setCongr hB)
    let kc : ConnectedComponents B ≃ ConnectedComponents ↥(A \ W) :=
      { toFun := k.continuous.connectedComponentsMap
        invFun := k.symm.continuous.connectedComponentsMap
        left_inv := fun c => by
          obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
          exact congrArg ConnectedComponents.mk (k.symm_apply_apply x)
        right_inv := fun c => by
          obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
          exact congrArg ConnectedComponents.mk (k.apply_symm_apply x) }
    rw [← Nat.card_congr kc]
    refine natCard_connectedComponents_lt hW.compl fun hu => ?_
    obtain ⟨x, hxW, hxA⟩ := hWne
    exact (hu.ge (mem_univ (⟨x, hxA⟩ : A))) hxW
  have hinj₁ : IsPi1Injective ((S ∩ (g.trans φ) '' S) \ E) := by
    rw [he, hmeet]
    refine hinj.of_components_subset sdiff_subset fun y hy => ?_
    rw [connectedComponentIn_eq_image hy.1]
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨w.2, hW.compl.connectedComponent_subset (x := (⟨y, hy.1⟩ : A)) hy.2 hw⟩
  obtain ⟨φ', hφ', hR', hmeet'⟩ := ih _ hlt (g := g.trans φ) (hg := hφR) (hinj := hinj₁) rfl
  exact ⟨φ.trans φ', hφ.trans hφ', hR', by rwa [he, ← image_comp] at hmeet'⟩

/-- When every position with common points off the edge can be moved to one that has lost some
circles off the edge, it can be moved to one with common points on the edge only, provided the
circles off the edge are π₁-injective. -/
theorem exists_isEdgePosition_disjoint [LocallyPathConnectedSpace {x // 0 ≤ h x}]
    (hh : Continuous h) {S : Set {x // 0 ≤ h x}}
    (hpush : ∀ g : {x // 0 ≤ h x} ≃ₜ {x // 0 ≤ h x},
      FixesPathClasses {x : {x // 0 ≤ h x} | h x.1 = 0} (g : C(_, _)) →
      IsEdgePosition h S (g '' S) → IsPi1Injective ((S ∩ g '' S) \ {x | h x.1 = 0}) →
      ((S ∩ g '' S) \ {x | h x.1 = 0}).Nonempty →
      ∃ φ : {x // 0 ≤ h x} ≃ₜ {x // 0 ≤ h x}, IsIsotopicToIdRel {x | h x.1 = 0} φ ∧
        IsEdgePosition h S (φ '' (g '' S)) ∧ ∃ W : Set {x // 0 ≤ h x},
          IsClopen (Subtype.val ⁻¹' W : Set ↥((S ∩ g '' S) \ {x | h x.1 = 0})) ∧
          (W ∩ ((S ∩ g '' S) \ {x | h x.1 = 0})).Nonempty ∧
          (S ∩ φ '' (g '' S)) \ {x | h x.1 = 0} = ((S ∩ g '' S) \ {x | h x.1 = 0}) \ W)
    {g : {x // 0 ≤ h x} ≃ₜ {x // 0 ≤ h x}}
    (hg : FixesPathClasses {x : {x // 0 ≤ h x} | h x.1 = 0} (g : C(_, _)))
    (hpos : IsEdgePosition h S (g '' S))
    (hinj : IsPi1Injective ((S ∩ g '' S) \ {x | h x.1 = 0})) :
    ∃ φ : {x // 0 ≤ h x} ≃ₜ {x // 0 ≤ h x}, IsIsotopicToIdRel {x | h x.1 = 0} φ ∧
      IsEdgePosition h S (φ '' (g '' S)) ∧
        (S ∩ φ '' (g '' S)) \ {x | h x.1 = 0} = ∅ := by
  obtain ⟨φ, hφ, ⟨-, hpos'⟩, hmeet⟩ := exists_image_disjoint_of_push
    (E := {x : {x // 0 ≤ h x} | h x.1 = 0}) (S := S)
    (fun g => FixesPathClasses {x : {x // 0 ≤ h x} | h x.1 = 0} (g : C(_, _)) ∧
      IsEdgePosition h S (g '' S)) (fun g hg => hg.2.finite_components hh)
    (fun g hg hinj hne => by
      obtain ⟨φ, hφ, hφpos, hW⟩ := hpush g hg.1 hg.2 hinj hne
      exact ⟨φ, hφ, ⟨hφ.fixesPathClasses.comp hg.1, by rwa [← image_comp] at hφpos⟩, hW⟩)
    (g := g) ⟨hg, hpos⟩ hinj
  exact ⟨φ, hφ, by rwa [← image_comp], hmeet⟩

end Canon

end
