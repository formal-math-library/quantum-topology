import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Position.Induction

/-!
# Components of a crossing position with common points on the edge

When, in each crossing position with common points on the edge only, some components of a surface
can be reached by the images of these by an isotopy relative to the edge and to what is done, the
others keeping such a position, the whole image can be moved onto the surface, as there are
finitely many components.

## Main results

* `Canon.exists_image_eq_of_isEdgePosition`
-/

noncomputable section

open Set Function Topology

namespace Canon

variable {X : Type*} [TopologicalSpace X] {h : X → ℝ}

/-- A class of surfaces closed under leaving out components, whose members have, in each position
with common points on the edge only, some components that can be put in place clear of a set off
the surfaces, has every image in such a position isotopic onto the surface relative to the edge. -/
theorem exists_image_eq_of_isEdgePosition (Good : Set {x // 0 ≤ h x} → Prop)
    (hcl : ∀ S, Good S → IsCompact S ∧ LocallyConnectedSpace S ∧
      ∀ x ∈ S, (connectedComponentIn S x ∩ {x | h x.1 = 0}).Nonempty)
    (hrest : ∀ S S₀, Good S → S₀ ⊆ S → IsClosed S₀ → IsClosed (S \ S₀) → Good (S \ S₀))
    (hstep : ∀ (S : Set {x // 0 ≤ h x}) (g : {x // 0 ≤ h x} ≃ₜ {x // 0 ≤ h x})
      (D : Set {x // 0 ≤ h x}), Good S → S.Nonempty →
      FixesPathClasses {x : {x // 0 ≤ h x} | h x.1 = 0} (g : C(_, _)) →
      IsEdgePosition h S (g '' S) → S ∩ g '' S ⊆ {x | h x.1 = 0} → IsClosed D →
      Disjoint D (S ∪ g '' S) →
      (∀ x ∈ D, (connectedComponentIn D x ∩ {x | h x.1 = 0}).Nonempty) →
      ∃ φ : {x // 0 ≤ h x} ≃ₜ {x // 0 ≤ h x}, IsIsotopicToIdRel ({x | h x.1 = 0} ∪ D) φ ∧
        ∃ S₀ ⊆ S, S₀.Nonempty ∧ IsClosed S₀ ∧ IsClosed (S \ S₀) ∧ φ '' (g '' S₀) = S₀ ∧
          IsEdgePosition h (S \ S₀) (φ '' (g '' (S \ S₀))) ∧
          (S \ S₀) ∩ φ '' (g '' (S \ S₀)) ⊆ S ∩ g '' S)
    {S : Set {x // 0 ≤ h x}} (hS : Good S) {g : {x // 0 ≤ h x} ≃ₜ {x // 0 ≤ h x}}
    (hg : FixesPathClasses {x : {x // 0 ≤ h x} | h x.1 = 0} (g : C(_, _)))
    (hpos : IsEdgePosition h S (g '' S)) (hmeet : S ∩ g '' S ⊆ {x | h x.1 = 0}) :
    ∃ φ : {x // 0 ≤ h x} ≃ₜ {x // 0 ≤ h x}, IsIsotopicToIdRel {x | h x.1 = 0} φ ∧
      φ '' (g '' S) = S := by
  set E : Set {x // 0 ≤ h x} := {x | h x.1 = 0}
  suffices ∀ D : Set {x // 0 ≤ h x}, IsClosed D → Disjoint D (S ∪ g '' S) →
      (∀ x ∈ D, (connectedComponentIn D x ∩ E).Nonempty) →
      ∃ φ : {x // 0 ≤ h x} ≃ₜ {x // 0 ≤ h x}, IsIsotopicToIdRel (E ∪ D) φ ∧
        φ '' (g '' S) = S by
    obtain ⟨φ, hφ, he⟩ := this ∅ isClosed_empty (empty_disjoint _) (fun x hx => hx.elim)
    exact ⟨φ, hφ.mono subset_union_left, he⟩
  induction hn : Nat.card (ConnectedComponents S) using Nat.strong_induction_on
    generalizing S g with
  | _ n ih => ?_
  intro D hD hDS hDE
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨Homeomorph.refl _, isIsotopicToIdRel_refl _, by simp⟩
  obtain ⟨φ, hφ, S₀, hS₀, hne₀, hS₀c, hS₀o, he₀, hpos₁, hmeet₁⟩ :=
    hstep S g D hS hne hg hpos hmeet hD hDS hDE
  obtain ⟨hSc, hSl, hSE⟩ := hcl S hS
  have himg : ∀ A, (g.trans φ) '' A = φ '' (g '' A) := fun A => image_comp φ g A
  have hlt : Nat.card (ConnectedComponents ↥(S \ S₀)) < n := by
    rw [← hn]
    have := isCompact_iff_compactSpace.1 hSc
    have hB : IsClopen (Subtype.val ⁻¹' (S \ S₀) : Set S) := by
      refine ⟨hS₀o.preimage continuous_subtype_val, ?_⟩
      convert (hS₀c.preimage continuous_subtype_val).isOpen_compl using 1
      exact Set.ext fun x => ⟨fun hx => hx.2, fun hx => ⟨x.2, hx⟩⟩
    let e : ↥(Subtype.val ⁻¹' (S \ S₀) : Set S) ≃ₜ ↥(S \ S₀) :=
      (IsEmbedding.subtypeVal.homeomorphImage _).trans (Homeomorph.setCongr
        (by rw [Subtype.image_preimage_coe, inter_eq_right.2 sdiff_subset]))
    let ec : ConnectedComponents ↥(Subtype.val ⁻¹' (S \ S₀) : Set S) ≃
        ConnectedComponents ↥(S \ S₀) :=
      { toFun := e.continuous.connectedComponentsMap
        invFun := e.symm.continuous.connectedComponentsMap
        left_inv := fun c => by
          obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
          exact congrArg ConnectedComponents.mk (e.symm_apply_apply x)
        right_inv := fun c => by
          obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
          exact congrArg ConnectedComponents.mk (e.apply_symm_apply x) }
    rw [← Nat.card_congr ec]
    obtain ⟨x, hx⟩ := hne₀
    exact natCard_connectedComponents_lt hB fun hu =>
      (hu.ge (mem_univ (⟨x, hS₀ hx⟩ : S)) : x ∈ S \ S₀).2 hx
  have hfix : ∀ x ∈ D, φ x = x := fun x hx => hφ.fixesPathClasses.apply_eq (Or.inr hx)
  obtain ⟨φ', hφ', he'⟩ := ih _ hlt (hrest S S₀ hS hS₀ hS₀c hS₀o)
    (g := g.trans φ) (hg := (hφ.mono subset_union_left).fixesPathClasses.comp hg)
    (hpos := by rwa [himg]) (hmeet := by rw [himg]; exact hmeet₁.trans hmeet) rfl (D ∪ S₀)
    (hD.union hS₀c) (by
      rw [himg]
      refine disjoint_left.2 ?_
      rintro x (hx | hx) (hx' | hx')
      · exact hDS.le_bot ⟨hx, .inl hx'.1⟩
      · obtain ⟨y, hy, rfl⟩ := hx'
        have hyD : y ∈ D := by rwa [← φ.injective (hfix _ hx)]
        exact hDS.le_bot ⟨hyD, .inr (image_mono sdiff_subset hy)⟩
      · exact hx'.2 hx
      · rw [← he₀] at hx
        exact ((disjoint_image_iff φ.injective).2 ((disjoint_image_iff g.injective).2
          disjoint_sdiff_right)).le_bot ⟨hx, hx'⟩)
    (by
      rintro x (hx | hx)
      · obtain ⟨y, hy, hy0⟩ := hDE x hx
        exact ⟨y, connectedComponentIn_mono x subset_union_left hy, hy0⟩
      · obtain ⟨y, hy, hy0⟩ := hSE x (hS₀ hx)
        refine ⟨y, connectedComponentIn_mono x subset_union_right ?_, hy0⟩
        refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
          (mem_connectedComponentIn (hS₀ hx)) ?_ hy
        refine ((isPreconnected_iff_subset_of_disjoint_closed.1
          isPreconnected_connectedComponentIn) _ _ hS₀c hS₀o (fun z hz => ?_) ?_).resolve_right
          fun h' => (h' (mem_connectedComponentIn (hS₀ hx))).2 hx
        · exact (em (z ∈ S₀)).imp id fun h' => ⟨connectedComponentIn_subset _ _ hz, h'⟩
        · rw [disjoint_sdiff_right.inter_eq, inter_empty])
  rw [himg] at he'
  refine ⟨φ.trans φ', hφ.trans (hφ'.mono (union_subset_union_right _ subset_union_left)), ?_⟩
  rw [show (φ.trans φ') '' (g '' S) = φ' '' (φ '' (g '' S)) from image_comp φ' φ _,
    ← union_sdiff_cancel hS₀, image_union, image_union, image_union, he₀, union_sdiff_cancel hS₀]
  rw [he']
  refine (congrArg (· ∪ (S \ S₀)) ?_).trans (union_sdiff_cancel hS₀)
  exact (image_congr fun x hx => hφ'.fixesPathClasses.apply_eq (Or.inr (Or.inr hx))).trans
    (image_id' S₀)

end Canon

end
