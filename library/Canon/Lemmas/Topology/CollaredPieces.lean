/-
The fundamental group of a space made of two collared simply connected pieces.
-/
import Canon.Lemmas.SingularHomology.TwoPieces
import Canon.Lemmas.Topology.ConvexPuncture

/-!
# Simply connected pieces glued along a collared seam

A space is the union of two closed pieces that meet in a path connected seam with open collars
deforming into it in each piece.  If the second piece is simply connected, and the first one stays
simply connected when a closed set away from its collar is removed, then so does the whole space.

## Main results

* `Set.DeformsInto.isSimplyConnected`: deformations keep simple connectivity.
* `isSimplyConnected_compl_image_of_pieces`: the union.
-/

open Set Function Topology

/-- A set which deforms into a simply connected subset is simply connected. -/
theorem Set.DeformsInto.isSimplyConnected {Y : Type*} [TopologicalSpace Y] {Q T : Set Y}
    (h : Q.DeformsInto T) (hTQ : T ⊆ Q) (hT : IsSimplyConnected T) : IsSimplyConnected Q := by
  obtain ⟨e, -⟩ := h.exists_homotopyEquiv hTQ
  have : SimplyConnectedSpace T := hT
  exact e.symm.simplyConnectedSpace

/-- **Two collared simply connected pieces** make a simply connected space, also after removing a
closed set of the first piece away from its collar. -/
theorem isSimplyConnected_compl_image_of_pieces {X X₁ X₂ P : Type} [TopologicalSpace X]
    [TopologicalSpace X₁] [TopologicalSpace X₂] [TopologicalSpace P] [PathConnectedSpace P]
    [SimplyConnectedSpace X₂] {e₁ : X₁ → X} {e₂ : X₂ → X} (he₁ : IsClosedEmbedding e₁)
    (he₂ : IsClosedEmbedding e₂) (hcov : range e₁ ∪ range e₂ = univ) {s₁ : P → X₁}
    {s₂ : P → X₂} (hs₁ : Continuous s₁)
    (hmeet : ∀ x y, e₁ x = e₂ y ↔ ∃ p, s₁ p = x ∧ s₂ p = y) {Q₁ : Set X₁} {Q₂ : Set X₂}
    (hQ₁ : IsOpen Q₁) (hQ₂ : IsOpen Q₂) (hsQ₁ : range s₁ ⊆ Q₁) (hsQ₂ : range s₂ ⊆ Q₂)
    (hd₁ : Q₁.DeformsInto (range s₁)) (hd₂ : Q₂.DeformsInto (range s₂)) {C : Set X₁}
    (hC : IsClosed C) (hCQ : Disjoint C Q₁) (hC1 : IsSimplyConnected Cᶜ) :
    IsSimplyConnected (e₁ '' C)ᶜ := by
  have hseam : ∀ p, e₁ (s₁ p) = e₂ (s₂ p) := fun p => (hmeet _ _).2 ⟨p, rfl, rfl⟩
  set S : Set X := range (e₁ ∘ s₁)
  have hr₁ : e₁ '' range s₁ = S := (range_comp e₁ s₁).symm
  have hr₂ : e₂ '' range s₂ = S := by
    rw [← range_comp]
    exact congrArg range (funext fun p => (hseam p).symm)
  have hcap : range e₁ ∩ range e₂ ⊆ S := by
    rintro _ ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
    obtain ⟨p, rfl, -⟩ := (hmeet x y).1 hy.symm
    exact ⟨p, rfl⟩
  have hsC : ∀ y, e₂ y ∉ e₁ '' C := by
    rintro y ⟨x, hx, hxy⟩
    obtain ⟨p, rfl, -⟩ := (hmeet x y).1 hxy
    exact disjoint_left.1 hCQ hx (hsQ₁ (mem_range_self p))
  have hS₁ : S ⊆ e₁ '' Cᶜ := by
    rintro _ ⟨p, rfl⟩
    exact ⟨s₁ p, fun hp => disjoint_left.1 hCQ hp (hsQ₁ (mem_range_self p)), rfl⟩
  have hQC : Q₁ ⊆ Cᶜ := fun x hx hc => disjoint_left.1 hCQ hc hx
  -- the thickened pieces
  set A : Set X := e₁ '' Cᶜ ∪ e₂ '' Q₂
  set B : Set X := range e₂ ∪ e₁ '' Q₁
  have hA : IsOpen A := by
    have h : A = (range e₁ ∪ e₂ '' Q₂) \ (e₁ '' C) := by
      ext z
      constructor
      · rintro (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
        · exact ⟨Or.inl (mem_range_self x), fun ⟨x', hx', h⟩ => hx (he₁.injective h ▸ hx')⟩
        · exact ⟨Or.inr (mem_image_of_mem e₂ hy), hsC y⟩
      · rintro ⟨⟨x, rfl⟩ | h, hz⟩
        · exact Or.inl ⟨x, fun hx => hz (mem_image_of_mem e₁ hx), rfl⟩
        · exact Or.inr h
    rw [h]
    refine (isOpen_union_image he₂ hcov hQ₂ ?_).sdiff (he₁.isClosedMap _ hC)
    rintro y ⟨x, hx⟩
    obtain ⟨p, -, rfl⟩ := (hmeet x y).1 hx
    exact hsQ₂ (mem_range_self p)
  have hB : IsOpen B := by
    refine isOpen_union_image he₁ ((union_comm _ _).trans hcov) hQ₁ ?_
    rintro x ⟨y, hy⟩
    obtain ⟨p, rfl, -⟩ := (hmeet x y).1 hy.symm
    exact hsQ₁ (mem_range_self p)
  have hAB : A ∪ B = (e₁ '' C)ᶜ := by
    ext z
    constructor
    · rintro ((⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩) | ⟨y, rfl⟩ | ⟨x, hx, rfl⟩)
      · exact fun ⟨x', hx', h⟩ => hx (he₁.injective h ▸ hx')
      · exact hsC y
      · exact hsC y
      · exact fun ⟨x', hx', h⟩ => hQC hx (he₁.injective h ▸ hx')
    · intro hz
      rcases hcov.symm.subset (mem_univ z) with ⟨x, rfl⟩ | h
      · exact Or.inl (Or.inl ⟨x, fun hx => hz (mem_image_of_mem e₁ hx), rfl⟩)
      · exact Or.inr (Or.inl h)
  have hinter : A ∩ B = e₁ '' Q₁ ∪ e₂ '' Q₂ := by
    ext z
    constructor
    · rintro ⟨h | h, h' | h'⟩
      · exact Or.inl (hr₁.symm.subset.trans (image_mono hsQ₁) (hcap ⟨image_subset_range _ _ h, h'⟩))
      · exact Or.inl h'
      · exact Or.inr h
      · exact Or.inl h'
    · rintro (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
      · exact ⟨Or.inl (mem_image_of_mem e₁ (hQC hx)), Or.inr (mem_image_of_mem e₁ hx)⟩
      · exact ⟨Or.inr (mem_image_of_mem e₂ hy), Or.inl (mem_range_self y)⟩
  -- their deformations
  have hR₁ := he₁.isClosed_range
  have hR₂ := he₂.isClosed_range
  have hdA : A.DeformsInto (e₁ '' Cᶜ) := by
    have h := (deformsInto_of_subset (subset_refl (e₁ '' Cᶜ))).union (A := range e₁)
      (B := range e₂) hR₁ hR₂ (image_subset_range _ _) (image_subset_range _ _) (subset_refl _)
      (image_mono hsQ₂) (fun z hz => ⟨hS₁ (hcap hz.1), hr₂.symm ▸ hcap hz.1⟩)
      (hd₂.image he₂.isEmbedding)
    rwa [hr₂, union_eq_left.2 hS₁] at h
  have hdB : B.DeformsInto (range e₂) := by
    have h := (deformsInto_of_subset (subset_refl (range e₂))).union (A := range e₂)
      (B := range e₁) hR₂ hR₁ (subset_refl _) (image_subset_range _ _) (subset_refl _)
      (image_mono hsQ₁) (fun z hz => ⟨hz.1.1, hr₁.symm ▸ hcap ⟨hz.1.2, hz.1.1⟩⟩)
      (hd₁.image he₁.isEmbedding)
    rwa [hr₁, union_eq_left.2 (fun z hz => image_subset_range _ _ (hr₂.symm.subset hz))] at h
  have hdI : (e₁ '' Q₁ ∪ e₂ '' Q₂).DeformsInto S := by
    have h := (hd₁.image he₁.isEmbedding).union (A := range e₁) (B := range e₂) hR₁ hR₂
      (image_subset_range _ _) (image_subset_range _ _) (image_mono hsQ₁) (image_mono hsQ₂)
      (fun z hz => ⟨hr₁.symm ▸ hcap hz.1, hr₂.symm ▸ hcap hz.1⟩) (hd₂.image he₂.isEmbedding)
    rwa [hr₁, hr₂, union_self] at h
  rw [← hAB]
  refine isSimplyConnected_union hA hB
    (hdA.isSimplyConnected subset_union_left (he₁.isEmbedding.isSimplyConnected_image.2 hC1))
    (hdB.isSimplyConnected subset_union_left ?_) (hinter ▸ ?_)
  · exact (he₂.isEmbedding.toHomeomorph.symm.toHomotopyEquiv).simplyConnectedSpace
  · exact SingularHomology.isPathConnected_of_deformsInto hdI
      ((hr₁.symm.subset.trans (image_mono hsQ₁)).trans subset_union_left)
      (isPathConnected_range (he₁.continuous.comp hs₁))
