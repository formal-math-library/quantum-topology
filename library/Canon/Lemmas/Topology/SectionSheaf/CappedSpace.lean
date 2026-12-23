import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.IsLocalHomeomorph

/-!
# Gluing a closed set to the source of a local homeomorphism

Let `f : Z → M` be a local homeomorphism, let `K` be a closed set and let `τ` be a section of `f`
over `T \ K` for an open set `T` that contains `K`. Gluing `Z` and `T` along `τ` adds the points of
`K` to `Z`, and the glued space is again locally homeomorphic to `M`.

## Main definitions

* `CappedSpace`: the glued space.

## Main results

* `CappedSpace.isLocalHomeomorph_proj`: the glued space is locally homeomorphic to `M`.
-/

universe u v

open Set Topology

noncomputable section

variable {M : Type u} {Z : Type v} [TopologicalSpace M] [TopologicalSpace Z] {K T : Set M}

/-- The space `Z` with the points of `K` added, which is glued from `Z` and `T` along `τ`. -/
@[nolint unusedArguments]
def CappedSpace (_ : C((T \ K : Set M), Z)) : Type (max u v) := Z ⊕ K

namespace CappedSpace

variable (τ : C((T \ K : Set M), Z))

/-- The inclusion of `Z`. -/
def inl (z : Z) : CappedSpace τ := Sum.inl z

open scoped Classical in
/-- The inclusion of `T`. -/
def inr (x : T) : CappedSpace τ :=
  if h : x.1 ∈ K then Sum.inr ⟨x, h⟩ else Sum.inl (τ ⟨x, x.2, h⟩)

instance : TopologicalSpace (CappedSpace τ) :=
  .coinduced (inl τ) inferInstance ⊔ .coinduced (inr τ) inferInstance

/-- A set is open if it meets both parts in open sets. -/
theorem isOpen_iff {W : Set (CappedSpace τ)} :
    IsOpen W ↔ IsOpen (inl τ ⁻¹' W) ∧ IsOpen (inr τ ⁻¹' W) :=
  Iff.rfl

/-- The inclusion of `Z` is continuous. -/
theorem continuous_inl : Continuous (inl τ) :=
  continuous_def.2 fun _ hW => hW.1

/-- The inclusion of `T` is continuous. -/
theorem continuous_inr : Continuous (inr τ) :=
  continuous_def.2 fun _ hW => hW.2

/-- The inclusion of `T` at a point of `K`. -/
theorem inr_of_mem (x : T) (h : x.1 ∈ K) : inr τ x = Sum.inr ⟨x, h⟩ :=
  dif_pos h

/-- The inclusion of `T` at a point outside `K`. -/
theorem inr_of_notMem (x : T) (h : x.1 ∉ K) : inr τ x = inl τ (τ ⟨x, x.2, h⟩) :=
  dif_neg h

/-- The projection to `M`. -/
def proj (f : Z → M) : CappedSpace τ → M :=
  Sum.elim f Subtype.val

variable {τ} {f : Z → M}

/-- The projection extends the map from `T`. -/
theorem proj_inr (hτ : ∀ x, f (τ x) = x) (x : T) : proj τ f (inr τ x) = x := by
  by_cases h : x.1 ∈ K
  · rw [inr_of_mem τ x h]
    rfl
  · rw [inr_of_notMem τ x h]
    exact hτ _

/-- The glued space is covered by its two parts. -/
theorem range_union_range (hKT : K ⊆ T) : range (inl τ) ∪ range (inr τ) = univ := by
  refine eq_univ_of_forall ?_
  rintro (z | x)
  · exact .inl ⟨z, rfl⟩
  · exact .inr ⟨⟨x, hKT x.2⟩, inr_of_mem τ _ x.2⟩

/-- The inclusion of `T \ K` in `T` is an open embedding. -/
theorem isOpenEmbedding_inclusion_diff (hK : IsClosed K) :
    IsOpenEmbedding (inclusion (sdiff_subset : T \ K ⊆ T)) := by
  refine ⟨.inclusion _, ?_⟩
  rw [range_inclusion]
  convert hK.isOpen_compl.preimage (continuous_subtype_val (p := (· ∈ T))) using 1
  ext x
  exact and_iff_right x.2

/-- The inclusion of `Z` is an open embedding. -/
theorem isOpenEmbedding_inl (hK : IsClosed K) : IsOpenEmbedding (inl τ) := by
  have h : Function.Injective (inl τ) := fun _ _ h => Sum.inl.inj h
  refine .of_continuous_injective_isOpenMap (continuous_inl τ) h fun A hA =>
    (isOpen_iff τ).2 ⟨?_, ?_⟩
  · rwa [preimage_image_eq A h]
  · convert (isOpenEmbedding_inclusion_diff hK).isOpenMap _ (hA.preimage τ.continuous) using 1
    ext x
    constructor
    · rintro ⟨z, hz, hzx⟩
      by_cases hx : x.1 ∈ K
      · rw [inr_of_mem τ x hx] at hzx
        cases hzx
      · rw [inr_of_notMem τ x hx] at hzx
        rw [h hzx] at hz
        exact ⟨⟨x, x.2, hx⟩, hz, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨τ y, hy, (inr_of_notMem τ (inclusion sdiff_subset y) y.2.2).symm⟩

/-- The inclusion of `T` is an open embedding. -/
theorem isOpenEmbedding_inr (hf : IsLocalHomeomorph f) (hK : IsClosed K) (hT : IsOpen T)
    (hτ : ∀ x, f (τ x) = x) : IsOpenEmbedding (inr τ) := by
  have h : Function.Injective (inr τ) := fun x y h =>
    Subtype.ext ((proj_inr hτ x).symm.trans ((congrArg (proj τ f) h).trans (proj_inr hτ y)))
  refine .of_continuous_injective_isOpenMap (continuous_inr τ) h fun B hB =>
    (isOpen_iff τ).2 ⟨?_, ?_⟩
  · have h1 : IsOpenEmbedding τ := by
      refine hf.isOpenEmbedding_of_comp ?_ τ.continuous
      rw [show f ∘ τ = Subtype.val from funext hτ]
      exact (hT.sdiff hK).isOpenEmbedding_subtypeVal
    convert h1.isOpenMap _ (hB.preimage (continuous_inclusion sdiff_subset)) using 1
    ext z
    constructor
    · rintro ⟨x, hx, hxz⟩
      by_cases hxK : x.1 ∈ K
      · rw [inr_of_mem τ x hxK] at hxz
        cases hxz
      · rw [inr_of_notMem τ x hxK] at hxz
        exact ⟨⟨x, x.2, hxK⟩, hx, Sum.inl.inj hxz⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨_, hy, inr_of_notMem τ _ y.2.2⟩
  · rwa [preimage_image_eq B h]

/-- The glued space is locally homeomorphic to `M`. -/
theorem isLocalHomeomorph_proj (hf : IsLocalHomeomorph f) (hK : IsClosed K) (hT : IsOpen T)
    (hKT : K ⊆ T) (hτ : ∀ x, f (τ x) = x) : IsLocalHomeomorph (proj τ f) := by
  have h1 : IsLocalHomeomorphOn (proj τ f) (inl τ '' univ) :=
    IsLocalHomeomorphOn.of_comp_right hf.isLocalHomeomorphOn
      (isOpenEmbedding_inl hK).isLocalHomeomorph.isLocalHomeomorphOn
  have h2 : IsLocalHomeomorph (proj τ f ∘ inr τ) := by
    rw [show proj τ f ∘ inr τ = Subtype.val from funext (proj_inr hτ)]
    exact hT.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  have h3 : IsLocalHomeomorphOn (proj τ f) (inr τ '' univ) :=
    h2.isLocalHomeomorphOn.of_comp_right
      (isOpenEmbedding_inr hf hK hT hτ).isLocalHomeomorph.isLocalHomeomorphOn
  rw [image_univ] at h1 h3
  exact fun x => ((range_union_range (τ := τ) hKT).ge (mem_univ x)).elim (h1 x) (h3 x)

end CappedSpace
