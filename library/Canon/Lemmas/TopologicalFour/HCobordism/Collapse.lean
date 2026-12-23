/-
Collapsing finitely many disjoint compact pieces of a space to points.
-/
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Separation.Hausdorff

/-!
# Collapsing finitely many pieces

In the cancellation of hyperbolic summands a four-manifold `M` is recovered from a stabilisation
`X` of it by collapsing the cores of finitely many plumbed pairs of spheres, each to a point.
`TopologicalFour.HCobordism.IsCollapse C c` says that `c` is such a collapse: it is continuous,
onto, and two different points have one image exactly when they lie in one piece.  For compact `X`
the collapsed space is then determined up to a unique homeomorphism by the pieces.

## Main results

* `TopologicalFour.HCobordism.IsCollapse.exists_homeomorph`: two collapses of the same pieces.
* `TopologicalFour.HCobordism.IsCollapse.exists_homeomorph_map`: collapses of pieces carried
  into each other by a homeomorphism, with the homeomorphism off the pieces.
* `TopologicalFour.HCobordism.IsCollapse.isOpenEmbedding_restrict`: off the pieces a collapse
  is an open embedding.
-/

open Function Set Topology

namespace TopologicalFour.HCobordism

variable {X X' Y Y' Z : Type*} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y]
  [TopologicalSpace Y'] [TopologicalSpace Z] {ι ι' : Type*}

/-- `c` collapses each of the pieces `C i` to a point and is injective otherwise. -/
structure IsCollapse (C : ι → Set X) (c : X → Y) : Prop where
  /-- A collapse is continuous. -/
  continuous : Continuous c
  /-- A collapse is onto. -/
  surjective : Surjective c
  /-- Different points have one image exactly when they lie in one piece. -/
  eq_iff : ∀ x x', c x = c x' ↔ x = x' ∨ ∃ i, x ∈ C i ∧ x' ∈ C i

namespace IsCollapse

variable {C : ι → Set X} {c : X → Y} {c' : X → Y'}

/-- Two points of one piece have one image. -/
theorem apply_eq (h : IsCollapse C c) {i : ι} {x x' : X} (hx : x ∈ C i) (hx' : x' ∈ C i) :
    c x = c x' :=
  (h.eq_iff x x').2 (Or.inr ⟨i, hx, hx'⟩)

/-- A point off the pieces is the only one with its image. -/
theorem eq_of_apply_eq (h : IsCollapse C c) {x x' : X} (hx : x ∉ ⋃ i, C i) (he : c x = c x') :
    x = x' := by
  rcases (h.eq_iff x x').1 he with e | ⟨i, hi, -⟩
  · exact e
  · exact absurd (mem_iUnion.2 ⟨i, hi⟩) hx

/-- A map that is constant on every piece factors through a collapse. -/
theorem exists_factor [CompactSpace X] [T2Space Y] (h : IsCollapse C c) {f : X → Z}
    (hf : Continuous f) (hC : ∀ i, ∀ x ∈ C i, ∀ x' ∈ C i, f x = f x') :
    ∃ g : Y → Z, Continuous g ∧ g ∘ c = f := by
  have hq : IsQuotientMap c := h.continuous.isClosedMap.isQuotientMap h.continuous h.surjective
  have hfc : ∀ x x', c x = c x' → f x = f x' := fun x x' e => by
    rcases (h.eq_iff x x').1 e with rfl | ⟨i, hi, hi'⟩
    exacts [rfl, hC i x hi x' hi']
  refine ⟨f ∘ surjInv h.surjective, ?_, funext fun x => hfc _ _ (surjInv_eq h.surjective _)⟩
  refine hq.continuous_iff.2 (hf.congr fun x => ?_)
  exact (hfc _ _ (surjInv_eq h.surjective _)).symm

/-- A homeomorphism of the source carries a collapse to a collapse. -/
theorem comp_homeomorph (h : IsCollapse C c) (e : X' ≃ₜ X) :
    IsCollapse (fun i => e ⁻¹' C i) (c ∘ e) where
  continuous := h.continuous.comp e.continuous
  surjective := h.surjective.comp e.surjective
  eq_iff x x' := by simp [h.eq_iff, e.injective.eq_iff]

/-- A homeomorphism of the target carries a collapse to a collapse. -/
theorem homeomorph_comp (h : IsCollapse C c) (e : Y ≃ₜ Y') : IsCollapse C (e ∘ c) where
  continuous := e.continuous.comp h.continuous
  surjective := e.surjective.comp h.surjective
  eq_iff x x' := by simp [h.eq_iff]

/-- Only the family of the pieces matters, not the way in which it is indexed. -/
theorem congr_pieces (h : IsCollapse C c) {C' : ι' → Set X} (hle : ∀ i, ∃ j, C i ⊆ C' j)
    (hge : ∀ j, (C' j).Subsingleton ∨ ∃ i, C' j ⊆ C i) : IsCollapse C' c where
  continuous := h.continuous
  surjective := h.surjective
  eq_iff x x' := by
    rw [h.eq_iff]
    refine or_congr_right' fun hne => ⟨?_, ?_⟩
    · rintro ⟨i, hi, hi'⟩
      obtain ⟨j, hj⟩ := hle i
      exact ⟨j, hj hi, hj hi'⟩
    · rintro ⟨j, hj, hj'⟩
      rcases hge j with hs | ⟨i, hi⟩
      · exact absurd (hs hj hj') hne
      · exact ⟨i, hi hj, hi hj'⟩

/-- Two collapses of the same pieces of a compact space differ by a homeomorphism. -/
theorem exists_homeomorph [CompactSpace X] [T2Space Y] [T2Space Y'] (h : IsCollapse C c)
    (h' : IsCollapse C c') : ∃ e : Y ≃ₜ Y', ∀ x, e (c x) = c' x := by
  have hY : CompactSpace Y := h.surjective.compactSpace h.continuous
  obtain ⟨g, hg, hgc⟩ := h.exists_factor h'.continuous fun i x hx x' hx' => h'.apply_eq hx hx'
  have hi : Injective g := by
    intro y y' e
    obtain ⟨x, rfl⟩ := h.surjective y
    obtain ⟨x', rfl⟩ := h.surjective y'
    exact (h.eq_iff x x').2 ((h'.eq_iff x x').1
      (by rwa [← congrFun hgc x, ← congrFun hgc x']))
  have hs : Surjective g := fun y' => by
    obtain ⟨x, rfl⟩ := h'.surjective y'
    exact ⟨c x, congrFun hgc x⟩
  exact ⟨(isHomeomorph_iff_continuous_bijective.2 ⟨hg, hi, hs⟩).homeomorph g, congrFun hgc⟩

/-- A homeomorphism that carries the pieces of one collapse onto those of another descends to
the collapsed spaces. -/
theorem exists_homeomorph_map [CompactSpace X] [T2Space Y] [T2Space Y'] (h : IsCollapse C c)
    {C' : ι → Set X'} {d : X' → Y'} (h' : IsCollapse C' d) (e : X ≃ₜ X')
    (he : ∀ i, e '' C i = C' i) : ∃ g : Y ≃ₜ Y', ∀ x, g (c x) = d (e x) := by
  have hd : IsCollapse C (d ∘ e) := by
    have := h'.comp_homeomorph e
    simpa [← he, preimage_image_eq _ e.injective] using this
  exact h.exists_homeomorph hd

/-- Off the pieces a collapse is an open embedding. -/
theorem isOpenEmbedding_restrict [CompactSpace X] [T2Space Y] (h : IsCollapse C c) {U : Set X}
    (hU : IsOpen U) (hUC : Disjoint U (⋃ i, C i)) : IsOpenEmbedding fun x : U => c x := by
  have hq : IsQuotientMap c := h.continuous.isClosedMap.isQuotientMap h.continuous h.surjective
  have hpre : ∀ V ⊆ U, c ⁻¹' (c '' V) = V := fun V hV =>
    Subset.antisymm (fun x ⟨v, hv, he⟩ =>
      h.eq_of_apply_eq (disjoint_left.1 hUC (hV hv)) he ▸ hv) (subset_preimage_image c V)
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (h.continuous.comp continuous_subtype_val)
    (fun x x' e => Subtype.ext (h.eq_of_apply_eq (disjoint_left.1 hUC x.2) e)) fun V hV => ?_
  obtain ⟨W, hW, rfl⟩ := hV
  have himg : (fun x : U => c x) '' (Subtype.val ⁻¹' W) = c '' (U ∩ W) := by
    rw [show (fun x : U => c x) = c ∘ Subtype.val from rfl, image_comp,
      Subtype.image_preimage_coe]
  rw [himg, ← hq.isOpen_preimage, hpre _ inter_subset_left]
  exact hU.inter hW

end IsCollapse

end TopologicalFour.HCobordism
