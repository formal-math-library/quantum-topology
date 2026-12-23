/-
The parts of an edge gluing that are open and closed, as summands of the two surfaces.
-/
import Canon.Lemmas.Skein.TangleSummand
import Canon.Lemmas.Surface.EdgeGluingCut
import Canon.Lemmas.Manifold.Orientation.Opens

/-!
# Open and closed parts of an edge gluing

Let `pr : S₀ → S` glue the boundary edges `a` and `b` of the surface `S₀`.  A part `X` of `S₀`
that is both open and closed and contains the two edges is saturated for `pr`, and so is a part
`Y` of this kind that does not meet the edges; their images are both open and closed in `S`,
and `pr` has a smooth inverse on the image of `Y`.  So `S₀` is the disjoint union of `X` and
its complement `Y`, the glued surface `S` is the disjoint union of the image of `X`, which is
`X` with its two edges glued, and of a copy of `Y`: the four inclusions are inclusions of
summands (`Skein.IsSummand`).  The part that matters is the union of the components of `S₀`
that meet the two edges.

## Main statements

* `Skein.isClopen_setOf_connectedComponent_inter_nonempty`: in a locally connected space, the
  union of the components that meet a given set is both open and closed.
* `Skein.exists_isSummand_subtypeVal`: a non-empty open and closed subset of an oriented
  manifold is a summand.
* `Surface.IsEdgeGluing.isClopen_image_of_subset`,
  `Surface.IsEdgeGluing.isClopen_image_of_disjoint`: the images of the open and closed parts.
* `Surface.IsEdgeGluing.exists_isSummand_of_disjoint`: a non-empty open and closed part of
  `S₀` off the two edges is a summand of the glued surface.
* `Surface.IsEdgeGluing.isCompl_image`: the images of two complementary parts, one of which
  contains the edges, are complementary.
-/

open scoped Manifold ContDiff Topology
open Set Function TopologicalSpace

universe u

namespace Skein

/-- In a locally connected space, the points whose connected component meets a given set form
a set that is both open and closed: this set and its complement are unions of components. -/
theorem isClopen_setOf_connectedComponent_inter_nonempty {α : Type*} [TopologicalSpace α]
    [LocallyConnectedSpace α] (A : Set α) :
    IsClopen {x | (connectedComponent x ∩ A).Nonempty} := by
  have key : ∀ x z, z ∈ connectedComponent x →
      ((connectedComponent z ∩ A).Nonempty ↔ (connectedComponent x ∩ A).Nonempty) :=
    fun x z hz => by rw [connectedComponent_eq hz]
  constructor
  · rw [← isOpen_compl_iff]
    refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    exact Filter.mem_of_superset (isOpen_connectedComponent.mem_nhds mem_connectedComponent)
      fun z hz hzA => hx ((key x z hz).1 hzA)
  · refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    exact Filter.mem_of_superset (isOpen_connectedComponent.mem_nhds mem_connectedComponent)
      fun z hz => (key x z hz).2 hx

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]

open Classical in
/-- A map into an open subset `X` of a manifold that is given by a smooth map on a set `C`
which is both open and closed, and is constant off `C`, is smooth. -/
theorem contMDiff_dite_of_isClopen {C : Set M} (hC : IsClopen C) {s : M → N}
    (hs : ContMDiffOn I I ∞ s C) (X : Opens N) (hsX : ∀ z ∈ C, s z ∈ X) (x₀ : X) :
    ContMDiff I I ∞ fun z => if hz : z ∈ C then (⟨s z, hsX z hz⟩ : X) else x₀ := by
  intro z
  rw [← ContMDiffAt.subtypeVal_comp_iff]
  by_cases hz : z ∈ C
  · refine (hs.contMDiffAt (hC.isOpen.mem_nhds hz)).congr_of_eventuallyEq ?_
    filter_upwards [hC.isOpen.mem_nhds hz] with w hw
    simp only [comp_apply, dif_pos hw]
  · refine (contMDiffAt_const (c := (x₀ : N))).congr_of_eventuallyEq ?_
    filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hz] with w hw
    simp only [comp_apply, dif_neg (show w ∉ C from hw)]

variable [IsManifold I ∞ M]

/-- **An open and closed subset is a summand.**  The inclusion of a non-empty subset of an
oriented manifold that is both open and closed, with the restricted orientation, is the
inclusion of a summand: a retraction sends the complement to a point of the subset. -/
theorem exists_isSummand_subtypeVal (o : Manifold.Orientation I M) (X : Opens M)
    (hX : IsClosed (X : Set M)) (hne : (X : Set M).Nonempty) :
    ∃ r : M → X, IsSummand (o.restrictOpens X) o (Subtype.val : X → M) r := by
  classical
  obtain ⟨x₀, hx₀⟩ := hne
  have hC : IsClopen (X : Set M) := ⟨hX, X.isOpen⟩
  refine ⟨fun z => if hz : z ∈ (X : Set M) then (⟨id z, hz⟩ : X) else ⟨x₀, hx₀⟩,
    contMDiff_subtype_val,
    contMDiff_dite_of_isClopen hC contMDiff_id.contMDiffOn X (fun _ hz => hz) ⟨x₀, hx₀⟩,
    fun x => ?_, ?_, o.restrictOpens_preserves X, fun x hx => ?_⟩
  · rw [dif_pos (show (x : M) ∈ (X : Set M) from x.2)]
    rfl
  · rw [Subtype.range_coe]
    exact hC
  · rw [ModelWithCorners.boundary_open] at hx
    exact hx

end Skein

namespace Surface.IsEdgeGluing

section General

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] {H₀ : Type*}
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀} {S₀ : Type u} [TopologicalSpace S₀]
  [ChartedSpace H₀ S₀] [IsManifold I₀ ∞ S₀]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S]
  {o₀ : Manifold.Orientation I₀ S₀} {o : Manifold.Orientation I S} {a b : Set S₀} {pr : S₀ → S}

/-- A subset of `S₀` that contains the two glued edges is saturated for the projection. -/
theorem preimage_image_of_subset (h : IsEdgeGluing o₀ o a b pr) {X : Set S₀}
    (hab : a ∪ b ⊆ X) : pr ⁻¹' (pr '' X) = X := by
  refine Subset.antisymm ?_ (subset_preimage_image pr X)
  rintro z ⟨x, hx, hxz⟩
  rcases h.eq_or_mem_of_eq hxz with h' | h' | h'
  · exact h' ▸ hx
  · exact hab (Or.inr h'.2)
  · exact hab (Or.inl h'.2)

/-- A subset of `S₀` that does not meet the two glued edges is saturated for the projection. -/
theorem preimage_image_of_disjoint (h : IsEdgeGluing o₀ o a b pr) {Y : Set S₀}
    (hd : Disjoint Y (a ∪ b)) : pr ⁻¹' (pr '' Y) = Y := by
  refine Subset.antisymm ?_ (subset_preimage_image pr Y)
  rintro z ⟨y, hy, hyz⟩
  rcases h.eq_or_mem_of_eq hyz with h' | h' | h'
  · exact h' ▸ hy
  · exact absurd (Or.inl h'.1) (Set.disjoint_left.1 hd hy)
  · exact absurd (Or.inr h'.1) (Set.disjoint_left.1 hd hy)

/-- The image of a part of `S₀` that is both open and closed and contains the two glued edges
is both open and closed in the glued surface. -/
theorem isClopen_image_of_subset (h : IsEdgeGluing o₀ o a b pr) {X : Set S₀} (hX : IsClopen X)
    (hab : a ∪ b ⊆ X) : IsClopen (pr '' X) := by
  constructor
  · rw [← h.isQuotientMap.isClosed_preimage, h.preimage_image_of_subset hab]
    exact hX.isClosed
  · rw [← h.isQuotientMap.isOpen_preimage, h.preimage_image_of_subset hab]
    exact hX.isOpen

/-- The image of a part of `S₀` that is both open and closed and does not meet the two glued
edges is both open and closed in the glued surface. -/
theorem isClopen_image_of_disjoint (h : IsEdgeGluing o₀ o a b pr) {Y : Set S₀}
    (hY : IsClopen Y) (hd : Disjoint Y (a ∪ b)) : IsClopen (pr '' Y) := by
  constructor
  · rw [← h.isQuotientMap.isClosed_preimage, h.preimage_image_of_disjoint hd]
    exact hY.isClosed
  · rw [← h.isQuotientMap.isOpen_preimage, h.preimage_image_of_disjoint hd]
    exact hY.isOpen

/-- The images of two complementary parts of `S₀`, one of which contains the two glued edges,
are complementary in the glued surface. -/
theorem isCompl_image (h : IsEdgeGluing o₀ o a b pr) {X Y : Set S₀} (hXY : IsCompl X Y)
    (hab : a ∪ b ⊆ X) : IsCompl (pr '' X) (pr '' Y) := by
  refine ⟨Set.disjoint_left.2 ?_, codisjoint_iff.2 ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    have hyX : y ∈ pr ⁻¹' (pr '' X) := ⟨x, hx, hyx.symm⟩
    rw [h.preimage_image_of_subset hab] at hyX
    exact Set.disjoint_left.1 hXY.disjoint hyX hy
  · change pr '' X ∪ pr '' Y = univ
    rw [← image_union]
    change pr '' (X ⊔ Y) = univ
    rw [hXY.sup_eq_top, top_eq_univ, image_univ, h.isQuotientMap.surjective.range_eq]

end General

variable {n : ℕ} [NeZero n] {S₀ : Type u} [TopologicalSpace S₀]
  [ChartedSpace (EuclideanHalfSpace n) S₀] [IsManifold (𝓡∂ n) ∞ S₀] {S : Type*}
  [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace n) S] [IsManifold (𝓡∂ n) ∞ S]
  {o₀ : Manifold.Orientation (𝓡∂ n) S₀} {o : Manifold.Orientation (𝓡∂ n) S} {a b : Set S₀}
  {pr : S₀ → S}

/-- **An untouched part is a summand of the glued surface.**  Let `pr : S₀ → S` glue the
boundary edges `a` and `b` of `S₀`, and let `Y` be a non-empty part of `S₀` that is both open
and closed and does not meet the two edges.  Then the restriction of `pr` to `Y` is the
inclusion of a summand of `S`: its retraction is the smooth inverse of `pr` on the image of
`Y`, and sends the rest of `S` to a point of `Y`. -/
theorem exists_isSummand_of_disjoint (h : IsEdgeGluing o₀ o a b pr) (Y : Opens S₀)
    (hY : IsClosed (Y : Set S₀)) (hd : Disjoint (Y : Set S₀) (a ∪ b))
    (hne : (Y : Set S₀).Nonempty) :
    ∃ r : S → Y, Skein.IsSummand (o₀.restrictOpens Y) o (fun y : Y => pr y) r := by
  classical
  obtain ⟨y₀, hy₀⟩ := hne
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hC : IsClopen (pr '' (Y : Set S₀)) := h.isClopen_image_of_disjoint ⟨hY, Y.isOpen⟩ hd
  obtain ⟨sa, -, hsa, -, hsm, -, -⟩ := h.exists_sections
  have hoff : ∀ y ∈ (Y : Set S₀), pr y ∉ pr '' a := fun y hy hya => by
    have hy' : y ∈ pr ⁻¹' (pr '' a) := hya
    rw [h.preimage_image_left] at hy'
    exact Set.disjoint_left.1 hd hy hy'
  have hsec : ∀ y ∈ (Y : Set S₀), sa (pr y) = y := fun y hy => by
    rcases h.eq_or_mem_of_eq (hsa (pr y)).1 with h' | h' | h'
    · exact h'
    · exact absurd (Or.inr h'.2) (Set.disjoint_left.1 hd hy)
    · exact absurd (Or.inl h'.2) (Set.disjoint_left.1 hd hy)
  have hsY : ∀ z ∈ pr '' (Y : Set S₀), sa z ∈ Y := by
    rintro _ ⟨y, hy, rfl⟩
    rw [hsec y hy]
    exact hy
  have hsmY : ContMDiffOn (𝓡∂ n) (𝓡∂ n) ∞ sa (pr '' (Y : Set S₀)) :=
    hsm.mono (by
      rintro _ ⟨y, hy, rfl⟩
      exact hoff y hy)
  refine ⟨fun z => if hz : z ∈ pr '' (Y : Set S₀) then (⟨sa z, hsY z hz⟩ : Y) else ⟨y₀, hy₀⟩,
    h.contMDiff.comp contMDiff_subtype_val,
    Skein.contMDiff_dite_of_isClopen hC hsmY Y hsY ⟨y₀, hy₀⟩, fun y => ?_, ?_, ?_,
    fun y hy => ?_⟩
  · rw [dif_pos (show pr y ∈ pr '' (Y : Set S₀) from mem_image_of_mem pr y.2)]
    exact Subtype.ext (hsec y y.2)
  · have hr : (range fun y : Y => pr y) = pr '' (Y : Set S₀) := by
      ext z
      constructor
      · rintro ⟨y, rfl⟩
        exact ⟨y, y.2, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨⟨y, hy⟩, rfl⟩
    rw [hr]
    exact hC
  · exact Manifold.Orientation.Preserves.comp h.2.2.2.2.1 (o₀.restrictOpens_preserves Y)
      (h.contMDiff.mdifferentiable hn) (contMDiff_subtype_val.mdifferentiable (n := ∞) hn)
  · rw [ModelWithCorners.boundary_open] at hy
    exact ((h.mem_boundary_iff y).1 hy).resolve_left (hoff y y.2)

end Surface.IsEdgeGluing
