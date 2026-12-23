/-
Two embedded closed discs with the same boundary circle in a closed surface.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.PunctureDisc
import Canon.Lemmas.Surface.MarkedDisc
import Canon.Lemmas.Surface.TypeGenus
import Canon.Lemmas.Surface.TypeUnion

/-!
# Two discs with one boundary circle

Let `f` and `f'` be two embeddings of the closed unit disc into a closed surface `Sbar` which
have the same boundary circle and different images.  Then the two discs meet in the circle only,
their union is all of `Sbar`, and `Sbar` is a sphere: its genus is `0`.

The open discs are open by invariance of domain and connected, so each of them lies inside the
other open disc or misses the other closed disc; as the images differ, the closed discs meet in
the common circle.  Their union is then a closed surface of genus `0`
(`Surface.IsOfType.union_of_inter_eq_range`), open in `Sbar` by invariance of domain and
compact, hence everything.

## Main results

* `Surface.IsOfType.inter_range_eq_of_discs`: the two discs meet in their common circle.
* `Surface.IsOfType.eq_zero_and_union_eq_univ_of_discs`: the genus is `0` and the discs cover
  the surface.
-/

open Set Metric Topology

namespace Surface

variable {Sbar : Type*} [TopologicalSpace Sbar] {g : ℕ}

/-- The open unit disc, as a subset of the closed unit disc, is connected. -/
theorem isConnected_setOf_norm_lt_one :
    IsConnected {z : ↥(closedBall (0 : ℂ) 1) | ‖(z : ℂ)‖ < 1} := by
  have hsub : ball (0 : ℂ) 1 ⊆ closedBall (0 : ℂ) 1 := ball_subset_closedBall
  have h2 : {z : ↥(closedBall (0 : ℂ) 1) | ‖(z : ℂ)‖ < 1} =
      ((↑) : ↥(closedBall (0 : ℂ) 1) → ℂ) ⁻¹' ball (0 : ℂ) 1 := by
    ext z
    simp
  refine ⟨⟨⟨0, mem_closedBall_self zero_le_one⟩, by simp⟩, ?_⟩
  rw [h2, ← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
    inter_eq_right.2 hsub]
  exact (convex_ball (0 : ℂ) 1).isPreconnected

omit [TopologicalSpace Sbar] in
/-- The image of the closed disc under a map is the union of the images of the open disc and of
the circle. -/
theorem range_eq_image_lt_union_image_eq (f : ↥(closedBall (0 : ℂ) 1) → Sbar) :
    range f = f '' {z | ‖(z : ℂ)‖ < 1} ∪ f '' {z | ‖(z : ℂ)‖ = 1} := by
  rw [← image_union, ← image_univ]
  congr 1
  ext z
  simp only [mem_univ, mem_union, true_iff]
  exact lt_or_eq_of_le (mem_closedBall_zero_iff.1 z.2)

/-- Two embedded closed discs of a closed surface with the same boundary circle and different
images meet in this circle only. -/
theorem IsOfType.inter_range_eq_of_discs (hbar : IsOfType Sbar g 0 0)
    {f f' : ↥(closedBall (0 : ℂ) 1) → Sbar} (hf : IsEmbedding f) (hf' : IsEmbedding f')
    (hC : f '' {z | ‖(z : ℂ)‖ = 1} = f' '' {z | ‖(z : ℂ)‖ = 1}) (hne : range f ≠ range f') :
    range f ∩ range f' = f '' {z | ‖(z : ℂ)‖ = 1} := by
  have := hbar.t2Space
  have := hbar.compactSpace
  have hU : IsOpen (f '' {z | ‖(z : ℂ)‖ < 1}) := Skein.KCF.isOpen_image_ball hbar hf
  have hU' : IsOpen (f' '' {z | ‖(z : ℂ)‖ < 1}) := Skein.KCF.isOpen_image_ball hbar hf'
  have hcl : IsClosed (range f) := (isCompact_range hf.continuous).isClosed
  have hcl' : IsClosed (range f') := (isCompact_range hf'.continuous).isClosed
  have hUc : IsPreconnected (f '' {z | ‖(z : ℂ)‖ < 1}) :=
    (isConnected_setOf_norm_lt_one.image f hf.continuous.continuousOn).isPreconnected
  have hUc' : IsPreconnected (f' '' {z | ‖(z : ℂ)‖ < 1}) :=
    (isConnected_setOf_norm_lt_one.image f' hf'.continuous.continuousOn).isPreconnected
  -- an open disc misses its boundary circle
  have hdisj : ∀ {h : ↥(closedBall (0 : ℂ) 1) → Sbar}, Function.Injective h →
      Disjoint (h '' {z | ‖(z : ℂ)‖ < 1}) (h '' {z | ‖(z : ℂ)‖ = 1}) := by
    intro h hh
    rw [disjoint_image_iff hh, disjoint_left]
    intro z hz hz'
    exact (ne_of_lt hz) hz'
  -- each open disc lies in the other open disc or misses the other closed disc
  have hdich : f '' {z | ‖(z : ℂ)‖ < 1} ⊆ f' '' {z | ‖(z : ℂ)‖ < 1} ∨
      f '' {z | ‖(z : ℂ)‖ < 1} ⊆ (range f')ᶜ := by
    refine hUc.subset_or_subset hU' hcl'.isOpen_compl ?_ ?_
    · rw [disjoint_compl_right_iff_subset]
      exact image_subset_range _ _
    · intro x hx
      by_cases hx' : x ∈ range f'
      · rw [range_eq_image_lt_union_image_eq f'] at hx'
        rcases hx' with hx' | hx'
        · exact Or.inl hx'
        · exact absurd (hC ▸ hx') (disjoint_left.1 (hdisj hf.injective) hx)
      · exact Or.inr hx'
  have hdich' : f' '' {z | ‖(z : ℂ)‖ < 1} ⊆ f '' {z | ‖(z : ℂ)‖ < 1} ∨
      f' '' {z | ‖(z : ℂ)‖ < 1} ⊆ (range f)ᶜ := by
    refine hUc'.subset_or_subset hU hcl.isOpen_compl ?_ ?_
    · rw [disjoint_compl_right_iff_subset]
      exact image_subset_range _ _
    · intro x hx
      by_cases hx' : x ∈ range f
      · rw [range_eq_image_lt_union_image_eq f] at hx'
        rcases hx' with hx' | hx'
        · exact Or.inl hx'
        · exact absurd (hC ▸ hx') (disjoint_left.1 (hdisj hf'.injective) hx)
      · exact Or.inr hx'
  have hne0 : (f '' {z | ‖(z : ℂ)‖ < 1}).Nonempty :=
    isConnected_setOf_norm_lt_one.nonempty.image f
  have hne0' : (f' '' {z | ‖(z : ℂ)‖ < 1}).Nonempty :=
    isConnected_setOf_norm_lt_one.nonempty.image f'
  rcases hdich with h | h
  · rcases hdich' with h' | h'
    · exact absurd (by rw [range_eq_image_lt_union_image_eq f,
        range_eq_image_lt_union_image_eq f', hC, h.antisymm h']) hne
    · obtain ⟨x, hx⟩ := hne0
      exact absurd (image_subset_range _ _ hx) (h' (h hx))
  · rw [range_eq_image_lt_union_image_eq f, union_inter_distrib_right]
    have h1 : f '' {z | ‖(z : ℂ)‖ < 1} ∩ range f' = ∅ :=
      disjoint_iff_inter_eq_empty.1 (subset_compl_iff_disjoint_right.1 h)
    have h2 : f '' {z | ‖(z : ℂ)‖ = 1} ⊆ range f' := hC ▸ image_subset_range _ _
    rw [h1, empty_union, inter_eq_left.2 h2]

/-- **Two discs with one boundary circle.**  If two embedded closed discs of a closed surface of
genus `g` have the same boundary circle and different images, then `g = 0` and the two discs
cover the surface. -/
theorem IsOfType.eq_zero_and_union_eq_univ_of_discs (hbar : IsOfType Sbar g 0 0)
    {f f' : ↥(closedBall (0 : ℂ) 1) → Sbar} (hf : IsEmbedding f) (hf' : IsEmbedding f')
    (hC : f '' {z | ‖(z : ℂ)‖ = 1} = f' '' {z | ‖(z : ℂ)‖ = 1}) (hne : range f ≠ range f') :
    g = 0 ∧ range f ∪ range f' = univ := by
  have := hbar.t2Space
  have := hbar.compactSpace
  have := hbar.connectedSpace
  have hAB := hbar.inter_range_eq_of_discs hf hf' hC hne
  -- the common circle, parametrised
  set γ : Circle → Sbar := fun z => f (circlePoint z) with hγdef
  have hγ : Continuous γ := hf.continuous.comp (by
    unfold circlePoint
    exact Continuous.subtype_mk continuous_subtype_val _)
  have hγi : Function.Injective γ := fun z z' h => by
    have h1 : circlePoint z = circlePoint z' := hf.injective h
    have h2 : ((circlePoint z : ↥(closedBall (0 : ℂ) 1)) : ℂ) = circlePoint z' := by rw [h1]
    exact Circle.ext h2
  have hrange : range γ = f '' {z | ‖(z : ℂ)‖ = 1} := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨circlePoint z, Circle.norm_coe z, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨⟨(w : ℂ), mem_sphere_zero_iff_norm.2 hw⟩, rfl⟩
  -- the two discs as surfaces with one boundary circle
  have hA : IsOfType ↥(range f) 0 (0 + 1) 0 :=
    isOfType_closedBall_complex.of_homeomorph hf.toHomeomorph
  have hB : IsOfType ↥(range f') 0 (0 + 1) 0 :=
    isOfType_closedBall_complex.of_homeomorph hf'.toHomeomorph
  have hnp : ∀ {h : ↥(closedBall (0 : ℂ) 1) → Sbar} (hh : IsEmbedding h) (x : ↥(range h)),
      (x : Sbar) ∈ h '' {z | ‖(z : ℂ)‖ = 1} → ¬ IsPlanarAt x := by
    rintro h hh ⟨_, _⟩ ⟨w, hw, rfl⟩
    have h1 : (⟨h w, mem_range_self w⟩ : ↥(range h)) = hh.toHomeomorph w := rfl
    rw [h1, isPlanarAt_homeomorph_iff]
    exact (not_isPlanarAt_closedBall_iff w).2 hw
  have hU : IsOfType ↥(range f ∪ range f') (0 + 0) (0 + 0) 0 :=
    IsOfType.union_of_inter_eq_range hA hB hγ hγi (hAB.trans hrange.symm)
      (fun x hx => hnp hf x (hrange ▸ hx)) (fun x hx => hnp hf' x (hC ▸ hrange ▸ hx))
  -- the union is open and closed
  have hopen : IsOpen (range f ∪ range f') := by
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := rfl
    have hmap : IsOpenMap ((↑) : ↥(range f ∪ range f') → Sbar) :=
      Brouwer.isOpenMap_of_continuous_of_injective hdim continuous_id Function.injective_id
        (fun p => hU.isPlanarAt p) (fun q => hbar.isPlanarAt q) continuous_subtype_val
        Subtype.val_injective
    have h1 := hmap.isOpen_range
    rwa [Subtype.range_coe] at h1
  have hclosed : IsClosed (range f ∪ range f') :=
    ((isCompact_range hf.continuous).union (isCompact_range hf'.continuous)).isClosed
  have huniv : range f ∪ range f' = univ :=
    IsClopen.eq_univ ⟨hclosed, hopen⟩ ((range_nonempty f).mono subset_union_left)
  refine ⟨?_, huniv⟩
  have hS : IsOfType Sbar (0 + 0) (0 + 0) 0 :=
    hU.of_homeomorph ((Homeomorph.setCongr huniv).trans (Homeomorph.Set.univ Sbar))
  exact hbar.genus_unique hS

end Surface
