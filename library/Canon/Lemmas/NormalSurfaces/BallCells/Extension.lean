/-
Bijections of closed sets extended over finite families of ball cells.
-/
import Canon.Lemmas.Topology.BallCuts

/-!
# Extension over ball cells

A cell is a ball with its rim on a closed set, meeting the closed set and the other cells in its
rim only.  A bijection of two closed sets, continuous on the first, which carries the rim of each
cell onto the rim of the corresponding one extends cell by cell, by coning.  Applied skeleton by
skeleton this gives homeomorphisms of spaces decomposed into balls in the same way.

## Main results

* `NormalSurfaces.exists_extend_ball`: one cell, between two spaces.
* `NormalSurfaces.exists_extend_cells`: a finite family of cells.
* `NormalSurfaces.exists_homeomorph_of_cells`: the homeomorphism when the cells cover.
-/

open Set Metric Topology BallCut

namespace NormalSurfaces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- An embedding carries a ball pair to a ball pair. -/
theorem isBallPair_image_of_isEmbedding {e : X → Y} (he : IsEmbedding e) {A T : Set X}
    (h : IsBallPair E A T) : IsBallPair E (e '' A) (e '' T) := by
  obtain ⟨a, ha⟩ := h
  have hi : IsEmbedding fun x : A => e x := he.comp .subtypeVal
  let u : A ≃ₜ (e '' A : Set Y) :=
    hi.toHomeomorph.trans (Homeomorph.setCongr (by rw [image_eq_range]))
  have hu : ∀ x : A, (u x : Y) = e x := fun x => rfl
  refine ⟨u.symm.trans a, fun y => ?_⟩
  obtain ⟨x, rfl⟩ := u.surjective y
  have hx : u.symm (u x) = x := u.symm_apply_apply x
  show (u x : Y) ∈ e '' T ↔ ‖(a (u.symm (u x)) : E)‖ = 1
  rw [hx, hu, he.injective.mem_set_image, ha]

/-- A bijection between the rims of two balls in Hausdorff spaces extends over the balls. -/
theorem exists_extend_ball [T2Space X] [T2Space Y] {A T : Set X} {A' T' : Set Y}
    (h : IsBallPair E A T) (h' : IsBallPair E A' T') {f : X → Y}
    (hf : ContinuousOn f (A ∩ T)) (hb : BijOn f (A ∩ T) (A' ∩ T')) :
    ∃ k : X → Y, ContinuousOn k A ∧ BijOn k A A' ∧ EqOn k f (A ∩ T) := by
  classical
  -- both balls are read in the disjoint union of the two spaces
  let f₀ : X ⊕ Y → X ⊕ Y := Sum.elim (fun x => Sum.inr (f x)) Sum.inr
  have hl : Function.Injective (Sum.inl : X → X ⊕ Y) := Sum.inl_injective
  have hr : Function.Injective (Sum.inr : Y → X ⊕ Y) := Sum.inr_injective
  have hAT : (Sum.inl '' A : Set (X ⊕ Y)) ∩ Sum.inl '' T = Sum.inl '' (A ∩ T) :=
    (image_inter hl).symm
  have hAT' : (Sum.inr '' A' : Set (X ⊕ Y)) ∩ Sum.inr '' T' = Sum.inr '' (A' ∩ T') :=
    (image_inter hr).symm
  have hf₀ : ContinuousOn f₀ (Sum.inl '' A ∩ Sum.inl '' T) := by
    rw [hAT]
    exact (IsEmbedding.inl.isInducing.continuousOn_image_iff).2
        (continuous_inr.comp_continuousOn hf)
  have hb₀ : BijOn f₀ (Sum.inl '' A ∩ Sum.inl '' T) (Sum.inr '' A' ∩ Sum.inr '' T') := by
    rw [hAT, hAT']
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨f x, hb.mapsTo hx, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
      exact congrArg Sum.inl (hb.injOn hx hy (hr hxy))
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, hx, rfl⟩ := hb.surjOn hy
      exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  obtain ⟨k₀, hk₀, hkb, hke⟩ := exists_extend
    (isBallPair_image_of_isEmbedding .inl h) (isBallPair_image_of_isEmbedding .inr h') hf₀ hb₀
  let k : X → Y := fun x => Sum.elim (fun _ => f x) id (k₀ (Sum.inl x))
  have hk : ∀ x ∈ A, k₀ (Sum.inl x) = Sum.inr (k x) := fun x hx => by
    obtain ⟨y, -, hy⟩ := hkb.mapsTo (mem_image_of_mem Sum.inl hx)
    simp [k, ← hy]
  refine ⟨k, ?_, ⟨fun x hx => ?_, fun x hx y hy hxy => ?_, fun y hy => ?_⟩, fun x hx => ?_⟩
  · have h1 : ContinuousOn (k₀ ∘ Sum.inl) A :=
      hk₀.comp continuous_inl.continuousOn (mapsTo_image _ _)
    exact (IsEmbedding.inr.isInducing.continuousOn_iff).2 (h1.congr fun x hx => (hk x hx).symm)
  · have h1 := hkb.mapsTo (mem_image_of_mem Sum.inl hx)
    rwa [hk x hx, hr.mem_set_image] at h1
  · exact hl (hkb.injOn (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
      (by rw [hk x hx, hk y hy, hxy]))
  · obtain ⟨_, ⟨x, hx, rfl⟩, hxy⟩ := hkb.surjOn (mem_image_of_mem Sum.inr hy)
    exact ⟨x, hx, hr (by rw [← hk x hx, hxy])⟩
  · apply hr
    rw [← hk x hx.1, hke ⟨mem_image_of_mem _ hx.1, mem_image_of_mem _ hx.2⟩]
    rfl

/-- **Extension over a finite family of cells.**  The cells `B i`, with rims `R i`, meet the
closed set `A` and one another only in their rims, and so do the cells `B' i` with `A'`.  A
bijection of `A` onto `A'`, continuous on `A`, that carries each rim onto the corresponding one
extends to a bijection of `A ∪ ⋃ i, B i` onto `A' ∪ ⋃ i, B' i`, continuous there, which carries
each cell onto the corresponding one. -/
theorem exists_extend_cells {ι : Type*} [Finite ι] [T2Space X] [T2Space Y]
    {A : Set X} {A' : Set Y} (hA : IsClosed A) {B R : ι → Set X} {B' R' : ι → Set Y}
    (hB : ∀ i, IsBallPair E (B i) (R i)) (hB' : ∀ i, IsBallPair E (B' i) (R' i))
    (hR : ∀ i, B i ∩ A = B i ∩ R i) (hR' : ∀ i, B' i ∩ A' = B' i ∩ R' i)
    (hd : Pairwise fun i j => B i ∩ B j ⊆ A) (hd' : Pairwise fun i j => B' i ∩ B' j ⊆ A')
    {f : X → Y} (hf : ContinuousOn f A) (hb : BijOn f A A')
    (hfR : ∀ i, f '' (B i ∩ R i) = B' i ∩ R' i) :
    ∃ F : X → Y, ContinuousOn F (A ∪ ⋃ i, B i) ∧ BijOn F (A ∪ ⋃ i, B i) (A' ∪ ⋃ i, B' i) ∧
      EqOn F f A ∧ ∀ i, F '' B i = B' i := by
  classical
  have hsub : ∀ i, B i ∩ R i ⊆ A := fun i => (hR i).symm.subset.trans inter_subset_right
  choose k hkc hkb hke using fun i => exists_extend_ball (hB i) (hB' i)
    (hf.mono (hsub i)) ⟨mapsTo_iff_image_subset.2 (hfR i).subset, hb.injOn.mono (hsub i),
      (hfR i).superset⟩
  let F : X → Y := fun x =>
    if x ∈ A then f x else if h : ∃ i, x ∈ B i then k h.choose x else f x
  have hFA : EqOn F f A := fun x hx => if_pos hx
  have hFB : ∀ i, EqOn F (k i) (B i) := by
    intro i x hx
    by_cases hxA : x ∈ A
    · rw [hFA hxA, hke i ((hR i).subset ⟨hx, hxA⟩)]
    · have h : ∃ j, x ∈ B j := ⟨i, hx⟩
      have hj : h.choose = i := by
        by_contra hne
        exact hxA (hd hne ⟨h.choose_spec, hx⟩)
      simp only [F, if_neg hxA, dif_pos h, hj]
  have hFi : ∀ i, F '' B i = B' i := fun i => (hFB i).image_eq.trans (hkb i).image_eq
  -- a point of a cell off the closed set goes off the closed set
  have hoff : ∀ i, ∀ x ∈ B i, F x ∈ A' → x ∈ A := by
    intro i x hx hxA'
    have h1 : F x ∈ B' i ∩ R' i :=
      (hR' i).subset ⟨(hFi i).subset (mem_image_of_mem F hx), hxA'⟩
    obtain ⟨y, hy, hyx⟩ := (hfR i).superset h1
    rw [hFB i hx, ← hke i hy] at hyx
    exact (hkb i).injOn hy.1 hx hyx ▸ hsub i hy
  refine ⟨F, ?_, ⟨?_, ?_, ?_⟩, hFA, hFi⟩
  · refine (hf.congr hFA).union_of_isClosed ?_ hA
      (isClosed_iUnion_of_finite fun i => (hB i).isClosed)
    exact (locallyFinite_of_finite B).continuousOn_iUnion (fun i => (hB i).isClosed)
      fun i => (hkc i).congr (hFB i)
  · rintro x (hx | hx)
    · exact .inl (hFA hx ▸ hb.mapsTo hx)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      exact .inr (mem_iUnion.2 ⟨i, (hFi i).subset (mem_image_of_mem F hi)⟩)
  · intro x hx y hy hxy
    have key : ∀ z ∈ A ∪ ⋃ i, B i, F z ∈ A' → z ∈ A := fun z hz hzA' =>
      hz.elim id fun h => (mem_iUnion.1 h).elim fun i hi => hoff i z hi hzA'
    by_cases hFx : F x ∈ A'
    · have hxA := key x hx hFx
      have hyA := key y hy (hxy ▸ hFx)
      rw [hFA hxA, hFA hyA] at hxy
      exact hb.injOn hxA hyA hxy
    · have hxA : x ∉ A := fun h => hFx (hFA h ▸ hb.mapsTo h)
      have hyA : y ∉ A := fun h => hFx (hxy ▸ hFA h ▸ hb.mapsTo h)
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hx.resolve_left hxA)
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hy.resolve_left hyA)
      obtain rfl : i = j := by
        by_contra hne
        exact hFx (hd' hne ⟨(hFi i).subset (mem_image_of_mem F hi),
          (hFi j).subset (hxy ▸ mem_image_of_mem F hj)⟩)
      rw [hFB i hi, hFB i hj] at hxy
      exact (hkb i).injOn hi hj hxy
  · rintro y (hy | hy)
    · obtain ⟨x, hx, rfl⟩ := hb.surjOn hy
      exact ⟨x, .inl hx, hFA hx⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hy
      obtain ⟨x, hx, rfl⟩ := (hFi i).superset hi
      exact ⟨x, .inr (mem_iUnion.2 ⟨i, hx⟩), rfl⟩

/-- **Spaces built from a closed set by corresponding cells are homeomorphic.**  If in addition
the closed set and the cells cover both spaces and the first space is compact, the extension is a
homeomorphism. -/
theorem exists_homeomorph_of_cells {ι : Type*} [Finite ι] [T2Space X] [CompactSpace X]
    [T2Space Y] {A : Set X} {A' : Set Y} (hA : IsClosed A) {B R : ι → Set X}
    {B' R' : ι → Set Y}
    (hB : ∀ i, IsBallPair E (B i) (R i)) (hB' : ∀ i, IsBallPair E (B' i) (R' i))
    (hR : ∀ i, B i ∩ A = B i ∩ R i) (hR' : ∀ i, B' i ∩ A' = B' i ∩ R' i)
    (hd : Pairwise fun i j => B i ∩ B j ⊆ A) (hd' : Pairwise fun i j => B' i ∩ B' j ⊆ A')
    (hcov : A ∪ ⋃ i, B i = univ) (hcov' : A' ∪ ⋃ i, B' i = univ)
    {f : X → Y} (hf : ContinuousOn f A) (hb : BijOn f A A')
    (hfR : ∀ i, f '' (B i ∩ R i) = B' i ∩ R' i) :
    ∃ e : X ≃ₜ Y, EqOn e f A ∧ ∀ i, e '' B i = B' i := by
  obtain ⟨F, hFc, hFb, hFA, hFB⟩ := exists_extend_cells hA hB hB' hR hR' hd hd' hf hb hfR
  rw [hcov, hcov'] at hFb
  rw [hcov, continuousOn_univ] at hFc
  exact ⟨hFc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F (bijOn_univ.1 hFb)), hFA, hFB⟩

end NormalSurfaces
