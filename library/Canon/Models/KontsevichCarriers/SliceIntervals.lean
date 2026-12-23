import Canon.Models.KontsevichCarriers.TangentImages

noncomputable section

open Set

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace KontsevichCarriers

/-- The start of the piece is the point of `f` at `s`, lowered by `a`. -/
theorem cutPiece_zero (f : ℝ → ℝ³) (a s t : ℝ) : cutPiece f a s t 0 = f s - !₂[0, 0, a] := by
  simp [cutPiece, affineOnto]

/-- The end of the piece is the point of `f` at `t`, lowered by `a`. -/
theorem cutPiece_one (f : ℝ → ℝ³) (a s t : ℝ) : cutPiece f a s t 1 = f t - !₂[0, 0, a] := by
  simp [cutPiece, affineOnto]

/-- The oriented image of a slice tangle made of cut pieces and lowered circles is the union of
the oriented images of the original curves on their intervals, lowered by `a`. -/
theorem SliceTangle.orientedImage_of_pieces {X : TangleSkeleton} (S : SliceTangle X) (a : ℝ)
    (f : Fin X.arcs → ℝ → ℝ³) (s t : Fin X.arcs → ℝ) (g : Fin X.circles → ℝ → ℝ³)
    (hf : ∀ j, Differentiable ℝ (f j)) (hst : ∀ j, s j < t j)
    (harc : ∀ j, S.arc j = cutPiece (f j) a (s j) (t j))
    (hcirc : ∀ i, (fun θ => S.circ i (Circle.exp θ)) = fun θ => g i θ - !₂[0, 0, a]) :
    S.orientedImage = (fun q => (q.1 - !₂[0, 0, a], q.2)) ''
      ((⋃ i, range (Tangle.unitTangent (g i))) ∪
        ⋃ j, Tangle.unitTangent (f j) '' Icc (s j) (t j)) := by
  rw [SliceTangle.orientedImage, image_union, image_iUnion, image_iUnion]
  congr 1
  · refine iUnion_congr fun i => ?_
    rw [hcirc i, ← range_comp]
    exact congrArg range (funext fun θ => unitTangent_sub_const (g i) !₂[0, 0, a] θ)
  · refine iUnion_congr fun j => ?_
    rw [harc j]
    exact unitTangent_cutPiece_image (hf j) (hst j)

end KontsevichCarriers

end

noncomputable section

open Set

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace KontsevichCarriers

variable {X₀ : TangleSkeleton}

/-- The unit tangents of `f` on `D` at heights `a ≤ z ≤ b` are the unit tangents of `f` on the
parameters of `D` where the height of `f` lies in `[a, b]`. -/
theorem unitTangent_image_sep (f : ℝ → ℝ³) (D : Set ℝ) (a b : ℝ) :
    {q ∈ Tangle.unitTangent f '' D | q.1 2 ∈ Icc a b} =
      Tangle.unitTangent f '' {τ ∈ D | (f τ) 2 ∈ Icc a b} := by
  ext q
  constructor
  · rintro ⟨⟨τ, hτ, rfl⟩, hq⟩
    exact ⟨τ, ⟨hτ, hq⟩, rfl⟩
  · rintro ⟨τ, ⟨hτ, hq⟩, rfl⟩
    exact ⟨⟨τ, hτ, rfl⟩, hq⟩

/-- The part of the oriented image of `K` at heights `a ≤ z ≤ b`, component by component: the
unit tangents of each circle and each arc at the parameters where its height lies in `[a, b]`. -/
theorem orientedImage_sep (K : Tangle X₀) (a b : ℝ) :
    {q ∈ K.orientedImage | q.1 2 ∈ Icc a b} =
      (⋃ i, Tangle.unitTangent (fun t => K.circ i (Circle.exp t)) ''
          {θ | (K.circ i (Circle.exp θ)) 2 ∈ Icc a b}) ∪
        ⋃ j, Tangle.unitTangent (K.arc j) '' {τ ∈ Icc 0 1 | (K.arc j τ) 2 ∈ Icc a b} := by
  ext q
  simp only [Tangle.orientedImage, mem_ofPred_eq, mem_union, mem_iUnion, mem_image, mem_range]
  constructor
  · rintro ⟨(⟨i, θ, rfl⟩ | ⟨j, τ, hτ, rfl⟩), hq⟩
    · exact Or.inl ⟨i, θ, hq, rfl⟩
    · exact Or.inr ⟨j, τ, ⟨hτ, hq⟩, rfl⟩
  · rintro (⟨i, θ, hθ, rfl⟩ | ⟨j, τ, ⟨hτ, hq⟩, rfl⟩)
    · exact ⟨Or.inl ⟨i, θ, rfl⟩, hθ⟩
    · exact ⟨Or.inr ⟨j, τ, hτ, rfl⟩, hq⟩

/-- When the parameters of `f` on `D` at heights in `[a, b]` are the union of the intervals
`[s p, t p]`, the part of its oriented image at those heights is the union of the oriented images
of `f` on those intervals. -/
theorem unitTangent_image_sep_of_eq_iUnion {ι : Type*} (f : ℝ → ℝ³) (D : Set ℝ) (a b : ℝ)
    (s t : ι → ℝ) (h : {τ ∈ D | (f τ) 2 ∈ Icc a b} = ⋃ p, Icc (s p) (t p)) :
    {q ∈ Tangle.unitTangent f '' D | q.1 2 ∈ Icc a b} =
      ⋃ p, Tangle.unitTangent f '' Icc (s p) (t p) := by
  rw [unitTangent_image_sep, h, image_iUnion]

/-- A slice tangle of the width of `K` and height `b - a`, made of cut pieces `f j` on
`[s j, t j]` and of circles `g i`, all lowered by `a`, is the slice of `K` between `a` and `b` as
soon as the oriented images of the `f j` on their intervals and of the `g i` together make up the
part of the oriented image of `K` at heights `a ≤ z ≤ b`. -/
theorem isSliceOf_of_pieces {X : TangleSkeleton} (K : Tangle X₀) (S : SliceTangle X) (a b : ℝ)
    (hw : S.width = K.width) (hh : S.height = b - a)
    (f : Fin X.arcs → ℝ → ℝ³) (s t : Fin X.arcs → ℝ) (g : Fin X.circles → ℝ → ℝ³)
    (hf : ∀ j, Differentiable ℝ (f j)) (hst : ∀ j, s j < t j)
    (harc : ∀ j, S.arc j = cutPiece (f j) a (s j) (t j))
    (hcirc : ∀ i, (fun θ => S.circ i (Circle.exp θ)) = fun θ => g i θ - !₂[0, 0, a])
    (hcover : (⋃ i, range (Tangle.unitTangent (g i))) ∪
        ⋃ j, Tangle.unitTangent (f j) '' Icc (s j) (t j) =
      {q ∈ K.orientedImage | q.1 2 ∈ Icc a b}) :
    SliceTangle.IsSliceOf K a b S :=
  ⟨hw, hh, by rw [SliceTangle.orientedImage_of_pieces S a f s t g hf hst harc hcirc, hcover]⟩

end KontsevichCarriers

end

noncomputable section

namespace SliceCutting

open Set Filter Topology

open scoped Classical in
/-- The pairs `s < s'` of points of `F` with no point of `F` strictly between them. -/
def consecutivePairs (F : Finset ℝ) : Finset (ℝ × ℝ) :=
  (F ×ˢ F).filter fun p => p.1 < p.2 ∧ ∀ x ∈ F, x ∉ Ioo p.1 p.2

open scoped Classical in
/-- The end pairs of the slice intervals: the points of `F` in the slice (as degenerate pairs)
and the consecutive pairs of `F` whose midpoint lies in the slice. -/
def slicePairs (f : ℝ → ℝ) (a b : ℝ) (F : Finset ℝ) : Finset (ℝ × ℝ) :=
  ((F.filter fun s => f s ∈ Icc a b).image fun s => (s, s)) ∪
    (consecutivePairs F).filter fun p => f ((p.1 + p.2) / 2) ∈ Icc a b

/-- Membership in `consecutivePairs`. -/
theorem mem_consecutivePairs {F : Finset ℝ} {p : ℝ × ℝ} :
    p ∈ consecutivePairs F ↔ (p.1 ∈ F ∧ p.2 ∈ F) ∧ p.1 < p.2 ∧ ∀ x ∈ F, x ∉ Ioo p.1 p.2 := by
  classical
  simp [consecutivePairs, Finset.mem_product]

/-- Membership in `slicePairs`. -/
theorem mem_slicePairs {f : ℝ → ℝ} {a b : ℝ} {F : Finset ℝ} {p : ℝ × ℝ} :
    p ∈ slicePairs f a b F ↔ (p.1 ∈ F ∧ f p.1 ∈ Icc a b ∧ p.2 = p.1) ∨
      (p ∈ consecutivePairs F ∧ f ((p.1 + p.2) / 2) ∈ Icc a b) := by
  classical
  rcases p with ⟨s, s'⟩
  simp only [slicePairs, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Prod.mk.injEq]
  constructor
  · rintro (⟨x, ⟨hx, hfx⟩, rfl, rfl⟩ | h)
    · exact Or.inl ⟨hx, hfx, rfl⟩
    · exact Or.inr h
  · rintro (⟨hx, hfx, hss⟩ | h)
    · exact Or.inl ⟨s, ⟨hx, hfx⟩, rfl, hss.symm⟩
    · exact Or.inr h

variable {f : ℝ → ℝ} {a b u v : ℝ} {F : Finset ℝ}

/-- Between two consecutive points of `F`, `f` stays strictly inside the slice or strictly
outside it (intermediate values). -/
theorem mem_Ioo_of_consecutive (hf : ContinuousOn f (Icc u v))
    (hlev : ∀ t ∈ Icc u v, f t = a ∨ f t = b → t ∈ F) {s s' : ℝ} (hss : Icc s s' ⊆ Icc u v)
    (hgap : ∀ x ∈ F, x ∉ Ioo s s') {x y : ℝ} (hx : x ∈ Ioo s s') (hy : y ∈ Ioo s s')
    (hfx : f x ∈ Ioo a b) : f y ∈ Ioo a b := by
  have hsub : uIcc x y ⊆ Ioo s s' := ordConnected_Ioo.uIcc_subset hx hy
  have hcont : ContinuousOn f (uIcc x y) :=
    hf.mono (hsub.trans (Ioo_subset_Icc_self.trans hss))
  have hnot : ∀ c, c = a ∨ c = b → c ∈ uIcc (f x) (f y) → False := by
    intro c hc hmem
    obtain ⟨z, hz, hfz⟩ := intermediate_value_uIcc hcont hmem
    have hzI := hsub hz
    exact hgap z (hlev z (hss (Ioo_subset_Icc_self hzI)) (hfz ▸ hc)) hzI
  by_contra hfy
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at hfy
  rcases hfy with hfy | hfy
  · exact hnot a (Or.inl rfl) (mem_uIcc.2 (Or.inr ⟨hfy, hfx.1.le⟩))
  · exact hnot b (Or.inr rfl) (mem_uIcc.2 (Or.inl ⟨hfx.2.le, hfy⟩))

/-- Step (ii): the parameters of `[u, v]` in the slice `a ≤ f ≤ b` are the union of the closed
intervals `[s, s']` over the explicit pairs `slicePairs f a b F`. -/
theorem sliceSet_eq_biUnion (hf : ContinuousOn f (Icc u v)) (hu : u ∈ F) (hv : v ∈ F)
    (hF : ∀ x ∈ F, x ∈ Icc u v) (hlev : ∀ t ∈ Icc u v, f t = a ∨ f t = b → t ∈ F) :
    {t ∈ Icc u v | f t ∈ Icc a b} = ⋃ p ∈ slicePairs f a b F, Icc p.1 p.2 := by
  ext t
  simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨ht, hft⟩
    by_cases htF : t ∈ F
    · exact ⟨(t, t), mem_slicePairs.2 (Or.inl ⟨htF, hft, rfl⟩), le_rfl, le_rfl⟩
    have hfa : f t ≠ a := fun h => htF (hlev t ht (Or.inl h))
    have hfb : f t ≠ b := fun h => htF (hlev t ht (Or.inr h))
    have hfI : f t ∈ Ioo a b := ⟨lt_of_le_of_ne hft.1 (Ne.symm hfa), lt_of_le_of_ne hft.2 hfb⟩
    have hut : u < t := lt_of_le_of_ne ht.1 fun h => htF (h ▸ hu)
    have htv : t < v := lt_of_le_of_ne ht.2 fun h => htF (h ▸ hv)
    classical
    have hne₁ : (F.filter (· < t)).Nonempty := ⟨u, Finset.mem_filter.2 ⟨hu, hut⟩⟩
    have hne₂ : (F.filter (t < ·)).Nonempty := ⟨v, Finset.mem_filter.2 ⟨hv, htv⟩⟩
    set s := (F.filter (· < t)).max' hne₁ with hs_def
    set s' := (F.filter (t < ·)).min' hne₂ with hs'_def
    have hsF := Finset.mem_filter.1 (Finset.max'_mem _ hne₁)
    have hs'F := Finset.mem_filter.1 (Finset.min'_mem _ hne₂)
    have hgap : ∀ x ∈ F, x ∉ Ioo s s' := by
      intro x hx hxI
      rcases lt_trichotomy x t with hxt | rfl | hxt
      · exact absurd (Finset.le_max' _ x (Finset.mem_filter.2 ⟨hx, hxt⟩)) (not_le.2 hxI.1)
      · exact htF hx
      · exact absurd (Finset.min'_le _ x (Finset.mem_filter.2 ⟨hx, hxt⟩)) (not_le.2 hxI.2)
    have htI : t ∈ Ioo s s' := ⟨hsF.2, hs'F.2⟩
    have hss : Icc s s' ⊆ Icc u v := Icc_subset_Icc (hF s hsF.1).1 (hF s' hs'F.1).2
    have hmI : (s + s') / 2 ∈ Ioo s s' := ⟨by linarith [htI.1, htI.2], by linarith [htI.1, htI.2]⟩
    have hfm := mem_Ioo_of_consecutive hf hlev hss hgap htI hmI hfI
    refine ⟨(s, s'), mem_slicePairs.2 (Or.inr ⟨mem_consecutivePairs.2
      ⟨⟨hsF.1, hs'F.1⟩, htI.1.trans htI.2, hgap⟩, Ioo_subset_Icc_self hfm⟩), htI.1.le, htI.2.le⟩
  · rintro ⟨⟨s, s'⟩, hp, ht⟩
    rcases mem_slicePairs.1 hp with ⟨hsF, hfs, hss⟩ | ⟨hc, hfm⟩
    · have hts : t = s := le_antisymm (ht.2.trans_eq hss) ht.1
      rw [hts]
      exact ⟨hF s hsF, hfs⟩
    · obtain ⟨⟨hsF, hs'F⟩, hlt, hgap⟩ := mem_consecutivePairs.1 hc
      have hss : Icc s s' ⊆ Icc u v := Icc_subset_Icc (hF s hsF).1 (hF s' hs'F).2
      refine ⟨hss ht, ?_⟩
      have hmI : (s + s') / 2 ∈ Ioo s s' := ⟨by linarith, by linarith⟩
      have hmF : (s + s') / 2 ∉ F := fun h => hgap _ h hmI
      have hmU := hss (Ioo_subset_Icc_self hmI)
      have hfm' : f ((s + s') / 2) ∈ Ioo a b :=
        ⟨lt_of_le_of_ne hfm.1 fun h => hmF (hlev _ hmU (Or.inl h.symm)),
          lt_of_le_of_ne hfm.2 fun h => hmF (hlev _ hmU (Or.inr h))⟩
      have himg : f '' Ioo s s' ⊆ Icc a b := by
        rintro _ ⟨y, hy, rfl⟩
        exact Ioo_subset_Icc_self (mem_Ioo_of_consecutive hf hlev hss hgap hmI hy hfm')
      have hcl : closure (Ioo s s') = Icc s s' := closure_Ioo hlt.ne
      have hcont : ContinuousOn f (closure (Ioo s s')) := hcl ▸ hf.mono hss
      have := hcont.image_closure
      rw [hcl] at this
      exact (isClosed_Icc.closure_subset_iff.2 himg) (this ⟨t, ht, rfl⟩)

/-- The finite set of cut points of an arc: its two ends and its meeting points with the two
levels. -/
def arcCutPoints {X₀ : TangleSkeleton} (K : Tangle X₀) {a b : ℝ}
    (h : KontsevichCarriers.SliceLevelsAdmissible K a b) (j : Fin X₀.arcs) : Finset ℝ :=
  ((arc_levelSets_finite K h j).1.union (arc_levelSets_finite K h j).2).toFinset ∪ {0, 1}

/-- Step (ii) on an arc: its slice parameters are a finite union of closed intervals with ends
at its cut points. -/
theorem arc_sliceSet_eq {X₀ : TangleSkeleton} (K : Tangle X₀) {a b : ℝ}
    (h : KontsevichCarriers.SliceLevelsAdmissible K a b) (j : Fin X₀.arcs) :
    {t ∈ Icc (0 : ℝ) 1 | (K.arc j t) 2 ∈ Icc a b} =
      ⋃ p ∈ slicePairs (fun t => (K.arc j t) 2) a b (arcCutPoints K h j), Icc p.1 p.2 := by
  have hc : Continuous fun t => (K.arc j t) 2 :=
    continuous_height.comp (K.arc_contDiff j).continuous
  refine sliceSet_eq_biUnion hc.continuousOn (by simp [arcCutPoints])
    (by simp [arcCutPoints]) ?_ ?_
  · intro x hx
    simp only [arcCutPoints, Finset.mem_union, Set.Finite.mem_toFinset, mem_union,
      mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with (hx | hx) | rfl | rfl
    · exact hx.1
    · exact hx.1
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  · intro t ht hab
    simp only [arcCutPoints, Finset.mem_union, Set.Finite.mem_toFinset, mem_union, mem_ofPred_eq]
    exact Or.inl (hab.imp (fun h => ⟨ht, h⟩) fun h => ⟨ht, h⟩)

/-- The finite set of cut points of a circle on the parameter window `[u, v]`: its two ends and
the meeting points with the two levels. -/
def circCutPoints {X₀ : TangleSkeleton} (K : Tangle X₀) {a b : ℝ}
    (h : KontsevichCarriers.SliceLevelsAdmissible K a b) (i : Fin X₀.circles) (u v : ℝ) :
    Finset ℝ :=
  ((circ_levelSets_finite K h i u v).1.union (circ_levelSets_finite K h i u v).2).toFinset ∪
    {u, v}

/-- Step (ii) on a circle read on a parameter window `[u, v]` (for the whole circle, a window of
length `2π`): its slice parameters are a finite union of closed intervals with ends at the cut
points. -/
theorem circ_sliceSet_eq {X₀ : TangleSkeleton} (K : Tangle X₀) {a b : ℝ}
    (h : KontsevichCarriers.SliceLevelsAdmissible K a b) (i : Fin X₀.circles) {u v : ℝ}
    (huv : u ≤ v) :
    {t ∈ Icc u v | (K.circ i (Circle.exp t)) 2 ∈ Icc a b} =
      ⋃ p ∈ slicePairs (fun t => (K.circ i (Circle.exp t)) 2) a b (circCutPoints K h i u v),
        Icc p.1 p.2 := by
  have hc : Continuous fun t => (K.circ i (Circle.exp t)) 2 :=
    continuous_height.comp (K.circ_contDiff i).continuous
  refine sliceSet_eq_biUnion hc.continuousOn (by simp [circCutPoints])
    (by simp [circCutPoints]) ?_ ?_
  · intro x hx
    simp only [circCutPoints, Finset.mem_union, Set.Finite.mem_toFinset, mem_union,
      mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with (hx | hx) | rfl | rfl
    · exact hx.1
    · exact hx.1
    · exact ⟨le_rfl, huv⟩
    · exact ⟨huv, le_rfl⟩
  · intro t ht hab
    simp only [circCutPoints, Finset.mem_union, Set.Finite.mem_toFinset, mem_union, mem_ofPred_eq]
    exact Or.inl (hab.imp (fun h => ⟨ht, h⟩) fun h => ⟨ht, h⟩)

end SliceCutting

end

