import Canon.Models.KontsevichCarriers.CircCover

noncomputable section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace SliceCutting

open Set KontsevichCarriers
open scoped ContDiff

variable {X₀ : TangleSkeleton} (K : Tangle X₀) {a b : ℝ} (h : SliceLevelsAdmissible K a b)

/-- The component of `K` that an arc of the slice is cut from, as a curve in its parameter. -/
def SliceArc.curve : SliceArc K h → ℝ → ℝ³
  | Sum.inl y => K.arc y.1
  | Sum.inr y => fun θ => K.circ y.1.1 (Circle.exp θ)

/-- An arc of the slice: its piece reparametrized onto `[0, 1]` and lowered by `a`. -/
def SliceArc.piece (x : SliceArc K h) : ℝ → ℝ³ :=
  cutPiece (x.curve K h) a (x.interval K h).1 (x.interval K h).2

/-- The ends of a maximal piece of an arc lie in `[0, 1]`, and the piece lies in the slice. -/
theorem arcPieces_mem {j : Fin X₀.arcs} {p : ℝ × ℝ} (hp : p ∈ arcPieces K h j) (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ K.height) :
    0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1 ∧ ∀ τ ∈ Icc p.1 p.2, (K.arc j τ) 2 ∈ Icc a b := by
  classical
  have hsub : Icc p.1 p.2 ⊆ {t ∈ Icc (0 : ℝ) 1 | arcHeight K j t ∈ Icc a b} := by
    intro t ht
    rw [arc_sliceSet_eq_pieces K h ha hab hb j]
    exact mem_iUnion₂.2 ⟨p, hp, ht⟩
  obtain ⟨hpc, -⟩ := Finset.mem_filter.1 hp
  obtain ⟨-, hlt, -⟩ := mem_consecutivePairs.1 hpc
  exact ⟨(hsub ⟨le_rfl, hlt.le⟩).1.1, hlt, (hsub ⟨hlt.le, le_rfl⟩).1.2,
    fun τ hτ => (hsub hτ).2⟩

/-- An arc of the slice meets the field conditions of a slice tangle. -/
theorem SliceArc.piece_isSliceArc (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ K.height)
    (x : SliceArc K h) :
    ContDiff ℝ ∞ (x.piece K h) ∧ (∀ u ∈ Icc (0 : ℝ) 1, deriv (x.piece K h) u ≠ 0) ∧
      InjOn (x.piece K h) (Icc 0 1) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, x.piece K h u ∈ sliceBox K.width (b - a) := by
  rcases x with ⟨j, p, hp⟩ | ⟨i, p, hp⟩
  · obtain ⟨h0, hlt, h1, hin⟩ := arcPieces_mem K h hp ha hab hb
    exact arcPiece_isSliceArc K j h0 hlt h1 hin
  · have hpw := circPieces_window K h i hp
    exact circPiece_isSliceArc K i.1 hpw.2.1 (circPiece_length K h i hp)
      fun τ hτ => circPiece_subset_slice K h i hp hτ

open scoped Classical in
/-- An end of an arc of the slice lies on the level `b - a` when it is a top end, and on the
level `0` otherwise. -/
theorem SliceArc.piece_end (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ K.height) (x : SliceArc K h)
    (e : Bool) :
    (x.piece K h (if e then 1 else 0)) 2 = if IsTopEnd K h (x, e) then b - a else 0 := by
  rcases x with x | x
  · exact arcPiece_end K h ha hab hb x e
  · exact circPiece_end K h x e

/-- A whole circle of the slice lies at heights in `[a, b]` at every point. -/
theorem wholeCircle_height_mem (i : WholeCircle K h) (z : Circle) :
    (K.circ i.1 z) 2 ∈ Icc a b := by
  rw [← Circle.exp_arg z]
  exact wholeCircle_mem_slice K h i _

end SliceCutting

end

noncomputable section

namespace SliceCutting

open Set KontsevichCarriers

variable {X₀ : TangleSkeleton} (K : Tangle X₀) {a b : ℝ} (h : SliceLevelsAdmissible K a b)

/-- The parameter interval of an arc piece lies in `[0, 1]`. -/
theorem arcPieces_Icc_subset {j : Fin X₀.arcs} {p : ℝ × ℝ} (hp : p ∈ arcPieces K h j)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ K.height) : Icc p.1 p.2 ⊆ Icc 0 1 := by
  obtain ⟨h0, -, h1, -⟩ := arcPieces_mem K h hp ha hab hb
  exact Icc_subset_Icc h0 h1

/-- Two distinct arcs of the slice come from disjoint parts of `K`. -/
theorem SliceArc.image_disjoint (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ K.height)
    {x x' : SliceArc K h} (hne : x ≠ x') :
    Disjoint (x.curve K h '' Icc (x.interval K h).1 (x.interval K h).2)
      (x'.curve K h '' Icc (x'.interval K h).1 (x'.interval K h).2) := by
  rcases x with ⟨j, p, hp⟩ | ⟨i, p, hp⟩ <;> rcases x' with ⟨j', q, hq⟩ | ⟨i', q, hq⟩
  · have hA := arcPieces_Icc_subset K h hp ha hab hb
    have hA' := arcPieces_Icc_subset K h hq ha hab hb
    by_cases hj : j = j'
    · subst hj
      have hpq : p ≠ q := fun e => hne (by subst e; rfl)
      exact arc_image_disjoint K hA hA' (Or.inr (arcPieces_disjoint K h j hp hq hpq))
    · exact arc_image_disjoint K hA hA' (Or.inl hj)
  · have hd := (circ_arc_image_disjoint K i'.1 j (Circle.exp '' Icc q.1 q.2)
      (arcPieces_Icc_subset K h hp ha hab hb)).symm
    rw [← circ_exp_image] at hd
    exact hd
  · have hd := circ_arc_image_disjoint K i.1 j' (Circle.exp '' Icc p.1 p.2)
      (arcPieces_Icc_subset K h hq ha hab hb)
    rw [← circ_exp_image] at hd
    exact hd
  · by_cases hi : i = i'
    · subst hi
      have hpq : p ≠ q := fun e => hne (by subst e; rfl)
      have hd := circ_image_disjoint K (i := i.1) (i' := i.1)
        (Or.inr (circPieces_exp_disjoint K h i hp hq hpq))
      rw [← circ_exp_image, ← circ_exp_image] at hd
      exact hd
    · have hd := circ_image_disjoint K (B := Circle.exp '' Icc p.1 p.2)
        (B' := Circle.exp '' Icc q.1 q.2) (Or.inl fun e => hi (Subtype.ext e))
      rw [← circ_exp_image, ← circ_exp_image] at hd
      exact hd

/-- Two distinct whole circles of the slice are disjoint. -/
theorem wholeCircle_range_disjoint {i i' : WholeCircle K h} (hne : i ≠ i') :
    Disjoint (range (K.circ i.1)) (range (K.circ i'.1)) := by
  rw [← image_univ, ← image_univ]
  exact circ_image_disjoint K (Or.inl fun e => hne (Subtype.ext e))

/-- A whole circle of the slice is disjoint from every arc of the slice. -/
theorem wholeCircle_sliceArc_disjoint (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ K.height)
    (i : WholeCircle K h) (x : SliceArc K h) :
    Disjoint (range (K.circ i.1)) (x.curve K h '' Icc (x.interval K h).1 (x.interval K h).2) := by
  rw [← image_univ]
  rcases x with ⟨j, p, hp⟩ | ⟨c, p, hp⟩
  · exact circ_arc_image_disjoint K i.1 j univ (arcPieces_Icc_subset K h hp ha hab hb)
  · have hic : i.1 ≠ c.1 := by
      intro e
      have hne := c.2
      rw [← e, i.2.1] at hne
      exact Finset.not_nonempty_empty hne
    have hd := circ_image_disjoint K (B := univ) (B' := Circle.exp '' Icc p.1 p.2) (Or.inl hic)
    rw [← circ_exp_image] at hd
    exact hd

end SliceCutting

end

noncomputable section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace SliceCutting

open Set KontsevichCarriers

variable {X₀ : TangleSkeleton} (K : Tangle X₀) {a b : ℝ} (h : SliceLevelsAdmissible K a b)

/-- The arc of the slice with a given number. -/
def sliceArcOf (j : Fin (sliceSkeleton K h).arcs) : SliceArc K h :=
  (Fintype.equivFin (SliceArc K h)).symm j

/-- The whole circle of the slice with a given number. -/
def sliceCircleOf (i : Fin (sliceSkeleton K h).circles) : WholeCircle K h :=
  (Fintype.equivFin (WholeCircle K h)).symm i

/-- The parameter interval of an arc of the slice is nondegenerate. -/
theorem SliceArc.interval_lt (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ K.height) (x : SliceArc K h) :
    (x.interval K h).1 < (x.interval K h).2 := by
  rcases x with ⟨j, p, hp⟩ | ⟨i, p, hp⟩
  · exact (arcPieces_mem K h hp ha hab hb).2.1
  · exact (circPieces_window K h i hp).2.1

/-- The component of an arc of the slice is injective on its parameter interval. -/
theorem SliceArc.curve_injOn (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ K.height) (x : SliceArc K h) :
    InjOn (x.curve K h) (Icc (x.interval K h).1 (x.interval K h).2) := by
  rcases x with ⟨j, p, hp⟩ | ⟨i, p, hp⟩
  · exact (arc_injOn K j).mono (arcPieces_Icc_subset K h hp ha hab hb)
  · exact circ_injOn_Icc K i.1 (circPiece_length K h i hp)

/-- The component of an arc of the slice is differentiable. -/
theorem SliceArc.curve_differentiable (x : SliceArc K h) : Differentiable ℝ (x.curve K h) := by
  rcases x with ⟨j, p, hp⟩ | ⟨i, p, hp⟩
  · exact (K.arc_contDiff j).differentiable (by simp)
  · exact (K.circ_contDiff i.1).differentiable (by simp)

open scoped Classical in
/-- The slice tangle of `K` between the admissible levels `0 ≤ a < b ≤ h`. -/
def sliceOf (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ K.height) : SliceTangle (sliceSkeleton K h) where
  width := K.width
  height := b - a
  width_pos := K.width_pos
  height_pos := sub_pos.2 hab
  circ i := loweredCirc K a (sliceCircleOf K h i).1
  arc j := (sliceArcOf K h j).piece K h
  circ_contDiff i := (loweredCirc_isSliceCirc K _ (wholeCircle_height_mem K h _)).1
  arc_contDiff j := (SliceArc.piece_isSliceArc K h ha hab hb _).1
  circ_deriv_ne_zero i := (loweredCirc_isSliceCirc K _ (wholeCircle_height_mem K h _)).2.1
  arc_deriv_ne_zero j := (SliceArc.piece_isSliceArc K h ha hab hb _).2.1
  injective := pieces_injective (fun j => (sliceArcOf K h j).curve K h)
    (fun j => ((sliceArcOf K h j).interval K h).1) (fun j => ((sliceArcOf K h j).interval K h).2)
    (fun i => K.circ (sliceCircleOf K h i).1) a
    (fun j => SliceArc.interval_lt K h ha hab hb _)
    (fun j => SliceArc.curve_injOn K h ha hab hb _)
    (fun _ _ hjj => SliceArc.image_disjoint K h ha hab hb
      ((Fintype.equivFin (SliceArc K h)).symm.injective.ne hjj))
    (fun i => circ_injective K _)
    (fun _ _ hii => wholeCircle_range_disjoint K h
      ((Fintype.equivFin (WholeCircle K h)).symm.injective.ne hii))
    (fun _ _ => wholeCircle_sliceArc_disjoint K h ha hab hb _ _)
  arc_end j e := by
    have e1 := skeletonOf_ends_elim (α := SliceArc K h) (c := Fintype.card (WholeCircle K h))
      (top := IsTopEnd K h) (b - a) j e
    have e2 := SliceArc.piece_end K h ha hab hb (sliceArcOf K h j) e
    exact e2.trans e1.symm
  circ_mem i z := (loweredCirc_isSliceCirc K _ (wholeCircle_height_mem K h _)).2.2.2 z
  arc_mem j := (SliceArc.piece_isSliceArc K h ha hab hb _).2.2.2

/-- The slice tangle is the slice of `K` between `a` and `b` once the oriented images of its
pieces and whole circles make up the part of the oriented image of `K` between the levels. -/
theorem sliceOf_isSliceOf (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ K.height)
    (hcover : (⋃ i : Fin (sliceSkeleton K h).circles,
        range (Tangle.unitTangent fun θ => K.circ (sliceCircleOf K h i).1 (Circle.exp θ))) ∪
      ⋃ j : Fin (sliceSkeleton K h).arcs, Tangle.unitTangent ((sliceArcOf K h j).curve K h) ''
        Icc ((sliceArcOf K h j).interval K h).1 ((sliceArcOf K h j).interval K h).2 =
      {q ∈ K.orientedImage | q.1 2 ∈ Icc a b}) :
    SliceTangle.IsSliceOf K a b (sliceOf K h ha hab hb) :=
  isSliceOf_of_pieces K (sliceOf K h ha hab hb) a b rfl rfl
    (fun j => (sliceArcOf K h j).curve K h) (fun j => ((sliceArcOf K h j).interval K h).1)
    (fun j => ((sliceArcOf K h j).interval K h).2)
    (fun i θ => K.circ (sliceCircleOf K h i).1 (Circle.exp θ))
    (fun _ => SliceArc.curve_differentiable K h _) (fun _ => SliceArc.interval_lt K h ha hab hb _)
    (fun _ => rfl) (fun _ => rfl) hcover

end SliceCutting

end

noncomputable section

namespace SliceCutting

open Set KontsevichCarriers

variable {X₀ : TangleSkeleton} (K : Tangle X₀) {a b : ℝ} (h : SliceLevelsAdmissible K a b)

/-- The oriented images of the pieces and whole circles of the slice make up the part of the
oriented image of `K` between the two levels. -/
theorem slice_cover (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ K.height) :
    (⋃ i : Fin (sliceSkeleton K h).circles,
        range (Tangle.unitTangent fun θ => K.circ (sliceCircleOf K h i).1 (Circle.exp θ))) ∪
      ⋃ j : Fin (sliceSkeleton K h).arcs, Tangle.unitTangent ((sliceArcOf K h j).curve K h) ''
        Icc ((sliceArcOf K h j).interval K h).1 ((sliceArcOf K h j).interval K h).2 =
      {q ∈ K.orientedImage | q.1 2 ∈ Icc a b} := by
  rw [orientedImage_sep]
  ext q
  constructor
  · rintro (hA | hB)
    · obtain ⟨i, θ, rfl⟩ := mem_iUnion.1 hA
      exact Or.inl (mem_iUnion.2 ⟨_, θ, wholeCircle_mem_slice K h _ θ, rfl⟩)
    · obtain ⟨j, τ, hτ, rfl⟩ := mem_iUnion.1 hB
      revert hτ
      generalize sliceArcOf K h j = x
      intro hτ
      rcases x with ⟨j', p, hp⟩ | ⟨c, p, hp⟩
      · obtain ⟨h0, -, h1, hin⟩ := arcPieces_mem K h hp ha hab hb
        exact Or.inr (mem_iUnion.2 ⟨j', τ, ⟨Icc_subset_Icc h0 h1 hτ, hin τ hτ⟩, rfl⟩)
      · exact Or.inl (mem_iUnion.2 ⟨c.1, τ, circPiece_subset_slice K h c hp hτ, rfl⟩)
  · rintro (hC | hD)
    · obtain ⟨i, θ, hθ, rfl⟩ := mem_iUnion.1 hC
      by_cases hB : circBoundary K h i = ∅
      · let w : WholeCircle K h := ⟨i, hB, uncut_mem_slice_zero K h hab i hB hθ⟩
        refine Or.inl (mem_iUnion.2 ⟨Fintype.equivFin (WholeCircle K h) w, θ, ?_⟩)
        rw [show sliceCircleOf K h (Fintype.equivFin (WholeCircle K h) w) = w from
          Equiv.symm_apply_apply _ _]
      · let c : CutCircle K h := ⟨i, Finset.nonempty_iff_ne_empty.2 hB⟩
        have hq : Tangle.unitTangent (fun θ => K.circ c.1 (Circle.exp θ)) θ ∈
            Tangle.unitTangent (fun θ => K.circ c.1 (Circle.exp θ)) ''
              {θ | (K.circ c.1 (Circle.exp θ)) 2 ∈ Icc a b} := ⟨θ, hθ, rfl⟩
        rw [cutCircle_cover K h hab c] at hq
        obtain ⟨p, hp, θ', hθ', heq⟩ := mem_iUnion₂.1 hq
        refine Or.inr (mem_iUnion.2
          ⟨Fintype.equivFin (SliceArc K h) (Sum.inr ⟨c, p, hp⟩), ?_⟩)
        rw [show sliceArcOf K h (Fintype.equivFin (SliceArc K h) (Sum.inr ⟨c, p, hp⟩)) =
          Sum.inr ⟨c, p, hp⟩ from Equiv.symm_apply_apply _ _]
        exact ⟨θ', hθ', heq⟩
    · obtain ⟨j, τ, ⟨hτ, hτs⟩, rfl⟩ := mem_iUnion.1 hD
      have hmem : τ ∈ {t ∈ Icc (0 : ℝ) 1 | arcHeight K j t ∈ Icc a b} := ⟨hτ, hτs⟩
      rw [arc_sliceSet_eq_pieces K h ha hab hb j] at hmem
      obtain ⟨p, hp, hτp⟩ := mem_iUnion₂.1 hmem
      refine Or.inr (mem_iUnion.2
        ⟨Fintype.equivFin (SliceArc K h) (Sum.inl ⟨j, p, hp⟩), ?_⟩)
      rw [show sliceArcOf K h (Fintype.equivFin (SliceArc K h) (Sum.inl ⟨j, p, hp⟩)) =
        Sum.inl ⟨j, p, hp⟩ from Equiv.symm_apply_apply _ _]
      exact ⟨τ, hτp, rfl⟩

end SliceCutting

namespace KontsevichCarriers

/-- The cutting theorem: every admissible pair of levels `0 ≤ a < b ≤ h` cuts a slice of `K`,
namely the slice tangle `sliceOf` built from the pieces. -/
theorem sliceExistsStatement_holds : sliceExistsStatement :=
  fun K _ _ ha hab hb h => ⟨_, SliceCutting.sliceOf K h ha hab hb,
    SliceCutting.sliceOf_isSliceOf K h ha hab hb (SliceCutting.slice_cover K h ha hab hb)⟩

end KontsevichCarriers

end

