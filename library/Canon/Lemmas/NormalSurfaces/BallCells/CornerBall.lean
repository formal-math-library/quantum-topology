/-
The part of a tetrahedron near a corner, as a ball.
-/
import Canon.Lemmas.NormalSurface.PieceCuts
import Canon.Lemmas.NormalSurfaces.BallCells.Extension
import Canon.Lemmas.NormalSurfaces.BallCells.FaceDisc
import Canon.Lemmas.NormalSurfaces.Crushing.CornerCaps

/-!
# The ball at a corner

The points of a tetrahedron with the coordinate at `a` at least `3 / 4` form a ball: the tetrahedron
shrunk towards the corner.  It is bounded by a disc in each of the three faces at the corner and by
a floor, where the coordinate is `3 / 4`.

## Main definitions and results

* `NormalSurfaces.cornerBody`, `NormalSurfaces.cornerFloor`.
* `NormalSurfaces.isBallPair_cornerBody`: the ball.
* `NormalSurfaces.isBallPair_cornerBody_inter_faceSet`: its discs in the faces.
* `NormalSurfaces.exists_arc_cornerSides`: the two sides of such a disc at the corner form an arc.

This file contains lemmas and auxiliary definitions only.
-/

open Set Metric Topology NormalSurface BallCut

namespace NormalSurfaces

/-- The points of a tetrahedron near the corner `a`. -/
def cornerBody (a : Fin 4) : Set (stdSimplex ℝ (Fin 4)) :=
  {y | 3 / 4 ≤ (y : Fin 4 → ℝ) a}

/-- The side of the ball at a corner inside the tetrahedron. -/
def cornerFloor (a : Fin 4) : Set (stdSimplex ℝ (Fin 4)) :=
  {y | (y : Fin 4 → ℝ) a = 3 / 4}

/-- The floor is in the ball. -/
theorem cornerFloor_subset (a : Fin 4) : cornerFloor a ⊆ cornerBody a :=
  fun _ hy => hy.ge

/-- The tetrahedron shrunk towards a corner. -/
noncomputable def shrinkToCorner (a : Fin 4) (x : stdSimplex ℝ (Fin 4)) :
    stdSimplex ℝ (Fin 4) :=
  pushPoint a ⟨3 / 4, by norm_num, by norm_num⟩ x

/-- The coordinates of a shrunk point. -/
theorem shrinkToCorner_apply (a : Fin 4) (x : stdSimplex ℝ (Fin 4)) (c : Fin 4) :
    (shrinkToCorner a x : Fin 4 → ℝ) c =
      (x : Fin 4 → ℝ) c / 4 + (if c = a then 3 / 4 else 0) := by
  rw [shrinkToCorner, pushPoint_apply]
  ring

/-- Shrinking is an embedding. -/
theorem isEmbedding_shrinkToCorner (a : Fin 4) : IsEmbedding (shrinkToCorner a) := by
  have hc : Continuous (shrinkToCorner a) :=
    (continuous_pushPoint a).comp (continuous_id.prodMk continuous_const)
  refine (hc.isClosedEmbedding fun x x' h => DFunLike.ext _ _ fun c => ?_).isEmbedding
  have h' := congrArg (fun y : stdSimplex ℝ (Fin 4) => (y : Fin 4 → ℝ) c) h
  simp only [shrinkToCorner_apply] at h'
  show (x : Fin 4 → ℝ) c = (x' : Fin 4 → ℝ) c
  linarith

/-- The shrunk tetrahedron is the ball at the corner. -/
theorem range_shrinkToCorner (a : Fin 4) : range (shrinkToCorner a) = cornerBody a := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    show (3 : ℝ) / 4 ≤ _
    rw [shrinkToCorner_apply, if_pos rfl]
    have h0 : 0 ≤ (x : Fin 4 → ℝ) a := x.2.1 a
    linarith
  · intro hy
    refine ⟨⟨fun c => 4 * (y : Fin 4 → ℝ) c - (if c = a then 3 else 0), fun c => ?_, ?_⟩,
      DFunLike.ext _ _ fun c => ?_⟩
    · have h0 : 0 ≤ (y : Fin 4 → ℝ) c := y.2.1 c
      have ha : (3 : ℝ) / 4 ≤ (y : Fin 4 → ℝ) a := hy
      dsimp only
      split_ifs with h
      · subst h; linarith
      · linarith
    · have h : ∑ c, (y : Fin 4 → ℝ) c = 1 := y.2.2
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h, Finset.sum_ite_eq',
        if_pos (Finset.mem_univ _)]
      norm_num
    · show (shrinkToCorner a _ : Fin 4 → ℝ) c = _
      rw [shrinkToCorner_apply]
      show (4 * (y : Fin 4 → ℝ) c - _) / 4 + _ = _
      split_ifs <;> ring

/-- Shrinking keeps each face at the corner. -/
theorem shrinkToCorner_mem_faceSet_iff {a c : Fin 4} (hc : c ≠ a) {x : stdSimplex ℝ (Fin 4)} :
    shrinkToCorner a x ∈ faceSet c ↔ x ∈ faceSet c := by
  show (shrinkToCorner a x : Fin 4 → ℝ) c = 0 ↔ (x : Fin 4 → ℝ) c = 0
  rw [shrinkToCorner_apply, if_neg hc]
  constructor <;> intro h <;> linarith

/-- Shrinking carries the opposite face onto the floor. -/
theorem shrinkToCorner_mem_cornerFloor_iff {a : Fin 4} {x : stdSimplex ℝ (Fin 4)} :
    shrinkToCorner a x ∈ cornerFloor a ↔ x ∈ faceSet a := by
  show (shrinkToCorner a x : Fin 4 → ℝ) a = 3 / 4 ↔ (x : Fin 4 → ℝ) a = 0
  rw [shrinkToCorner_apply, if_pos rfl]
  constructor <;> intro h <;> linarith

/-- The ball at a corner does not reach the opposite face. -/
theorem ne_of_mem_cornerBody_faceSet {a c : Fin 4} {y : stdSimplex ℝ (Fin 4)}
    (hy : y ∈ cornerBody a) (hc : y ∈ faceSet c) : c ≠ a := by
  rintro rfl
  have h : (3 : ℝ) / 4 ≤ (y : Fin 4 → ℝ) c := hy
  rw [show (y : Fin 4 → ℝ) c = 0 from hc] at h
  norm_num at h

/-- A face with its sides is a disc. -/
theorem isBallPair_faceSet (c : Fin 4) :
    IsBallPair (EuclideanSpace ℝ (Fin 2)) (faceSet c) (faceBoundary c) :=
  ⟨faceHomeomorph c, fun x => (norm_faceCoord_eq_one_iff x.2).symm⟩

/-- **The ball at a corner.** -/
theorem isBallPair_cornerBody (a : Fin 4) :
    IsBallPair (EuclideanSpace ℝ (Fin 3)) (cornerBody a)
      ((cornerBody a ∩ simplexBoundary) ∪ cornerFloor a) := by
  have h := isBallPair_image_of_isEmbedding (isEmbedding_shrinkToCorner a) isBallPair_tetrahedron
  rw [image_univ, range_shrinkToCorner] at h
  convert h using 1
  ext y
  constructor
  · rintro (⟨hy, c, hc⟩ | hy)
    · obtain ⟨x, rfl⟩ := (range_shrinkToCorner a).superset hy
      exact ⟨x, ⟨c, (shrinkToCorner_mem_faceSet_iff (ne_of_mem_cornerBody_faceSet hy hc)).1 hc⟩,
          rfl⟩
    · obtain ⟨x, rfl⟩ := (range_shrinkToCorner a).superset (cornerFloor_subset a hy)
      exact ⟨x, ⟨a, shrinkToCorner_mem_cornerFloor_iff.1 hy⟩, rfl⟩
  · rintro ⟨x, ⟨c, hc⟩, rfl⟩
    by_cases hca : c = a
    · subst hca
      exact .inr (shrinkToCorner_mem_cornerFloor_iff.2 hc)
    · exact .inl ⟨(range_shrinkToCorner a).subset (mem_range_self x), c,
        (shrinkToCorner_mem_faceSet_iff hca).2 hc⟩

/-- **The floor is a disc**, bounded where it meets the faces. -/
theorem isBallPair_cornerFloor (a : Fin 4) :
    IsBallPair (EuclideanSpace ℝ (Fin 2)) (cornerFloor a) (cornerFloor a ∩ simplexBoundary) := by
  have h := isBallPair_image_of_isEmbedding (isEmbedding_shrinkToCorner a) (isBallPair_faceSet a)
  convert h using 1 <;> ext y
  · constructor
    · intro hy
      obtain ⟨x, rfl⟩ := (range_shrinkToCorner a).superset (cornerFloor_subset a hy)
      exact mem_image_of_mem _ (shrinkToCorner_mem_cornerFloor_iff.1 hy)
    · rintro ⟨x, hx, rfl⟩
      exact shrinkToCorner_mem_cornerFloor_iff.2 hx
  · constructor
    · rintro ⟨hy, c, hc⟩
      obtain ⟨x, rfl⟩ := (range_shrinkToCorner a).superset (cornerFloor_subset a hy)
      have hca := ne_of_mem_cornerBody_faceSet (cornerFloor_subset a hy) hc
      exact ⟨x, ⟨shrinkToCorner_mem_cornerFloor_iff.1 hy, c, hca,
        (shrinkToCorner_mem_faceSet_iff hca).1 hc⟩, rfl⟩
    · rintro ⟨x, ⟨hx, c, hca, hc⟩, rfl⟩
      exact ⟨shrinkToCorner_mem_cornerFloor_iff.2 hx, c,
        (shrinkToCorner_mem_faceSet_iff hca).2 hc⟩

/-- **The ball at a corner meets a face at the corner in a disc**, bounded by the two sides and
the floor. -/
theorem isBallPair_cornerBody_inter_faceSet {a c : Fin 4} (hca : c ≠ a) :
    IsBallPair (EuclideanSpace ℝ (Fin 2)) (cornerBody a ∩ faceSet c)
      (cornerBody a ∩ faceBoundary c ∪ cornerFloor a ∩ faceSet c) := by
  have h := isBallPair_image_of_isEmbedding (isEmbedding_shrinkToCorner a) (isBallPair_faceSet c)
  convert h using 1 <;> ext y
  · constructor
    · rintro ⟨hy, hc⟩
      obtain ⟨x, rfl⟩ := (range_shrinkToCorner a).superset hy
      exact mem_image_of_mem _ ((shrinkToCorner_mem_faceSet_iff hca).1 hc)
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(range_shrinkToCorner a).subset (mem_range_self x),
        (shrinkToCorner_mem_faceSet_iff hca).2 hx⟩
  · constructor
    · rintro (⟨hy, hc, d, hdc, hd⟩ | ⟨hy, hc⟩)
      · obtain ⟨x, rfl⟩ := (range_shrinkToCorner a).superset hy
        exact ⟨x, ⟨(shrinkToCorner_mem_faceSet_iff hca).1 hc, d, hdc,
          (shrinkToCorner_mem_faceSet_iff (ne_of_mem_cornerBody_faceSet hy hd)).1 hd⟩, rfl⟩
      · obtain ⟨x, rfl⟩ := (range_shrinkToCorner a).superset (cornerFloor_subset a hy)
        exact ⟨x, ⟨(shrinkToCorner_mem_faceSet_iff hca).1 hc, a, hca.symm,
          shrinkToCorner_mem_cornerFloor_iff.1 hy⟩, rfl⟩
    · rintro ⟨x, ⟨hx, d, hdc, hd⟩, rfl⟩
      by_cases hda : d = a
      · subst hda
        exact .inr ⟨shrinkToCorner_mem_cornerFloor_iff.2 hd,
          (shrinkToCorner_mem_faceSet_iff hca).2 hx⟩
      · exact .inl ⟨(range_shrinkToCorner a).subset (mem_range_self x),
          (shrinkToCorner_mem_faceSet_iff hca).2 hx, d, hdc,
          (shrinkToCorner_mem_faceSet_iff hda).2 hd⟩

/-- **The two sides at the corner form an arc.** -/
theorem exists_arc_cornerSides {a c : Fin 4} (hca : c ≠ a) :
    ∃ f : closedBall (0 : ℝ) 1 → stdSimplex ℝ (Fin 4),
      IsEmbedding f ∧ range f = cornerBody a ∩ faceBoundary c := by
  obtain ⟨b, d, hac, hab, had, hcb, hcd, hbd, hall⟩ :=
    (by decide : ∀ a c : Fin 4, c ≠ a → ∃ b d, a ≠ c ∧ a ≠ b ∧ a ≠ d ∧ c ≠ b ∧ c ≠ d ∧ b ≠ d ∧
      ∀ e, e = a ∨ e = c ∨ e = b ∨ e = d) a c hca
  let coord : ℝ → Fin 4 → ℝ := fun s e =>
    if e = b then max (-s) 0 / 4 else if e = d then max s 0 / 4
      else if e = a then 1 - (max (-s) 0 + max s 0) / 4 else 0
  have hmem : ∀ s : closedBall (0 : ℝ) 1, coord s ∈ stdSimplex ℝ (Fin 4) := by
    rintro ⟨s, hs⟩
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le] at hs
    refine ⟨fun e => ?_, ?_⟩
    · dsimp only [coord]
      split_ifs
      · positivity
      · positivity
      · rcases le_total 0 s with h | h <;> simp [h] <;> linarith
      · exact le_rfl
    · have hu : (Finset.univ : Finset (Fin 4)) = {a, c, b, d} := by
        ext e
        simpa using hall e
      rw [hu, Finset.sum_insert (by simp [hac, hab, had]), Finset.sum_insert (by simp [hcb, hcd]),
        Finset.sum_pair hbd]
      simp [coord, hab, had, hca, hcb, hcd, hbd.symm]
      ring
  let f : closedBall (0 : ℝ) 1 → stdSimplex ℝ (Fin 4) := fun s => ⟨coord s, hmem s⟩
  have happ : ∀ s e, (f s : Fin 4 → ℝ) e = coord s e := fun _ _ => rfl
  have hf : Continuous f := by
    refine (continuous_pi fun e => ?_).subtype_mk _
    dsimp only [coord]
    split_ifs <;> fun_prop
  have : CompactSpace (closedBall (0 : ℝ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  refine ⟨f, (hf.isClosedEmbedding fun s u h => Subtype.ext ?_).isEmbedding, ?_⟩
  · have hb := congrArg (fun y : stdSimplex ℝ (Fin 4) => (y : Fin 4 → ℝ) b) h
    have hd := congrArg (fun y : stdSimplex ℝ (Fin 4) => (y : Fin 4 → ℝ) d) h
    simp only [happ, coord, if_true, if_neg hbd.symm] at hb hd
    linarith [max_zero_sub_max_neg_zero_eq_self (s : ℝ), max_zero_sub_max_neg_zero_eq_self (u : ℝ)]
  ext y
  constructor
  · rintro ⟨⟨s, hs⟩, rfl⟩
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le] at hs
    refine ⟨?_, ?_, ?_⟩
    · show (3 : ℝ) / 4 ≤ coord s a
      simp only [coord, if_neg hab, if_neg had, if_true]
      rcases le_total 0 s with h | h <;> simp [h] <;> linarith
    · show coord s c = 0
      simp [coord, hcb, hcd, hca]
    · rcases le_total 0 s with h | h
      · exact ⟨b, hcb.symm, by show coord s b = 0; simp [coord, h]⟩
      · exact ⟨d, hcd.symm, by show coord s d = 0; simp [coord, hbd.symm, h]⟩
  · rintro ⟨hy, hc, e, hec, he⟩
    have hya : (3 : ℝ) / 4 ≤ (y : Fin 4 → ℝ) a := hy
    have hsum := add_four_eq_one y hac hab had hcb hcd hbd
    have hb0 : 0 ≤ (y : Fin 4 → ℝ) b := y.2.1 b
    have hd0 : 0 ≤ (y : Fin 4 → ℝ) d := y.2.1 d
    have hyc : (y : Fin 4 → ℝ) c = 0 := hc
    have hbd0 : (y : Fin 4 → ℝ) b = 0 ∨ (y : Fin 4 → ℝ) d = 0 := by
      rcases hall e with rfl | rfl | rfl | rfl
      · exact absurd (he.symm.trans_ge hya) (by norm_num)
      · exact absurd rfl hec
      · exact .inl he
      · exact .inr he
    refine ⟨⟨4 * ((y : Fin 4 → ℝ) d - (y : Fin 4 → ℝ) b), ?_⟩, DFunLike.ext _ _ fun i => ?_⟩
    · rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    · show coord _ i = (y : Fin 4 → ℝ) i
      rcases hbd0 with h | h <;> rcases hall i with rfl | rfl | rfl | rfl <;>
        simp [coord, hab, had, hca, hcb, hcd, hbd.symm, h, hd0, hb0, hyc] <;> linarith

end NormalSurfaces
