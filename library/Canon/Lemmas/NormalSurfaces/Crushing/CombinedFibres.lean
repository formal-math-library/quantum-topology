/-
The fibres of the parallel part of a flat normal surface.
-/
import Canon.Lemmas.NormalSurfaces.Crushing.ParallelFibres

/-!
# The fibres of the parallel part

The rooms between parallel discs and cells along the sides of the central regions together carry
one family of straight fibres, as soon as the latter lie among the central points, meet the faces
in their own segments or in those of the rooms between the outermost triangle and the first
square, and fill these rooms.

## Main definitions and results

* `NormalSurfaces.SegmentCells.sum`: two families of segment cells together.
* `NormalSurfaces.parallelCells`: the rooms as segment cells.
* `NormalSurfaces.IsCentralCells`, `NormalSurfaces.parallelFibres`: the family of all fibres.

This file contains lemmas and auxiliary definitions only.
-/

open Set NormalSurface TetrahedralGluing

noncomputable section

namespace NormalSurfaces

variable {τ ι κ : Type}

/-- Two families of segment cells together. -/
def SegmentCells.sum (S : SegmentCells τ ι) (T : SegmentCells τ κ)
    (h : ∀ i j, S.tet i = T.tet j → ∀ y ∈ S.carrier i, y ∉ T.carrier j) :
    SegmentCells τ (ι ⊕ κ) where
  tet := Sum.elim S.tet T.tet
  carrier := Sum.elim S.carrier T.carrier
  bottom := Sum.elim S.bottom T.bottom
  top := Sum.elim S.top T.top
  isClosed_carrier := Sum.rec S.isClosed_carrier T.isClosed_carrier
  continuousOn_bottom := Sum.rec S.continuousOn_bottom T.continuousOn_bottom
  continuousOn_top := Sum.rec S.continuousOn_top T.continuousOn_top
  ne := Sum.rec S.ne T.ne
  mem_segment := Sum.rec S.mem_segment T.mem_segment
  segPoint_mem := Sum.rec S.segPoint_mem T.segPoint_mem
  bottom_segPoint := Sum.rec S.bottom_segPoint T.bottom_segPoint
  top_segPoint := Sum.rec S.top_segPoint T.top_segPoint
  support := Sum.rec S.support T.support
  same := by
    rintro (i | i) (j | j) ht y hi hj
    exacts [S.same i j ht y hi hj, (h i j ht y hi hj).elim, (h j i ht.symm y hj hi).elim,
      T.same i j ht y hi hj]

variable {g : TetrahedralGluing τ} {x : τ × Fin 10 → ℕ} {η : ℝ}

/-- The rooms between parallel discs as segment cells. -/
def parallelCells (hx : IsFlatCoordinates g x) (hη : 0 < η) (hη' : η < 1 / 2) :
    SegmentCells τ (ParallelCell x) where
  tet P := P.1
  carrier P := parallelSet η P
  bottom P := parallelBottom η P
  top P := parallelTop η P
  isClosed_carrier P := isClosed_parallelSet P
  continuousOn_bottom P := (hx.continuousOn_parallelEnds hη hη' P).1
  continuousOn_top P := (hx.continuousOn_parallelEnds hη hη' P).2
  ne _ _ hy := hx.parallelBottom_ne hη hη' hy
  mem_segment _ _ hy := hx.exists_eq_segPoint_parallel hη hη' hy
  segPoint_mem _ _ hy s := (hx.segPoint_parallel hη hη' hy s).1
  bottom_segPoint _ _ hy s := (hx.segPoint_parallel hη hη' hy s).2.1
  top_segPoint _ _ hy s := (hx.segPoint_parallel hη hη' hy s).2.2.1
  support _ _ hy s c := (hx.segPoint_parallel hη hη' hy s).2.2.2 c
  same _ _ ht _ hi hj := by
    obtain rfl := hx.eq_of_mem_parallelSet hη ht hi hj
    exact Or.inl ⟨rfl, rfl⟩

variable (g x η)

/-- Segment cells along the sides of the central regions: they lie among the central points,
their traces on the faces are rooms between the outermost triangle and the first square or are
glued to one another, and they fill all these rooms. -/
structure IsCentralCells (T : SegmentCells τ κ) : Prop where
  /-- The cells lie beyond the outermost triangles and outside the squares. -/
  central : ∀ j, ∀ y ∈ T.carrier j, IsCentralPoint x η (T.tet j) y
  /-- The traces on the faces. -/
  face : ∀ j, ∀ y ∈ T.carrier j, ∀ f, (y : Fin 4 → ℝ) f = 0 →
    (∃ b i, b ≠ f ∧ i + 1 = triangles x (T.tet j) b ∧ i + 2 ≤ arcSum x (T.tet j, f) b ∧
      y ∈ stripSet x η (T.tet j) f b i ∧
      ((T.bottom j y = stripEnd x (T.tet j) f b (i + 1 + η) y ∧
          T.top j y = stripEnd x (T.tet j) f b (i + 2 - η) y) ∨
        (T.bottom j y = stripEnd x (T.tet j) f b (i + 2 - η) y ∧
          T.top j y = stripEnd x (T.tet j) f b (i + 1 + η) y))) ∨
    ∃ k, T.tet k = (g.partner (T.tet j, f)).1 ∧
      relabelPoint (g.vertexMap (T.tet j, f))⁻¹ y ∈ T.carrier k ∧
        ((T.bottom k (relabelPoint (g.vertexMap (T.tet j, f))⁻¹ y) =
            relabelPoint (g.vertexMap (T.tet j, f))⁻¹ (T.bottom j y) ∧
          T.top k (relabelPoint (g.vertexMap (T.tet j, f))⁻¹ y) =
            relabelPoint (g.vertexMap (T.tet j, f))⁻¹ (T.top j y)) ∨
        (T.bottom k (relabelPoint (g.vertexMap (T.tet j, f))⁻¹ y) =
            relabelPoint (g.vertexMap (T.tet j, f))⁻¹ (T.top j y) ∧
          T.top k (relabelPoint (g.vertexMap (T.tet j, f))⁻¹ y) =
            relabelPoint (g.vertexMap (T.tet j, f))⁻¹ (T.bottom j y)))
  /-- The rooms between the outermost triangle and the first square are filled. -/
  strip : ∀ t f b i, b ≠ f → i + 1 = triangles x t b → i + 2 ≤ arcSum x (t, f) b →
    ∀ y ∈ stripSet x η t f b i, ∃ j, T.tet j = t ∧ y ∈ T.carrier j ∧
      ((T.bottom j y = stripEnd x t f b (i + 1 + η) y ∧
          T.top j y = stripEnd x t f b (i + 2 - η) y) ∨
        (T.bottom j y = stripEnd x t f b (i + 2 - η) y ∧
          T.top j y = stripEnd x t f b (i + 1 + η) y))

variable {g x η}

/-- A central point is in no room. -/
theorem IsCentralPoint.notMem_parallelSet (hη : 0 < η) {P : ParallelCell x}
    {y : stdSimplex ℝ (Fin 4)} (hy : IsCentralPoint x η P.1 y) : y ∉ parallelSet η P := by
  intro hP
  obtain ⟨t, ⟨k, hk7⟩, i, hi⟩ := P
  dsimp only at hi hy
  obtain ⟨htri, hsq⟩ := hy
  have h1 := hP.1
  have h2 := hP.2
  simp only at h1 h2
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  by_cases hk : k < 4
  · obtain ⟨b, rfl⟩ : ∃ b : Fin 4, b.val = k := ⟨⟨k, hk⟩, rfl⟩
    simp only [discLevel, dif_pos hk, Fin.eta] at h2
    have hi' : i < triangles x t b - 1 := hi
    have : ((i + 2 : ℕ) : ℝ) ≤ triangles x t b := Nat.cast_le.2 (by omega)
    push_cast at this
    linarith [htri b]
  · obtain ⟨l, rfl⟩ : ∃ l : Fin 3, l.val + 4 = k := ⟨⟨k - 4, by omega⟩, by simp; omega⟩
    simp only [discLevel, dif_neg hk, Nat.add_sub_cancel, Fin.eta] at h1 h2
    have hi' : i < squares x t l - 1 := hi
    have : ((i + 2 : ℕ) : ℝ) ≤ squares x t l := Nat.cast_le.2 (by omega)
    push_cast at this
    rcases hsq l (by omega) with h | h <;> linarith

/-- A room and a cell along a central region are disjoint. -/
theorem IsCentralCells.not_mem (hη : 0 < η) {T : SegmentCells τ κ}
    (hT : IsCentralCells g x η T) (P : ParallelCell x) {j : κ} (ht : P.1 = T.tet j)
    {y : stdSimplex ℝ (Fin 4)} (hP : y ∈ parallelSet η P) : y ∉ T.carrier j := fun hj =>
  (ht.symm ▸ hT.central j y hj : IsCentralPoint x η P.1 y).notMem_parallelSet hη hP

/-- **All fibres of the parallel part in one family.** -/
def parallelFibres (hx : IsFlatCoordinates g x) (hη : 0 < η) (hη' : η < 1 / 2)
    (T : SegmentCells τ κ) (hT : IsCentralCells g x η T) :
    FibreFamily g (ParallelCell x ⊕ κ) where
  toSegmentCells := (parallelCells hx hη hη').sum T fun P _ ht _ hP => hT.not_mem hη P ht hP
  glued := by
    have hland : ∀ t f b i, b ≠ f → i + 2 ≤ arcSum x (t, f) b → ∀ y ∈ stripSet x η t f b i,
        ∃ P : ParallelCell x ⊕ κ, Sum.elim (fun P => P.1) T.tet P = (g.partner (t, f)).1 ∧
          relabelPoint (g.vertexMap (t, f))⁻¹ y ∈
            Sum.elim (fun P => parallelSet η P) T.carrier P ∧
          ((Sum.elim (parallelBottom η) T.bottom P (relabelPoint (g.vertexMap (t, f))⁻¹ y) =
              relabelPoint (g.vertexMap (t, f))⁻¹ (stripEnd x t f b (i + 1 + η) y) ∧
            Sum.elim (parallelTop η) T.top P (relabelPoint (g.vertexMap (t, f))⁻¹ y) =
              relabelPoint (g.vertexMap (t, f))⁻¹ (stripEnd x t f b (i + 2 - η) y)) ∨
          (Sum.elim (parallelBottom η) T.bottom P (relabelPoint (g.vertexMap (t, f))⁻¹ y) =
              relabelPoint (g.vertexMap (t, f))⁻¹ (stripEnd x t f b (i + 2 - η) y) ∧
            Sum.elim (parallelTop η) T.top P (relabelPoint (g.vertexMap (t, f))⁻¹ y) =
              relabelPoint (g.vertexMap (t, f))⁻¹ (stripEnd x t f b (i + 1 + η) y))) := by
      intro t f b i hb hi y hy
      obtain ⟨hi', hy', hlow⟩ := hx.stripEnd_glued hη hη' hb hi hy (r := (i : ℝ) + 1 + η)
        ⟨le_rfl, by linarith⟩
      obtain ⟨-, -, hhigh⟩ := hx.stripEnd_glued hη hη' hb hi hy (r := (i : ℝ) + 2 - η)
        ⟨by linarith, le_rfl⟩
      have hb' : g.vertexMap (t, f) b ≠ (g.partner (t, f)).2 :=
        g.vertexMap_self (t, f) ▸ (g.vertexMap (t, f)).injective.ne hb
      rw [← hlow, ← hhigh]
      by_cases hit : i + 1 = triangles x (g.partner (t, f)).1 (g.vertexMap (t, f) b)
      · obtain ⟨j, hj, hm, he⟩ := hT.strip _ _ _ i hb' hit hi' _ hy'
        exact ⟨Sum.inr j, hj, hm, he⟩
      · obtain ⟨P, hP, hm, he⟩ :=
          hx.exists_parallelCell_of_mem_stripSet hη hη' hb' hi' hit hy'
        exact ⟨Sum.inl P, hP, hm, he⟩
    rintro (P | j) y hy f hf
    · obtain ⟨b, i, hb, hi, -, hstrip, he⟩ := hx.exists_strip_of_mem_parallelSet hη hη' hy hf
      obtain ⟨Q, hQ, hm, hQe⟩ := hland P.1 f b i hb hi y hstrip
      refine ⟨Q, hQ, hm, ?_⟩
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2] at hQe
        exact hQe
      · rw [← h1, ← h2] at hQe
        exact hQe.symm
    · rcases hT.face j y hy f hf with ⟨b, i, hb, -, hi, hstrip, he⟩ | ⟨k, hk, hm, he⟩
      · obtain ⟨Q, hQ, hQm, hQe⟩ := hland (T.tet j) f b i hb hi y hstrip
        refine ⟨Q, hQ, hQm, ?_⟩
        rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [← h1, ← h2] at hQe
          exact hQe
        · rw [← h1, ← h2] at hQe
          exact hQe.symm
      · exact ⟨Sum.inr k, hk, hm, he⟩

end NormalSurfaces
