/-
Rows of points as families of centre points placed by strips, for the tensor product of the
category of coloured ribbon graphs between sequences (Turaev, Quantum invariants of knots and
3-manifolds, Chapter I).
-/
import Canon.Lemmas.RibbonGraph.BraidPaths
import Canon.Lemmas.RibbonGraph.MonoidalStructure

/-!
# Sequences placed by strips

A sequence of coloured signs is placed in the square by a family of strips: the entry `j` gives
the centre point of the strip `j`. The juxtaposition of two placed sequences is the concatenated
sequence placed by the strips of the two, retracted into the two halves of the square.

## Main definitions and results

* `RibbonGraphB.iSup_fin_length_append`: a supremum over the entries of a concatenated list.
* `RibbonGraphB.Boundary.centre`: the object with one point at the centre of the square.
* `RibbonGraphB.Block.strip`, `RibbonGraphB.Block.join`: equal strips, and the strips of a
  juxtaposition.
* `RibbonGraphB.Block.rect_comp_strip_left`, `RibbonGraphB.Block.rect_comp_strip_right`: the
  equal strips of a concatenated sequence are the compressed equal strips of the two
  sequences.
* `RibbonGraphB.Boundary.IsPlaced`: an object is a sequence placed by a family of strips.
* `RibbonGraphB.Boundary.IsPlaced.tensor`, `RibbonGraphB.Boundary.IsPlaced.tubeFigure_slide`.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff

universe w v u

noncomputable section

namespace RibbonGraphB

/-- A supremum over the entries of a concatenated list is the supremum over the entries of the
first list joined with the supremum over the entries of the second, whose places are shifted by
the length of the first. -/
theorem iSup_fin_length_append {α β : Type*} [CompleteLattice α] (L₁ L₂ : List β)
    (F : β → ℕ → α) :
    ⨆ j : Fin (L₁ ++ L₂).length, F ((L₁ ++ L₂).get j) j =
      (⨆ j : Fin L₁.length, F (L₁.get j) j) ⊔
        ⨆ j : Fin L₂.length, F (L₂.get j) (L₁.length + j) := by
  apply le_antisymm
  · refine iSup_le fun j => ?_
    by_cases h : (j : ℕ) < L₁.length
    · refine le_sup_of_le_left (le_iSup_of_le ⟨j, h⟩ ?_)
      simp only [List.get_eq_getElem, List.getElem_append_left h]
      exact le_rfl
    · have h2 : (j : ℕ) - L₁.length < L₂.length := by
        have := j.2
        simp only [List.length_append] at this
        omega
      refine le_sup_of_le_right (le_iSup_of_le ⟨(j : ℕ) - L₁.length, h2⟩ ?_)
      simp only [List.get_eq_getElem, List.getElem_append_right (not_lt.1 h)]
      rw [Nat.add_sub_cancel' (not_lt.1 h)]
  · refine sup_le (iSup_le fun j => ?_) (iSup_le fun j => ?_)
    · refine le_iSup_of_le ⟨j, by simp only [List.length_append]; omega⟩ ?_
      simp only [List.get_eq_getElem, List.getElem_append_left j.2]
      exact le_rfl
    · refine le_iSup_of_le ⟨L₁.length + j, by simp only [List.length_append]; omega⟩ ?_
      simp only [List.get_eq_getElem, List.getElem_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]
      exact le_rfl

variable {C : Type u}

/-- The centre of the square lies in the open square. -/
theorem centre_mem_openSquare : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ openSquare :=
  ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩

/-- The object with one point, at the centre of the square, framed by the first coordinate
direction, with the colour and the direction of an entry of a sequence. -/
def Boundary.centre (a : C × Bool) : Boundary C :=
  Boundary.point (1 / 2, 1 / 2) centre_mem_openSquare a.1 a.2

namespace Block

/-- The strip `j` of the `n` equal strips of the square, counted from `0` in the second
coordinate. -/
def strip (n j : ℕ) : Block :=
  rect 0 1 (j / n) (1 / n)

/-- The strips of a juxtaposition: the first `n` strips of the family `c`, retracted into the
half `y < 1 / 2` of the square, followed by the strips of the family `c'`, retracted into the
half `y > 1 / 2`. -/
def join (n : ℕ) (c c' : ℕ → Block) (j : ℕ) : Block :=
  if j < n then lHalf.comp (c j) else rHalf.comp (c' (j - n))

/-- The first strips of a juxtaposition. -/
theorem join_of_lt {n : ℕ} (c c' : ℕ → Block) {j : ℕ} (h : j < n) :
    join n c c' j = lHalf.comp (c j) :=
  if_pos h

/-- The last strips of a juxtaposition. -/
theorem join_add (n : ℕ) (c c' : ℕ → Block) (j : ℕ) :
    join n c c' (n + j) = rHalf.comp (c' j) := by
  rw [join, if_neg (by omega), Nat.add_sub_cancel_left]

/-- An equal strip is a rectangle. -/
theorem isRect_strip {n j : ℕ} (h : j < n) : IsRect (strip n j) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le j).trans_lt h
  have hj : (j : ℝ) + 1 ≤ n := by exact_mod_cast h
  refine isRect_rect one_pos (by positivity) le_rfl (by norm_num) (by positivity) ?_
  rw [← add_div, div_le_one hn]
  exact hj

/-- Equal strips follow each other. -/
theorem yBelow_strip {n i j : ℕ} (h : i < j) (hj : j < n) : YBelow (strip n i) (strip n j) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le j).trans_lt hj
  have hij : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
  show (i : ℝ) / n + 1 / n ≤ j / n
  rw [← add_div]
  exact div_le_div_of_nonneg_right hij hn.le

/-- The `n` equal strips form a configuration of strips. -/
theorem isStrip_strip (n : ℕ) : IsStrip fun j : Fin n => strip n j :=
  ⟨fun j => isRect_strip j.2, fun _ j h => yBelow_strip h j.2⟩

/-- The strips of a juxtaposition of two configurations of strips form a configuration of
strips. -/
theorem isStrip_join {n n' m : ℕ} {c c' : ℕ → Block} (hc : IsStrip fun j : Fin n => c j)
    (hc' : IsStrip fun j : Fin n' => c' j) (hm : m = n + n') :
    IsStrip fun j : Fin m => join n c c' j := by
  subst hm
  have hl : ∀ j : ℕ, j < n → IsRect (lHalf.comp (c j)) := fun j hj =>
    isRect_lHalf.comp (hc.1 ⟨j, hj⟩)
  have hr : ∀ j : ℕ, j < n' → IsRect (rHalf.comp (c' j)) := fun j hj =>
    isRect_rHalf.comp (hc'.1 ⟨j, hj⟩)
  have hlr : YBelow lHalf rHalf := by norm_num [YBelow, lHalf, rHalf, rect]
  refine ⟨fun j => ?_, fun i j hij => ?_⟩
  · show IsRect (join n c c' j)
    by_cases h : (j : ℕ) < n
    · rw [join_of_lt _ _ h]
      exact hl j h
    · obtain ⟨j', hj'⟩ : ∃ j', (j : ℕ) = n + j' := ⟨(j : ℕ) - n, by omega⟩
      rw [hj', join_add]
      exact hr j' (by have := j.2; omega)
  · have hij' : (i : ℕ) < j := hij
    show YBelow (join n c c' i) (join n c c' j)
    by_cases hj : (j : ℕ) < n
    · rw [join_of_lt _ _ hj, join_of_lt _ _ (hij'.trans hj)]
      exact (hc.2 ⟨i, hij'.trans hj⟩ ⟨j, hj⟩ hij').comp_left isRect_lHalf
    · obtain ⟨j', hj'⟩ : ∃ j', (j : ℕ) = n + j' := ⟨(j : ℕ) - n, by omega⟩
      have hj'' : j' < n' := by have := j.2; omega
      rw [hj', join_add]
      by_cases hi : (i : ℕ) < n
      · rw [join_of_lt _ _ hi]
        exact (hlr.comp_fst isRect_lHalf (hc.1 ⟨i, hi⟩)).comp_snd isRect_rHalf (hc'.1 ⟨j', hj''⟩)
      · obtain ⟨i', hi'⟩ : ∃ i', (i : ℕ) = n + i' := ⟨(i : ℕ) - n, by omega⟩
        rw [hi', join_add]
        exact (hc'.2 ⟨i', by omega⟩ ⟨j', hj''⟩ (by
          show i' < j'
          omega)).comp_left isRect_rHalf

/-- The first `n` of `n + n'` equal strips are the `n` equal strips, compressed into the strip
`y < n / (n + n')` of the square. -/
theorem rect_comp_strip_left {n j : ℕ} (n' : ℕ) (h : j < n) :
    (rect 0 1 0 (n / (n + n'))).comp (strip n j) = strip (n + n') j := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le _).trans_lt h
  have hN : (0 : ℝ) < (n : ℝ) + n' := by positivity
  have e₁ : (0 : ℝ) + 1 * 0 = 0 := by ring
  have e₂ : (0 : ℝ) + (n : ℝ) / (n + n') * (j / n) = j / ((n : ℝ) + n') := by
    field_simp
    ring
  have e₃ : (n : ℝ) / (n + n') * (1 / n) = 1 / ((n : ℝ) + n') := by
    field_simp
  simp only [strip, comp_rect, Nat.cast_add, e₁, e₂, e₃, mul_one]

/-- The last `n'` of `n + n'` equal strips are the `n'` equal strips, compressed into the strip
`y > n / (n + n')` of the square. -/
theorem rect_comp_strip_right {n' j : ℕ} (n : ℕ) (h : j < n') :
    (rect 0 1 (n / (n + n')) (n' / (n + n'))).comp (strip n' j) = strip (n + n') (n + j) := by
  have hn : (0 : ℝ) < n' := by exact_mod_cast (Nat.zero_le _).trans_lt h
  have hN : (0 : ℝ) < (n : ℝ) + n' := by positivity
  have e₁ : (0 : ℝ) + 1 * 0 = 0 := by ring
  have e₂ : (n : ℝ) / (n + n') + (n' : ℝ) / (n + n') * (j / n') =
      ((n : ℝ) + j) / ((n : ℝ) + n') := by
    field_simp
  have e₃ : (n' : ℝ) / (n + n') * (1 / n') = 1 / ((n : ℝ) + n') := by
    field_simp
  simp only [strip, comp_rect, Nat.cast_add, e₁, e₂, e₃, mul_one]

end Block

namespace Boundary

/-- The object `X` is the sequence `L` placed by the family of blocks `c`: its points are the
centre points of the entries of `L`, the entry `j` moved by the block `c j`. -/
def IsPlaced (X : Boundary C) (L : List (C × Bool)) (c : ℕ → Block) : Prop :=
  X.pts = ⋃ j : Fin L.length, movePt (c j) '' (centre (L.get j)).pts

/-- Two objects that are the same sequence placed by the same blocks are equal. -/
theorem IsPlaced.eq {X Y : Boundary C} {L : List (C × Bool)} {c : ℕ → Block}
    (hX : X.IsPlaced L c) (hY : Y.IsPlaced L c) : X = Y :=
  eq_of_pts_eq (hX.trans hY.symm)

/-- The object without points is the empty sequence, placed by any blocks. -/
theorem isPlaced_empty (c : ℕ → Block) : (empty : Boundary C).IsPlaced [] c := by
  show (∅ : Set _) = _
  symm
  rw [iUnion_eq_empty]
  exact fun j => absurd j.2 (by simp)

/-- The juxtaposition of two placed sequences is the concatenated sequence, placed by the
strips of the juxtaposition. -/
theorem IsPlaced.tensor {X X' : Boundary C} {L L' : List (C × Bool)} {c c' : ℕ → Block}
    (hX : X.IsPlaced L c) (hX' : X'.IsPlaced L' c') :
    (X.tensor X').IsPlaced (L ++ L') (Block.join L.length c c') := by
  unfold IsPlaced at hX hX' ⊢
  have h := iSup_fin_length_append L L' fun (a : C × Bool) (j : ℕ) =>
    movePt (Block.join L.length c c' j) '' (centre a).pts
  simp only [iSup_eq_iUnion] at h
  rw [h]
  show movePt Block.lHalf '' X.pts ∪ movePt Block.rHalf '' X'.pts = _
  rw [hX, hX', image_iUnion, image_iUnion]
  congr 1
  · refine iUnion_congr fun j => ?_
    rw [Block.join_of_lt _ _ j.2, image_movePt_comp]
  · refine iUnion_congr fun j => ?_
    rw [Block.join_add, image_movePt_comp]

/-- The vertical ribbons over a placed sequence, carried along a straight path of blocks, are
the vertical ribbons over the centre points of its entries, carried along the straight paths of
the composite blocks. -/
theorem IsPlaced.tubeFigure_slide [Category.{v} C] {X : Boundary C} {L : List (C × Bool)}
    {c : ℕ → Block} (hX : X.IsPlaced L c) (m m' : Block) :
    X.tubeFigure (Block.slide m m') = ⨆ j : Fin L.length,
      (centre (L.get j)).tubeFigure (Block.slide (m.comp (c j)) (m'.comp (c j))) := by
  have h := cylinder_eq_iSup (fun j : Fin L.length => centre (L.get j)) (fun j => c j) hX
  show X.cylinder.map (Block.tube (Block.slide m m')) = _
  rw [h, Figure.map_iSup]
  refine iSup_congr fun j => ?_
  rw [tubeFigure_map_tube _ (Block.contDiff_slide m m') contDiff_const]
  congr 1
  funext t
  exact Block.slide_comp m m' _ t

end Boundary

end RibbonGraphB

end
