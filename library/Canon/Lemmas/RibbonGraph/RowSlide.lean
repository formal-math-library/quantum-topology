/-
Straight slides of sequences placed by strips: composition, juxtaposition, and the associator
and the unitors of juxtaposition as slides (Turaev, Quantum invariants of knots and
3-manifolds, Chapter I).
-/
import Canon.Lemmas.RibbonGraph.RowFamily

/-!
# Slides of placed sequences

The straight slide of a sequence from one family of strips to another is a morphism of the
category of ribbon diagrams over the square. Slides compose, the slide from a family of strips
to itself is the identity, the juxtaposition of two slides is the slide of the concatenated
sequence, and the associator and the unitors of juxtaposition, at placed sequences, are slides.

## Main definitions and results

* `RibbonGraphB.RibbonCat.lineHom`: the slide of a placed sequence.
* `RibbonGraphB.RibbonCat.stackHom_lineHom`, `RibbonGraphB.RibbonCat.lineHom_self`.
* `RibbonGraphB.RibbonCat.tensorHom_lineHom`: the juxtaposition of two slides.
* `RibbonGraphB.RibbonCat.assocHom_eq_lineHom`, `RibbonGraphB.RibbonCat.leftUnitorHom_eq_lineHom`,
  `RibbonGraphB.RibbonCat.rightUnitorHom_eq_lineHom`.
* `RibbonGraphB.Boundary.IsPlaced.tubeFigure_join`: the ribbons that join two sequences placed
  by equal strips to the concatenated sequence placed by equal strips are the ribbons of a
  slide.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff

universe w v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace RibbonCat

variable (k : Type w) [CommRing k]

/-- The slide of a placed sequence: the morphism given by the vertical ribbons over the centre
points of the entries of the sequence `L`, each carried along the straight path of blocks from
its strip in the family `c` to its strip in the family `c'`. -/
def lineHom (L : List (C × Bool)) {c c' : ℕ → Block}
    (hc : Block.IsStrip fun j : Fin L.length => c j)
    (hc' : Block.IsStrip fun j : Fin L.length => c' j) {X Y : Boundary C}
    (hX : X.IsPlaced L c) (hY : Y.IsPlaced L c') : RibbonCat.Hom k X Y :=
  slideHom k (fun j : Fin L.length => Boundary.centre (L.get j)) hc hc' hX hY

variable {k}

/-- The composite of two slides of a placed sequence is the slide from the first family of
strips to the last. -/
theorem stackHom_lineHom {L : List (C × Bool)} {c c' c'' : ℕ → Block}
    (hc : Block.IsStrip fun j : Fin L.length => c j)
    (hc' : Block.IsStrip fun j : Fin L.length => c' j)
    (hc'' : Block.IsStrip fun j : Fin L.length => c'' j) {X Y Z : Boundary C}
    (hX : X.IsPlaced L c) (hY : Y.IsPlaced L c') (hZ : Z.IsPlaced L c'') :
    stackHom k (lineHom k L hc hc' hX hY) (lineHom k L hc' hc'' hY hZ) =
      lineHom k L hc hc'' hX hZ :=
  stackHom_slideHom k hc hc' hc'' hX hY hZ

/-- The slide of a placed sequence from a family of strips to itself is the identity. -/
theorem lineHom_self {L : List (C × Bool)} {c : ℕ → Block}
    (hc : Block.IsStrip fun j : Fin L.length => c j) {X : Boundary C} (hX : X.IsPlaced L c) :
    lineHom k L hc hc hX hX = idHom k X :=
  slideHom_self k hc hX

/-- The juxtaposition of the slides of two placed sequences is the slide of the concatenated
sequence. -/
theorem tensorHom_lineHom {L₁ L₂ : List (C × Bool)} {c₁ d₁ c₂ d₂ : ℕ → Block}
    (hc₁ : Block.IsStrip fun j : Fin L₁.length => c₁ j)
    (hd₁ : Block.IsStrip fun j : Fin L₁.length => d₁ j)
    (hc₂ : Block.IsStrip fun j : Fin L₂.length => c₂ j)
    (hd₂ : Block.IsStrip fun j : Fin L₂.length => d₂ j) {X₁ Y₁ X₂ Y₂ : Boundary C}
    (hX₁ : X₁.IsPlaced L₁ c₁) (hY₁ : Y₁.IsPlaced L₁ d₁) (hX₂ : X₂.IsPlaced L₂ c₂)
    (hY₂ : Y₂.IsPlaced L₂ d₂) :
    tensorHom k (lineHom k L₁ hc₁ hd₁ hX₁ hY₁) (lineHom k L₂ hc₂ hd₂ hX₂ hY₂) =
      lineHom k (L₁ ++ L₂) (Block.isStrip_join hc₁ hc₂ List.length_append)
        (Block.isStrip_join hd₁ hd₂ List.length_append) (hX₁.tensor hX₂) (hY₁.tensor hY₂) := by
  unfold lineHom
  apply tensorHom_slideHom
  refine (iSup_fin_length_append L₁ L₂ fun (a : C × Bool) (j : ℕ) =>
    (Boundary.centre a).tubeFigure
      (Block.slide (Block.join L₁.length c₁ c₂ j) (Block.join L₁.length d₁ d₂ j))).trans ?_
  rw [Figure.map_iSup, Figure.map_iSup]
  congr 1
  · refine iSup_congr fun j => ?_
    rw [Block.join_of_lt _ _ j.2, Block.join_of_lt _ _ j.2, Boundary.tubeFigure_slide_map]
  · refine iSup_congr fun j => ?_
    rw [Block.join_add, Block.join_add, Boundary.tubeFigure_slide_map]

/-- The associator of juxtaposition, at three placed sequences, is the slide of the
concatenated sequence. -/
theorem assocHom_eq_lineHom {L₁ L₂ L₃ : List (C × Bool)} {c₁ c₂ c₃ : ℕ → Block}
    {X₁ X₂ X₃ : Boundary C} (hX₁ : X₁.IsPlaced L₁ c₁) (hX₂ : X₂.IsPlaced L₂ c₂)
    (hX₃ : X₃.IsPlaced L₃ c₃)
    (hS : Block.IsStrip fun j : Fin ((L₁ ++ L₂) ++ L₃).length =>
      Block.join (L₁ ++ L₂).length (Block.join L₁.length c₁ c₂) c₃ j)
    (hT : Block.IsStrip fun j : Fin ((L₁ ++ L₂) ++ L₃).length =>
      Block.join L₁.length c₁ (Block.join L₂.length c₂ c₃) j)
    (hP : ((X₁.tensor X₂).tensor X₃).IsPlaced ((L₁ ++ L₂) ++ L₃)
      (Block.join (L₁ ++ L₂).length (Block.join L₁.length c₁ c₂) c₃))
    (hQ : (X₁.tensor (X₂.tensor X₃)).IsPlaced ((L₁ ++ L₂) ++ L₃)
      (Block.join L₁.length c₁ (Block.join L₂.length c₂ c₃))) :
    assocHom k X₁ X₂ X₃ = lineHom k ((L₁ ++ L₂) ++ L₃) hS hT hP hQ := by
  unfold assocHom lineHom
  apply slideHom_eq_of_figure
  rw [iSup_fin_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  rw [hX₁.tubeFigure_slide, hX₂.tubeFigure_slide, hX₃.tubeFigure_slide]
  refine Eq.symm ((iSup_fin_length_append (L₁ ++ L₂) L₃ fun (a : C × Bool) (j : ℕ) =>
    (Boundary.centre a).tubeFigure
      (Block.slide (Block.join (L₁ ++ L₂).length (Block.join L₁.length c₁ c₂) c₃ j)
        (Block.join L₁.length c₁ (Block.join L₂.length c₂ c₃) j))).trans ?_)
  rw [iSup_fin_length_append L₁ L₂ fun (a : C × Bool) (j : ℕ) =>
    (Boundary.centre a).tubeFigure
      (Block.slide (Block.join (L₁ ++ L₂).length (Block.join L₁.length c₁ c₂) c₃ j)
        (Block.join L₁.length c₁ (Block.join L₂.length c₂ c₃) j))]
  congr 1
  · congr 1
    · refine iSup_congr fun j => ?_
      have h1 : (j : ℕ) < (L₁ ++ L₂).length := by
        simp only [List.length_append]
        omega
      rw [Block.join_of_lt _ _ h1, Block.join_of_lt _ _ j.2, Block.join_of_lt _ _ j.2]
      simp only [Block.comp_assoc]
    · refine iSup_congr fun j => ?_
      have h1 : L₁.length + (j : ℕ) < (L₁ ++ L₂).length := by
        simp only [List.length_append]
        omega
      rw [Block.join_of_lt _ _ h1, Block.join_add, Block.join_add, Block.join_of_lt _ _ j.2]
      simp only [Block.comp_assoc]
  · refine iSup_congr fun j => ?_
    rw [Block.join_add]
    have h1 : (L₁ ++ L₂).length + (j : ℕ) = L₁.length + (L₂.length + j) := by
      simp only [List.length_append]
      omega
    rw [h1, Block.join_add, Block.join_add]
    simp only [Block.comp_assoc]

/-- The left unitor of juxtaposition, at a placed sequence, is a slide of the sequence. -/
theorem leftUnitorHom_eq_lineHom {L : List (C × Bool)} {c : ℕ → Block}
    (hc : Block.IsStrip fun j : Fin L.length => c j) {X : Boundary C} (hX : X.IsPlaced L c)
    (c₀ : ℕ → Block) (hS : Block.IsStrip fun j : Fin L.length => Block.join 0 c₀ c j)
    (hP : (Boundary.empty.tensor X).IsPlaced L (Block.join 0 c₀ c)) :
    leftUnitorHom k X = lineHom k L hS hc hP hX := by
  unfold leftUnitorHom lineHom
  apply slideHom_eq_of_figure
  rw [iSup_const, hX.tubeFigure_slide]
  refine iSup_congr fun j => ?_
  have h := Block.join_add 0 c₀ c j
  rw [Nat.zero_add] at h
  rw [h, Block.one_comp]

/-- The right unitor of juxtaposition, at a placed sequence, is a slide of the sequence. -/
theorem rightUnitorHom_eq_lineHom {L : List (C × Bool)} {c : ℕ → Block}
    (hc : Block.IsStrip fun j : Fin L.length => c j) {X : Boundary C} (hX : X.IsPlaced L c)
    (c₀ : ℕ → Block) (hS : Block.IsStrip fun j : Fin L.length => Block.join L.length c c₀ j)
    (hP : (X.tensor Boundary.empty).IsPlaced L (Block.join L.length c c₀)) :
    rightUnitorHom k X = lineHom k L hS hc hP hX := by
  unfold rightUnitorHom lineHom
  apply slideHom_eq_of_figure
  rw [iSup_const, hX.tubeFigure_slide]
  refine iSup_congr fun j => ?_
  rw [Block.join_of_lt _ _ j.2, Block.one_comp]

end RibbonCat

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The ribbons that join two sequences placed by equal strips, set side by side, to the
concatenated sequence placed by equal strips are the vertical ribbons over the centre points of
its entries, each carried along the straight path of blocks from its strip in the juxtaposition
to its strip in the concatenated sequence. -/
theorem Boundary.IsPlaced.tubeFigure_join {X X' : Boundary C} {L L' : List (C × Bool)}
    (hX : X.IsPlaced L (Block.strip L.length)) (hX' : X'.IsPlaced L' (Block.strip L'.length)) :
    X.tubeFigure (Block.slide Block.lHalf
          (Block.rect 0 1 0 (L.length / (L.length + L'.length)))) ⊔
        X'.tubeFigure (Block.slide Block.rHalf
          (Block.rect 0 1 (L.length / (L.length + L'.length))
            (L'.length / (L.length + L'.length)))) =
      ⨆ j : Fin (L ++ L').length,
        (Boundary.centre ((L ++ L').get j)).tubeFigure
          (Block.slide (Block.join L.length (Block.strip L.length) (Block.strip L'.length) j)
            (Block.strip (L ++ L').length j)) := by
  refine Eq.symm ((iSup_fin_length_append L L' fun (a : C × Bool) (j : ℕ) =>
    (Boundary.centre a).tubeFigure
      (Block.slide (Block.join L.length (Block.strip L.length) (Block.strip L'.length) j)
        (Block.strip (L ++ L').length j))).trans ?_)
  rw [hX.tubeFigure_slide, hX'.tubeFigure_slide]
  congr 1
  · refine iSup_congr fun j => ?_
    rw [Block.join_of_lt _ _ j.2, List.length_append, Block.rect_comp_strip_left _ j.2]
  · refine iSup_congr fun j => ?_
    rw [Block.join_add, List.length_append, Block.rect_comp_strip_right _ j.2]

end RibbonGraphB

end
