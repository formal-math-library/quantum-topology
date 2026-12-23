/-
Vertical ribbons carried along paths of block configurations as morphisms between ribbon
diagrams over the square: composition, naturality, and the straight slides between
configurations of strips (Cooke, Excision of skein categories and factorisation homology,
Remark 1.7).
-/
import Canon.Lemmas.RibbonGraph.TubeCalculus

/-!
# Vertical ribbons carried along paths

The structure morphisms of the category of ribbon diagrams over the square are given by the
vertical ribbons over a family of objects, carried along a path of block configurations.

## Main results

* `RibbonGraphB.Block.homotopic_concat_const`: resting and then running along a path is
  homotopic to running along it and then resting.
* `RibbonGraphB.isomorphic_stack_tubeFigure`: the stack of the vertical ribbons carried along two
  paths consists of the vertical ribbons carried along the concatenated path, or any path
  homotopic to it.
* `RibbonGraphB.isomorphic_stack_tubes_comm`: vertical ribbons carried along a path commute with
  the diagrams inside its tubes.
* `RibbonGraphB.Block.IsStrip`: a configuration of rectangles that follow each other in the
  second coordinate; any two paths of such configurations with the same ends are homotopic
  (`RibbonGraphB.Block.homotopic_of_isStrip`).
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

namespace Block

section Paths

variable {ι : Type*} [Fintype ι]

/-- Resting at the start of a path and then running along it is homotopic to running along it
and then resting at its end. -/
theorem homotopic_concat_const {P : ℝ → ι → Block} (hP : IsPath P) :
    Homotopic (concat (fun _ => P 0) P) (concat P fun _ => P 1) := by
  obtain ⟨δ, hδ, h0, h1⟩ := hP.const_near
  have e1 : concat (fun _ => P 0) P = fun t => P (2 * t - 1) := by
    funext t
    simp [concat]
  have e2 : concat P (fun _ => P 1) = fun t => P (2 * t) := by
    funext t
    simp [concat]
  rw [e1, e2]
  refine Relation.EqvGen.rel _ _ ⟨fun u t => P (2 * t - 1 + u), ?_, fun u _ t => hP.isConfig _,
    ⟨δ / 2, by positivity, fun u hu t ht => ?_⟩, fun t => by simp, fun t => ?_⟩
  · exact hP.contDiff.comp
      (((contDiff_const.mul contDiff_snd).sub contDiff_const).add contDiff_fst)
  · show P (2 * t - 1 + u) = P (2 * t - 1)
    rcases ht with ht | ht
    · rw [h0 (2 * t - 1 + u) (by linarith [hu.2]), h0 (2 * t - 1) (by linarith)]
    · rw [h1 (2 * t - 1 + u) (by linarith [hu.1]), h1 (2 * t - 1) (by linarith)]
  · exact congrArg P (by ring)

end Paths

/-- A straight path of blocks from a block to itself rests at the block. -/
theorem slide_self (m : Block) (t : ℝ) : slide m m t = m := by
  rw [slide, ← add_smul]
  simp

/-- Composing with a fixed block on the outside commutes with a straight path of blocks. -/
theorem comp_slide (n m m' : Block) (t : ℝ) :
    n.comp (slide m m' t) = slide (n.comp m) (n.comp m') t :=
  comp_combo_right _ n m m'

/-- Composing with a fixed block on the inside commutes with a straight path of blocks. -/
theorem slide_comp (m m' n : Block) (t : ℝ) :
    (slide m m' t).comp n = slide (m.comp n) (m'.comp n) t :=
  comp_combo_left _ m m' n

/-- A configuration of strips: a family of rectangles, indexed by the first natural numbers,
that follow each other in the second coordinate in the order of their indices. -/
def IsStrip {n : ℕ} (c : Fin n → Block) : Prop :=
  (∀ j, IsRect (c j)) ∧ ∀ i j, i < j → YBelow (c i) (c j)

variable {n : ℕ}

/-- A configuration of strips is a block configuration. -/
theorem IsStrip.isConfig {c : Fin n → Block} (hc : IsStrip c) : IsConfig c :=
  isConfig_of_isRect hc.1 fun i j hij => by
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨0, hc.2 i j h⟩
    · exact ⟨1, hc.2 j i h⟩

/-- The convex combinations of two configurations of strips are configurations of strips. -/
theorem IsStrip.combo {c c' : Fin n → Block} (hc : IsStrip c) (hc' : IsStrip c') {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : IsStrip ((1 - u) • c + u • c') :=
  ⟨fun j => (hc.1 j).combo (hc'.1 j) hu,
    fun i j hij => YBelow.combo (hc.2 i j hij) (hc'.2 i j hij) hu⟩

/-- The straight slide from a configuration of strips to another consists of configurations of
strips. -/
theorem IsStrip.slide {c c' : Fin n → Block} (hc : IsStrip c) (hc' : IsStrip c') (t : ℝ) :
    IsStrip fun j => slide (c j) (c' j) t :=
  hc.combo hc' ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩

/-- The straight slide from a configuration of strips to another is a path of block
configurations. -/
theorem isPath_slide_of_isStrip {c c' : Fin n → Block} (hc : IsStrip c) (hc' : IsStrip c') :
    IsPath fun t j => slide (c j) (c' j) t :=
  isPath_slide fun _ hu => (hc.combo hc' hu).isConfig

/-- Two paths of configurations of strips with the same start and the same end are
homotopic. -/
theorem homotopic_of_isStrip {P P' : ℝ → Fin n → Block} (hP : IsPath P) (hP' : IsPath P')
    (h0 : P 0 = P' 0) (h1 : P 1 = P' 1) (hs : ∀ t, IsStrip (P t)) (hs' : ∀ t, IsStrip (P' t)) :
    Homotopic P P' := by
  obtain ⟨δ, hδ, hP0, hP1⟩ := hP.const_near
  obtain ⟨δ', hδ', hP'0, hP'1⟩ := hP'.const_near
  refine homotopic_of_isRect_yBelow hP.contDiff hP'.contDiff (fun t => (hs t).1)
    (fun t => (hs' t).1) (fun t => (hs t).2) (fun t => (hs' t).2) (lt_min hδ hδ') fun t ht => ?_
  rcases ht with ht | ht
  · rw [hP0 t (ht.trans (min_le_left _ _)), hP'0 t (ht.trans (min_le_right _ _)), h0]
  · rw [hP1 t (by linarith [min_le_left δ δ']), hP'1 t (by linarith [min_le_right δ δ']), h1]

/-- The concatenation of two paths of configurations of strips consists of configurations of
strips. -/
theorem isStrip_concat {P Q : ℝ → Fin n → Block} (hP : IsPath P) (hQ : IsPath Q)
    (h : P 1 = Q 0) (hs : ∀ t, IsStrip (P t)) (hs' : ∀ t, IsStrip (Q t)) (t : ℝ) :
    IsStrip (concat P Q t) := by
  rcases le_total t (1 / 2) with ht | ht
  · rw [concat_of_le P hQ ht]
    exact hs _
  · rw [concat_of_ge hP h ht]
    exact hs' _

end Block

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The vertical ribbons over a family of objects carried along a path of blocks are the
diagrams of vertical ribbons over the objects inside the tubes of the path. -/
theorem Boundary.iSup_tubeFigure_eq {κ : Type*} (A : κ → Boundary C) (P : ℝ → κ → Block) :
    ⨆ j, (A j).tubeFigure (fun t => P t j) =
      ⨆ j, (A j).cylinderDiagram.figure.map (Block.tube fun t => P t j) :=
  iSup_congr fun j => by
    rw [Boundary.figure_cylinderDiagram]
    rfl

/-- **Composition of vertical ribbons carried along paths.** The stack of the vertical ribbons
over a family of objects carried along a path, below the same ribbons carried along a second
path that starts where the first ends, is isomorphic to the vertical ribbons carried along any
path homotopic to the concatenation of the two. -/
theorem isomorphic_stack_tubeFigure {κ : Type} [Fintype κ] (A : κ → Boundary C)
    {P Q R : ℝ → κ → Block} (hP : Block.IsPath P) (hQ : Block.IsPath Q) (hPQ : P 1 = Q 0)
    (hR : Block.Homotopic (Block.concat P Q) R) {X Y Z : Boundary C}
    (hX : X.pts = ⋃ j, Boundary.movePt (P 0 j) '' (A j).pts)
    (hZ : Z.pts = ⋃ j, Boundary.movePt (Q 1 j) '' (A j).pts)
    {E : Diagram X Y} {E' : Diagram Y Z} {S E'' : Diagram X Z}
    (hE : E.figure = ⨆ j, (A j).tubeFigure fun t => P t j)
    (hE' : E'.figure = ⨆ j, (A j).tubeFigure fun t => Q t j) (hS : E.IsStack E' S)
    (hE'' : E''.figure = ⨆ j, (A j).tubeFigure fun t => R t j) : S.Isomorphic E'' := by
  choose W hW using fun j => (A j).cylinderDiagram.exists_isStack (A j).cylinderDiagram
  have hWV : ∀ j, (W j).Isomorphic (A j).cylinderDiagram := fun j =>
    Diagram.isomorphic_of_isStack_cylinder _ _ _ (A j).isVertical_cylinderDiagram (hW j)
  have hSfig := Diagram.IsStack.figure_tubes hW hP hQ hPQ
    (hE.trans (Boundary.iSup_tubeFigure_eq A P)) (hE'.trans (Boundary.iSup_tubeFigure_eq A Q)) hS
  refine isomorphic_tubes hWV (hP.concat hQ hPQ) hR ?_ ?_ hSfig
    (hE''.trans (Boundary.iSup_tubeFigure_eq A R))
  · rw [Block.concat_zero P hQ]
    exact hX
  · rw [Block.concat_one hP hPQ]
    exact hZ

/-- **Naturality of vertical ribbons carried along a path.** Let a family of diagrams sit
inside the blocks of the start of a path of block configurations, below the vertical ribbons
over their tops carried along the path. This stack is isomorphic to the stack of the vertical
ribbons over their bottoms carried along the path, below the family of diagrams inside the
blocks of the end of the path. -/
theorem isomorphic_stack_tubes_comm {κ : Type} [Fintype κ] {A B : κ → Boundary C}
    (D : ∀ j, Diagram (A j) (B j)) {P : ℝ → κ → Block} (hP : Block.IsPath P)
    {X₀ X₁ Y₀ Y₁ : Boundary C}
    (hX₀ : X₀.pts = ⋃ j, Boundary.movePt (P 0 j) '' (A j).pts)
    (hY₁ : Y₁.pts = ⋃ j, Boundary.movePt (P 1 j) '' (B j).pts)
    {T : Diagram X₀ Y₀} {M : Diagram Y₀ Y₁} {M' : Diagram X₀ X₁} {T' : Diagram X₁ Y₁}
    (hT : T.figure = ⨆ j, (D j).figure.map (Block.tube fun _ => P 0 j))
    (hM : M.figure = ⨆ j, (B j).tubeFigure fun t => P t j)
    (hM' : M'.figure = ⨆ j, (A j).tubeFigure fun t => P t j)
    (hT' : T'.figure = ⨆ j, (D j).figure.map (Block.tube fun _ => P 1 j))
    {L R : Diagram X₀ Y₁} (hL : T.IsStack M L) (hR : M'.IsStack T' R) : L.Isomorphic R := by
  have hc0 : Block.IsPath fun _ : ℝ => P 0 := Block.isPath_const (hP.isConfig 0)
  have hc1 : Block.IsPath fun _ : ℝ => P 1 := Block.isPath_const (hP.isConfig 1)
  choose S hS using fun j => (D j).exists_isStack (B j).cylinderDiagram
  choose S' hS' using fun j => (A j).cylinderDiagram.exists_isStack (D j)
  have hSD : ∀ j, (S j).Isomorphic (S' j) := fun j =>
    Relation.EqvGen.trans _ _ _
      (Diagram.isomorphic_of_isStack_cylinder _ _ _ (B j).isVertical_cylinderDiagram (hS j))
      (Relation.EqvGen.symm _ _
        (Diagram.isomorphic_of_cylinder_isStack _ _ _ (A j).isVertical_cylinderDiagram (hS' j)))
  have hLfig := Diagram.IsStack.figure_tubes hS hc0 hP rfl hT
    (hM.trans (Boundary.iSup_tubeFigure_eq B P)) hL
  have hRfig := Diagram.IsStack.figure_tubes hS' hP hc1 rfl
    (hM'.trans (Boundary.iSup_tubeFigure_eq A P)) hT' hR
  refine isomorphic_tubes hSD (hc0.concat hP rfl) (Block.homotopic_concat_const hP) ?_ ?_
    hLfig hRfig
  · rw [Block.concat_zero _ hP]
    exact hX₀
  · rw [Block.concat_one hc0 rfl]
    exact hY₁

end RibbonGraphB

end
