/-
Juxtapositions and regroupings of the morphisms of ribbon diagrams given by paths of block
configurations (Cooke, Excision of skein categories and factorisation homology, Remark 1.7).
-/
import Canon.Lemmas.RibbonGraph.PathHom
import Canon.Lemmas.RibbonGraph.TensorHom

/-!
# Juxtaposition of vertical ribbons carried along paths

The figure of the vertical ribbons over an object carried along a path of blocks behaves well
under moving it by a further block, under the tensor product of objects and for the unit
object. This turns identities between morphisms given by paths of block configurations, and
their juxtapositions, into identities between figures.

## Main results

* `RibbonGraphB.Boundary.tubeFigure_tensor`: the ribbons over a tensor product, carried along a
  path, are the ribbons over the two factors carried along the path in their halves.
* `RibbonGraphB.RibbonCat.tensorHom_pathHom`: the juxtaposition of the morphisms given by two
  paths is the morphism given by a path, when the figures agree.
* `RibbonGraphB.RibbonCat.pathHom_eq_of_figure`: two paths over two families of objects give the
  same morphism when the figures agree.
* `RibbonGraphB.RibbonCat.stackHom_toHom_pathHom`: the vertical ribbons carried along a path
  commute with the diagrams formed inside its blocks.
* `RibbonGraphB.RibbonCat.hom_induction`: induction on morphisms, down to single diagrams.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe w v u

noncomputable section

namespace RibbonGraphB

/-- A supremum over four indices is the supremum of the four terms. -/
theorem iSup_fin_four {α : Type*} [CompleteLattice α] (f : Fin 4 → α) :
    ⨆ j, f j = f 0 ⊔ f 1 ⊔ f 2 ⊔ f 3 := by
  apply le_antisymm
  · apply iSup_le
    intro j
    fin_cases j
    · exact le_sup_of_le_left (le_sup_of_le_left le_sup_left)
    · exact le_sup_of_le_left (le_sup_of_le_left le_sup_right)
    · exact le_sup_of_le_left le_sup_right
    · exact le_sup_right
  · exact sup_le (sup_le (sup_le (le_iSup f 0) (le_iSup f 1)) (le_iSup f 2)) (le_iSup f 3)

/-- A single rectangle is a configuration of strips. -/
theorem Block.isStrip_single {m : Block} (h : Block.IsRect m) :
    Block.IsStrip fun _ : Fin 1 => m :=
  ⟨fun _ => h, fun i j hij => absurd (Subsingleton.elim i j) hij.ne⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Boundary

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The vertical ribbons over an object carried along a path of blocks and then moved by a
second path are the vertical ribbons carried along the path of the composite blocks. -/
theorem tubeFigure_map_tube (A : Boundary C) {P Q : ℝ → Block} (hP : ContDiff ℝ ∞ P)
    (hQ : ContDiff ℝ ∞ Q) :
    (A.tubeFigure Q).map (Block.tube P) = A.tubeFigure fun t => (P t).comp (Q t) :=
  Figure.map_tube_tube hP hQ _

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The vertical ribbons over an object carried along a straight path of blocks and then moved
by a fixed block are the vertical ribbons carried along the straight path of the composite
blocks. -/
theorem tubeFigure_slide_map (A : Boundary C) (m c c' : Block) :
    (A.tubeFigure (Block.slide c c')).map (Block.tube fun _ => m) =
      A.tubeFigure (Block.slide (m.comp c) (m.comp c')) := by
  rw [tubeFigure_map_tube A contDiff_const (Block.contDiff_slide c c')]
  congr 1
  funext t
  exact Block.comp_slide m c c' t

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The vertical ribbons over a tensor product carried along a path of blocks are the vertical
ribbons over the two factors, carried along the path composed with the retractions onto the
two halves of the square. -/
theorem tubeFigure_tensor (A B : Boundary C) {P : ℝ → Block} (hP : ContDiff ℝ ∞ P) :
    (A.tensor B).tubeFigure P = A.tubeFigure (fun t => (P t).comp Block.lHalf) ⊔
      B.tubeFigure (fun t => (P t).comp Block.rHalf) := by
  have h := cylinder_eq_iSup ![A, B] ![Block.lHalf, Block.rHalf] (tensor_pts_eq_iUnion A B)
  rw [iSup_fin_two] at h
  show (A.tensor B).cylinder.map (Block.tube P) = _
  rw [h, Figure.map_sup]
  exact congrArg₂ _ (tubeFigure_map_tube A hP contDiff_const)
    (tubeFigure_map_tube B hP contDiff_const)

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The vertical ribbons over a tensor product carried along a straight path of blocks are the
vertical ribbons over the two factors, carried along the straight paths of the blocks composed
with the retractions onto the two halves of the square. -/
theorem tubeFigure_tensor_slide (A B : Boundary C) (c c' : Block) :
    (A.tensor B).tubeFigure (Block.slide c c') =
      A.tubeFigure (Block.slide (c.comp Block.lHalf) (c'.comp Block.lHalf)) ⊔
        B.tubeFigure (Block.slide (c.comp Block.rHalf) (c'.comp Block.rHalf)) := by
  rw [tubeFigure_tensor A B (Block.contDiff_slide c c')]
  congr 2 <;>
  · funext t
    exact Block.slide_comp c c' _ t

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- There are no ribbons over the unit object. -/
theorem tubeFigure_empty (P : ℝ → Block) : (empty : Boundary C).tubeFigure P = ⊥ := by
  refine Prod.ext ?_ ?_
  · show _ '' {z | ∃ a ∈ (∅ : Set _), _} = ∅
    simp
  · show _ '' (∅ : Set _) = ∅
    simp

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The points of an object are its points moved by the identity block. -/
theorem pts_eq_iUnion_one (A : Boundary C) :
    A.pts = ⋃ _ : Fin 1, movePt Block.one '' A.pts := by
  rw [iUnion_const, image_congr fun a _ => movePt_one a, image_id']

end Boundary

namespace RibbonCat

variable (k : Type w) [CommRing k]

variable {κ κ₁ κ₂ : Type} [Fintype κ] [Fintype κ₁] [Fintype κ₂] {A : κ → Boundary C}
  {A₁ : κ₁ → Boundary C} {A₂ : κ₂ → Boundary C} {P : ℝ → κ → Block} {P₁ : ℝ → κ₁ → Block}
  {P₂ : ℝ → κ₂ → Block} {X Y X₁ Y₁ X₂ Y₂ : Boundary C}

/-- Two paths of block configurations over two families of objects give the same morphism when
the vertical ribbons carried along them form the same figure. -/
theorem pathHom_eq_of_figure (hP : Block.IsPath P) (hP₁ : Block.IsPath P₁)
    (hX : X.pts = ⋃ j, Boundary.movePt (P 0 j) '' (A j).pts)
    (hY : Y.pts = ⋃ j, Boundary.movePt (P 1 j) '' (A j).pts)
    (hX₁ : X.pts = ⋃ j, Boundary.movePt (P₁ 0 j) '' (A₁ j).pts)
    (hY₁ : Y.pts = ⋃ j, Boundary.movePt (P₁ 1 j) '' (A₁ j).pts)
    (h : ⨆ j, (A j).tubeFigure (fun t => P t j) = ⨆ j, (A₁ j).tubeFigure fun t => P₁ t j) :
    pathHom k A hP hX hY = pathHom k A₁ hP₁ hX₁ hY₁ := by
  obtain ⟨E, hE⟩ := exists_diagram_tubeFigure A hP X Y hX hY
  rw [pathHom_eq k hP hX hY hE, pathHom_eq k hP₁ hX₁ hY₁ (hE.trans h)]

/-- The juxtaposition of the morphisms given by two paths of block configurations is the
morphism given by a third path, when the vertical ribbons carried along the third path form the
juxtaposition of the figures of the vertical ribbons carried along the first two. -/
theorem tensorHom_pathHom (hP : Block.IsPath P) (hP₁ : Block.IsPath P₁) (hP₂ : Block.IsPath P₂)
    (hX₁ : X₁.pts = ⋃ j, Boundary.movePt (P₁ 0 j) '' (A₁ j).pts)
    (hY₁ : Y₁.pts = ⋃ j, Boundary.movePt (P₁ 1 j) '' (A₁ j).pts)
    (hX₂ : X₂.pts = ⋃ j, Boundary.movePt (P₂ 0 j) '' (A₂ j).pts)
    (hY₂ : Y₂.pts = ⋃ j, Boundary.movePt (P₂ 1 j) '' (A₂ j).pts)
    (hX : (X₁.tensor X₂).pts = ⋃ j, Boundary.movePt (P 0 j) '' (A j).pts)
    (hY : (Y₁.tensor Y₂).pts = ⋃ j, Boundary.movePt (P 1 j) '' (A j).pts)
    (h : ⨆ j, (A j).tubeFigure (fun t => P t j) =
      (⨆ j, (A₁ j).tubeFigure fun t => P₁ t j).map (Block.tube fun _ => Block.lHalf) ⊔
        (⨆ j, (A₂ j).tubeFigure fun t => P₂ t j).map (Block.tube fun _ => Block.rHalf)) :
    tensorHom k (pathHom k A₁ hP₁ hX₁ hY₁) (pathHom k A₂ hP₂ hX₂ hY₂) =
      pathHom k A hP hX hY := by
  obtain ⟨E, hE⟩ := exists_diagram_tubeFigure A hP _ _ hX hY
  obtain ⟨E₁, hE₁⟩ := exists_diagram_tubeFigure A₁ hP₁ X₁ Y₁ hX₁ hY₁
  obtain ⟨E₂, hE₂⟩ := exists_diagram_tubeFigure A₂ hP₂ X₂ Y₂ hX₂ hY₂
  rw [pathHom_eq k hP hX hY hE, pathHom_eq k hP₁ hX₁ hY₁ hE₁, pathHom_eq k hP₂ hX₂ hY₂ hE₂]
  refine tensorHom_toHom k ?_
  show E.figure = _
  rw [hE, h, hE₁, hE₂]

/-- **Naturality of vertical ribbons carried along a path.** A diagram formed by a family of
diagrams inside the blocks of the start of a path of block configurations, followed by the
vertical ribbons over their tops carried along the path, is the vertical ribbons over their
bottoms carried along the path, followed by the diagram formed by the family inside the blocks
of the end of the path. -/
theorem stackHom_toHom_pathHom {A B : κ → Boundary C} (D : ∀ j, Diagram (A j) (B j))
    (hP : Block.IsPath P) {X₀ X₁ Y₀ Y₁ : Boundary C}
    (hX₀ : X₀.pts = ⋃ j, Boundary.movePt (P 0 j) '' (A j).pts)
    (hX₁ : X₁.pts = ⋃ j, Boundary.movePt (P 1 j) '' (A j).pts)
    (hY₀ : Y₀.pts = ⋃ j, Boundary.movePt (P 0 j) '' (B j).pts)
    (hY₁ : Y₁.pts = ⋃ j, Boundary.movePt (P 1 j) '' (B j).pts)
    {T : Diagram X₀ Y₀} {T' : Diagram X₁ Y₁}
    (hT : T.figure = ⨆ j, (D j).figure.map (Block.tube fun _ => P 0 j))
    (hT' : T'.figure = ⨆ j, (D j).figure.map (Block.tube fun _ => P 1 j)) :
    stackHom k (T.toHom k) (pathHom k B hP hY₀ hY₁) =
      stackHom k (pathHom k A hP hX₀ hX₁) (T'.toHom k) := by
  obtain ⟨M, hM⟩ := exists_diagram_tubeFigure B hP Y₀ Y₁ hY₀ hY₁
  obtain ⟨M', hM'⟩ := exists_diagram_tubeFigure A hP X₀ X₁ hX₀ hX₁
  obtain ⟨L, hL⟩ := T.exists_isStack M
  obtain ⟨R, hR⟩ := M'.exists_isStack T'
  rw [pathHom_eq k hP hY₀ hY₁ hM, pathHom_eq k hP hX₀ hX₁ hM', stackHom_toHom k hL,
    stackHom_toHom k hR]
  exact Diagram.toHom_eq_of_isomorphic k
    (isomorphic_stack_tubes_comm D hP hX₀ hY₁ hT hM hM' hT' hL hR)

/-- **Naturality of straight slides.** A diagram formed by a family of diagrams inside the
blocks of a configuration of strips, followed by the straight slide of the tops to a second
configuration, is the straight slide of the bottoms followed by the diagram formed by the family
inside the blocks of the second configuration. -/
theorem stackHom_toHom_slideHom {n : ℕ} {A B : Fin n → Boundary C}
    (D : ∀ j, Diagram (A j) (B j)) {c c' : Fin n → Block} (hc : Block.IsStrip c)
    (hc' : Block.IsStrip c') {X₀ X₁ Y₀ Y₁ : Boundary C}
    (hX₀ : X₀.pts = ⋃ j, Boundary.movePt (c j) '' (A j).pts)
    (hX₁ : X₁.pts = ⋃ j, Boundary.movePt (c' j) '' (A j).pts)
    (hY₀ : Y₀.pts = ⋃ j, Boundary.movePt (c j) '' (B j).pts)
    (hY₁ : Y₁.pts = ⋃ j, Boundary.movePt (c' j) '' (B j).pts)
    {T : Diagram X₀ Y₀} {T' : Diagram X₁ Y₁}
    (hT : T.figure = ⨆ j, (D j).figure.map (Block.tube fun _ => c j))
    (hT' : T'.figure = ⨆ j, (D j).figure.map (Block.tube fun _ => c' j)) :
    stackHom k (T.toHom k) (slideHom k B hc hc' hY₀ hY₁) =
      stackHom k (slideHom k A hc hc' hX₀ hX₁) (T'.toHom k) := by
  refine stackHom_toHom_pathHom k D _ _ _ _ _ ?_ ?_
  · simpa only [Block.slide_of_le (by norm_num : (0 : ℝ) ≤ 1 / 3)] using hT
  · simpa only [Block.slide_of_ge (by norm_num : (2 : ℝ) / 3 ≤ 1)] using hT'

/-- Induction on the morphisms of ribbon diagrams: a property holds for all morphisms when it
holds for zero, for sums, and for the multiples of the morphisms given by diagrams. -/
theorem hom_induction {A B : Boundary C} {motive : RibbonCat.Hom k A B → Prop}
    (f : RibbonCat.Hom k A B) (zero : motive 0)
    (add : ∀ f g, motive f → motive g → motive (f + g))
    (smul : ∀ (x : k) (F : Diagram A B), motive (x • F.toHom k)) : motive f := by
  induction f using Finsupp.induction_linear with
  | zero => exact zero
  | add f g hf hg => exact add f g hf hg
  | single q x =>
    obtain ⟨F, rfl⟩ := Quot.exists_rep q
    have e : Finsupp.single (Quot.mk _ F) x = x • F.toHom k := by
      unfold Diagram.toHom
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [e]
    exact smul x F

/-- The identity of an object is the morphism given by the slide of one block that rests at the
identity block. -/
theorem idHom_eq_slideHom (X : Boundary C) :
    idHom k X = slideHom k (fun _ : Fin 1 => X) (Block.isStrip_single Block.isRect_one)
      (Block.isStrip_single Block.isRect_one) X.pts_eq_iUnion_one X.pts_eq_iUnion_one :=
  (slideHom_self k _ _).symm

end RibbonCat

end RibbonGraphB

end
