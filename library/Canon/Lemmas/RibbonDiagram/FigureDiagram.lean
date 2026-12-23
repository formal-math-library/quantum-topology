/-
The drawing of a diagram of a coloured ribbon graph is the figure of a ribbon diagram over the
square.
-/
import Canon.RibbonDiagram.Figure
import Canon.Lemmas.RibbonGraph.StructureDiagrams
import Canon.Lemmas.RibbonGraph.Stacks

/-!
# Drawings of diagrams are figures of ribbon diagrams over the square

The figure `RibbonDiagramB.figure T` drawn by an expression `T` in elementary graphs is defined
by recursion, as a set of framed coloured points and coloured squares in the cube. This file
shows that the figure is the figure of a ribbon diagram over the square
(`RibbonGraphB.Diagram`) between the boundaries of the two rows of `T`, for every expression
without coupons, and for every expression whose coupons are drawn.

## Main results

* `RibbonDiagramB.IsDrawn`: the figure of an expression is the figure of a ribbon diagram over
  the square.
* `RibbonDiagramB.IsDrawn.comp`, `RibbonDiagramB.IsDrawn.tensor`: stacking and juxtaposition.
* `RibbonDiagramB.isDrawn_struct`: a rebracketing is drawn by sliding ribbons.
* `RibbonDiagramB.isDrawn_of_couponsDrawn`: the general statement, by recursion.
* `RibbonDiagramB.isDrawn_closure_id`: the closure of a vertical strand, the unknot with a
  compensated kink.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB

noncomputable section

namespace RibbonDiagramB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The figure drawn by the expression `T` is the figure of a ribbon diagram over the square,
from the boundary of the source row of `T` to the boundary of its target row. -/
def IsDrawn {X Y : FreeMonoidalCategory (C × Bool)} (T : RibbonDiagramB C X Y) : Prop :=
  ∃ E : RibbonGraphB.Diagram (boundary X) (boundary Y), E.figure = T.figure

/-- The centre of the square lies in the open square. -/
theorem centre_mem_openSquare : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ openSquare := by
  simp only [openSquare, mem_prod, mem_Ioo]
  norm_num

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The boundary of a single signed colour is the object with one point at the centre of the
square. -/
theorem point_eq (V : C) (d : Bool) :
    point (V, d) = Boundary.point (1 / 2, 1 / 2) centre_mem_openSquare V d :=
  rfl

/-- Parallel strands are drawn by the diagram of vertical ribbons. -/
theorem isDrawn_id (X : FreeMonoidalCategory (C × Bool)) :
    IsDrawn (RibbonDiagramB.id X : RibbonDiagramB C X X) :=
  exists_diagram_cylinder (boundary X)

/-- A composite is drawn by a stack of diagrams that draw the two factors. -/
theorem IsDrawn.comp {X Y Z : FreeMonoidalCategory (C × Bool)} {f : RibbonDiagramB C X Y}
    {g : RibbonDiagramB C Y Z} (hf : IsDrawn f) (hg : IsDrawn g) : IsDrawn (f.comp g) := by
  obtain ⟨F, hF⟩ := hf
  obtain ⟨G, hG⟩ := hg
  obtain ⟨H, h1, h2⟩ := F.exists_isStack G
  refine ⟨H, Prod.ext ?_ ?_⟩
  · rw [h1, hF, hG]
    rfl
  · rw [h2, hF, hG]
    rfl

/-- A juxtaposition is drawn by a juxtaposition of diagrams that draw the two factors. -/
theorem IsDrawn.tensor {X₁ Y₁ X₂ Y₂ : FreeMonoidalCategory (C × Bool)} {f : RibbonDiagramB C X₁ Y₁}
    {g : RibbonDiagramB C X₂ Y₂} (hf : IsDrawn f) (hg : IsDrawn g) : IsDrawn (f.tensor g) := by
  obtain ⟨F, hF⟩ := hf
  obtain ⟨G, hG⟩ := hg
  obtain ⟨H, hH⟩ := F.exists_isTensor G
  refine ⟨H, (show H.figure = _ from hH).trans ?_⟩
  rw [hF, hG]
  rfl

/-- A crossing is drawn by the diagram of the braiding of the two boundaries. -/
theorem isDrawn_crossing (X Y : FreeMonoidalCategory (C × Bool)) :
    IsDrawn (RibbonDiagramB.crossing X Y : RibbonDiagramB C _ _) :=
  exists_diagram_braiding (boundary X) (boundary Y)

/-- A full twist is drawn by the diagram of the twist of the boundary. -/
theorem isDrawn_twist (X : FreeMonoidalCategory (C × Bool)) :
    IsDrawn (RibbonDiagramB.twist X : RibbonDiagramB C X X) :=
  exists_diagram_twist (boundary X)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The dual of the boundary of a signed colour has the points of the boundary of the colour
with the opposite sign. -/
theorem dual_point_pts (V : C) (d : Bool) : (point (V, d)).dual.pts = (point (V, !d)).pts := by
  simp [Boundary.dual, point]

/-- A cup is drawn by the diagram of the unit of the duality of the boundary of its colour. -/
theorem isDrawn_cup (V : C) : IsDrawn (RibbonDiagramB.cup V) := by
  refine exists_diagram_arcs true (point (V, true))
    (Boundary.isPush_zero_point _ centre_mem_openSquare V true) _ _ rfl ?_
  show (Boundary.tensor (point (V, true)) (point (V, false))).pts =
    (Boundary.tensor (point (V, true)) (point (V, true)).dual).pts
  simp only [Boundary.tensor, dual_point_pts, Bool.not_true]

/-- A cap is drawn by the diagram of the counit of the duality of the boundary of its
colour. -/
theorem isDrawn_cap (V : C) : IsDrawn (RibbonDiagramB.cap V) := by
  refine exists_diagram_arcs false (point (V, true))
    (Boundary.isPush_zero_point _ centre_mem_openSquare V true) _ _ rfl ?_
  show (Boundary.tensor (point (V, false)) (point (V, true))).pts =
    (Boundary.tensor (point (V, true)).dual (point (V, true))).pts
  simp only [Boundary.tensor, dual_point_pts, Bool.not_true]

/-! ### Inverse twists and inverse crossings -/

/-- A path of block configurations run backwards is a path of block configurations. -/
theorem isPath_reverse {ι : Type*} [Fintype ι] {P : ℝ → ι → Block} (hP : Block.IsPath P) :
    Block.IsPath (fun t => P (1 - t)) where
  contDiff := hP.contDiff.comp (contDiff_const.sub contDiff_id)
  isConfig t := hP.isConfig (1 - t)
  const_near := by
    obtain ⟨δ, hδ, h0, h1⟩ := hP.const_near
    refine ⟨δ, hδ, fun t ht => ?_, fun t ht => ?_⟩
    · rw [h1 (1 - t) (by linarith), sub_zero]
    · rw [h0 (1 - t) (by linarith), sub_self]

/-- An inverse full twist is drawn by the diagram of the full turn run backwards. -/
theorem isDrawn_twistInv (X : FreeMonoidalCategory (C × Bool)) :
    IsDrawn (RibbonDiagramB.twistInv X : RibbonDiagramB C X X) := by
  have hX : (boundary X).pts =
      ⋃ _ : Fin 1, Boundary.movePt (Block.fullTurn (1 - 0)) '' (boundary X).pts := by
    simp only [sub_zero, Block.fullTurn_one, iUnion_const]
    rw [image_congr fun a _ => Boundary.movePt_one a, image_id']
  have hY : (boundary X).pts =
      ⋃ _ : Fin 1, Boundary.movePt (Block.fullTurn (1 - 1)) '' (boundary X).pts := by
    simp only [sub_self, Block.fullTurn_zero, iUnion_const]
    rw [image_congr fun a _ => Boundary.movePt_one a, image_id']
  obtain ⟨E, hE⟩ := exists_diagram_tubeFigure (fun _ : Fin 1 => boundary X)
    (isPath_reverse Block.isPath_fullTurn) _ _ hX hY
  exact ⟨E, hE.trans iSup_const⟩

open Block in
/-- The two tensor factors crossing, the first through the back half of the square and the
second through the front half, form a path of block configurations. -/
theorem isPath_braidInv :
    IsPath (fun t (j : Fin 2) => slide3 (![lHalf, rHalf] j)
      (![back.comp lHalf, front.comp rHalf] j) (![back.comp rHalf, front.comp lHalf] j)
      (![rHalf, lHalf] j) t) := by
  have hr₀ : ∀ j : Fin 2, IsRect (![lHalf, rHalf] j) := by
    intro j
    fin_cases j <;> norm_num [IsRect, rect, lHalf, rHalf]
  have hr₁ : ∀ j : Fin 2, IsRect (![back.comp lHalf, front.comp rHalf] j) := by
    intro j
    fin_cases j <;> simp only [lHalf, rHalf, front, back, comp_rect] <;> norm_num [IsRect, rect]
  have hr₂ : ∀ j : Fin 2, IsRect (![back.comp rHalf, front.comp lHalf] j) := by
    intro j
    fin_cases j <;> simp only [lHalf, rHalf, front, back, comp_rect] <;> norm_num [IsRect, rect]
  have hr₃ : ∀ j : Fin 2, IsRect (![rHalf, lHalf] j) := by
    intro j
    fin_cases j <;> norm_num [IsRect, rect, lHalf, rHalf]
  have hs₀ : ∀ i j : Fin 2, i ≠ j → ∃ d, Separated (![lHalf, rHalf] i) (![lHalf, rHalf] j) d ∧
      Separated (![back.comp lHalf, front.comp rHalf] i)
        (![back.comp lHalf, front.comp rHalf] j) d := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij
    · refine ⟨0, ?_⟩
      simp only [lHalf, rHalf, front, back, comp_rect]
      norm_num [Separated, YBelow, rect]
    · refine ⟨1, ?_⟩
      simp only [lHalf, rHalf, front, back, comp_rect]
      norm_num [Separated, YBelow, rect]
  have hs₁ : ∀ i j : Fin 2, i ≠ j → ∃ d,
      Separated (![back.comp lHalf, front.comp rHalf] i)
        (![back.comp lHalf, front.comp rHalf] j) d ∧
      Separated (![back.comp rHalf, front.comp lHalf] i)
        (![back.comp rHalf, front.comp lHalf] j) d := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij
    · refine ⟨2, ?_⟩
      simp only [lHalf, rHalf, front, back, comp_rect]
      norm_num [Separated, XBelow, rect]
    · refine ⟨3, ?_⟩
      simp only [lHalf, rHalf, front, back, comp_rect]
      norm_num [Separated, XBelow, rect]
  have hs₂ : ∀ i j : Fin 2, i ≠ j → ∃ d,
      Separated (![back.comp rHalf, front.comp lHalf] i)
        (![back.comp rHalf, front.comp lHalf] j) d ∧
      Separated (![rHalf, lHalf] i) (![rHalf, lHalf] j) d := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij
    · refine ⟨1, ?_⟩
      simp only [lHalf, rHalf, front, back, comp_rect]
      norm_num [Separated, YBelow, rect]
    · refine ⟨0, ?_⟩
      simp only [lHalf, rHalf, front, back, comp_rect]
      norm_num [Separated, YBelow, rect]
  exact isPath_slide3 (fun u hu => isConfig_segment hr₀ hr₁ hs₀ hu)
    (fun u hu => isConfig_segment hr₁ hr₂ hs₁ hu) (fun u hu => isConfig_segment hr₂ hr₃ hs₂ hu)

open Block in
/-- An inverse crossing is drawn by a diagram: the ribbons of the first row of the source pass
behind the ribbons of the second. -/
theorem isDrawn_crossingInv (X Y : FreeMonoidalCategory (C × Bool)) :
    IsDrawn (RibbonDiagramB.crossingInv X Y : RibbonDiagramB C _ _) := by
  have hX : ((boundary Y).tensor (boundary X)).pts = ⋃ j : Fin 2, Boundary.movePt
      (slide3 (![lHalf, rHalf] j) (![back.comp lHalf, front.comp rHalf] j)
        (![back.comp rHalf, front.comp lHalf] j) (![rHalf, lHalf] j) 0) ''
        (![boundary Y, boundary X] j).pts := by
    simp only [slide3_zero]
    exact Boundary.tensor_pts_eq_iUnion (boundary Y) (boundary X)
  have hY : ((boundary X).tensor (boundary Y)).pts = ⋃ j : Fin 2, Boundary.movePt
      (slide3 (![lHalf, rHalf] j) (![back.comp lHalf, front.comp rHalf] j)
        (![back.comp rHalf, front.comp lHalf] j) (![rHalf, lHalf] j) 1) ''
        (![boundary Y, boundary X] j).pts := by
    simp only [slide3_one]
    exact Boundary.tensor_pts_eq_iUnion' (boundary Y) (boundary X)
  obtain ⟨E, hE⟩ := exists_diagram_tubeFigure ![boundary Y, boundary X] isPath_braidInv _ _ hX hY
  refine ⟨E, hE.trans ?_⟩
  rw [iSup_fin_two]
  rfl

/-! ### Rebracketings -/

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A row has as many places as entries. -/
theorem length_places (X : FreeMonoidalCategory (C × Bool)) :
    (places X).length = (ends X).length := by
  induction X with
  | of a => rfl
  | unit => rfl
  | tensor X Y ihX ihY => simp [places, ends, ihX, ihY]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Rows that differ by a rebracketing have the same entries in the same order. -/
theorem ends_eq_of_hom {X Y : FreeMonoidalCategory (C × Bool)} (s : X ⟶ Y) :
    ends X = ends Y := by
  induction s using Quotient.inductionOn with
  | _ s =>
    induction s with
    | id => rfl
    | α_hom => simp only [ends, List.append_assoc]
    | α_inv => simp only [ends, List.append_assoc]
    | l_hom => simp only [ends, List.nil_append]
    | l_inv => simp only [ends, List.nil_append]
    | ρ_hom => simp only [ends, List.append_nil]
    | ρ_inv => simp only [ends, List.append_nil]
    | comp _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | whiskerLeft _ _ ih => simp only [ends, ih]
    | whiskerRight _ _ ih => simp only [ends, ih]
    | tensor _ _ ih₁ ih₂ => simp only [ends, ih₁, ih₂]

/-- A rectangle retracted into the half `y < 1 / 2` of the square is a rectangle. -/
theorem isRect_lHalf_comp {m : Block} (h : Block.IsRect m) :
    Block.IsRect (Block.lHalf.comp m) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Block.comp, Block.app_fst, Block.app_snd, Block.lin_fst, Block.lin_snd,
      Block.lHalf, Block.rect, h1, h2] <;> linarith

/-- A rectangle retracted into the half `y > 1 / 2` of the square is a rectangle. -/
theorem isRect_rHalf_comp {m : Block} (h : Block.IsRect m) :
    Block.IsRect (Block.rHalf.comp m) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Block.comp, Block.app_fst, Block.app_snd, Block.lin_fst, Block.lin_snd,
      Block.rHalf, Block.rect, h1, h2] <;> linarith

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The places of a row are rectangles. -/
theorem isRect_of_mem_places (X : FreeMonoidalCategory (C × Bool)) :
    ∀ m ∈ places X, Block.IsRect m := by
  induction X with
  | of a =>
    intro m hm
    rw [places, List.mem_singleton] at hm
    rw [hm]
    exact Block.isRect_one
  | unit =>
    intro m hm
    simp [places] at hm
  | tensor X Y ihX ihY =>
    intro m hm
    rw [places, List.mem_append, List.mem_map, List.mem_map] at hm
    rcases hm with ⟨m', hm', rfl⟩ | ⟨m', hm', rfl⟩
    · exact isRect_lHalf_comp (ihX m' hm')
    · exact isRect_rHalf_comp (ihY m' hm')

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The places of a row follow each other in the second coordinate, in the order of the
row. -/
theorem pairwise_places (X : FreeMonoidalCategory (C × Bool)) :
    (places X).Pairwise Block.YBelow := by
  induction X with
  | of a => simp [places]
  | unit => simp [places]
  | tensor X Y ihX ihY =>
    rw [places, List.pairwise_append, List.pairwise_map, List.pairwise_map]
    refine ⟨ihX.imp fun {m m'} h => ?_, ihY.imp fun {m m'} h => ?_, fun a ha b hb => ?_⟩
    · unfold Block.YBelow at h ⊢
      simp only [Block.comp, Block.app_snd, Block.lin_snd, Block.lHalf, Block.rect]
      linarith
    · unfold Block.YBelow at h ⊢
      simp only [Block.comp, Block.app_snd, Block.lin_snd, Block.rHalf, Block.rect]
      linarith
    · rw [List.mem_map] at ha hb
      obtain ⟨m, hm, rfl⟩ := ha
      obtain ⟨m', hm', rfl⟩ := hb
      obtain ⟨-, -, -, -, -, -, -, h8⟩ := isRect_of_mem_places X m hm
      obtain ⟨-, -, -, -, -, -, h7, -⟩ := isRect_of_mem_places Y m' hm'
      unfold Block.YBelow
      simp only [Block.comp, Block.app_snd, Block.lin_snd, Block.lHalf, Block.rHalf, Block.rect]
      linarith

/-- A supremum over the entries of a list is a supremum over its indices. -/
theorem iSup_mem_list_eq_iSup_fin {α β : Type*} [CompleteLattice β] (L : List α) {n : ℕ}
    (hn : L.length = n) (F : α → β) :
    ⨆ z ∈ L, F z = ⨆ j : Fin n, F (L[j.1]'(hn ▸ j.2)) := by
  subst hn
  apply le_antisymm
  · refine iSup₂_le fun z hz => ?_
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
    exact le_iSup (fun j : Fin L.length => F L[j.1]) ⟨i, hi⟩
  · refine iSup_le fun j => ?_
    exact le_iSup₂ (f := fun z (_ : z ∈ L) => F z) L[j.1] (List.getElem_mem j.2)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The points of the boundary of a row are the points of its entries, each moved to its
place. -/
theorem boundary_pts_eq (X : FreeMonoidalCategory (C × Bool)) :
    (boundary X).pts =
      ⋃ z ∈ (places X).zip (ends X), Boundary.movePt z.1 '' (point z.2).pts := by
  induction X with
  | of a =>
    simp only [boundary, places, ends, List.zip_cons_cons, List.zip_nil_right,
      List.mem_singleton, iUnion_iUnion_eq_left]
    rw [image_congr fun a _ => Boundary.movePt_one a, image_id']
  | unit => simp [boundary, places, ends, Boundary.empty]
  | tensor X Y ihX ihY =>
    have h : ((places X).map Block.lHalf.comp).length = (ends X).length := by
      simp [length_places]
    show Boundary.movePt Block.lHalf '' (boundary X).pts ∪
      Boundary.movePt Block.rHalf '' (boundary Y).pts = _
    rw [ihX, ihY]
    simp only [places, ends, List.zip_append h, List.zip_map_left, image_iUnion₂,
      ← Boundary.image_movePt_comp]
    ext p
    simp only [mem_union, mem_iUnion, List.mem_append, List.mem_map, exists_prop]
    constructor
    · rintro (⟨z, hz, hp⟩ | ⟨z, hz, hp⟩)
      · exact ⟨_, Or.inl ⟨z, hz, rfl⟩, hp⟩
      · exact ⟨_, Or.inr ⟨z, hz, rfl⟩, hp⟩
    · rintro ⟨z, ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩, hp⟩
      · exact Or.inl ⟨w, hw, hp⟩
      · exact Or.inr ⟨w, hw, hp⟩

/-- A rebracketing is drawn by a diagram: the ribbons of the entries slide straight from their
places in the source row to their places in the target row. -/
theorem isDrawn_struct {X Y : FreeMonoidalCategory (C × Bool)} (s : X ⟶ Y) :
    IsDrawn (RibbonDiagramB.struct s : RibbonDiagramB C X Y) := by
  have he := ends_eq_of_hom s
  obtain ⟨n, hn⟩ : ∃ n, (ends X).length = n := ⟨_, rfl⟩
  have hpX : (places X).length = n := (length_places X).trans hn
  have hpY : (places Y).length = n := by rw [length_places Y, ← he, hn]
  let c : Fin n → Block := fun j => (places X)[j.1]'(hpX ▸ j.2)
  let c' : Fin n → Block := fun j => (places Y)[j.1]'(hpY ▸ j.2)
  let A : Fin n → Boundary C := fun j => point ((ends X)[j.1]'(hn ▸ j.2))
  have hr : ∀ j, Block.IsRect (c j) := fun j => isRect_of_mem_places X _ (List.getElem_mem _)
  have hr' : ∀ j, Block.IsRect (c' j) := fun j => isRect_of_mem_places Y _ (List.getElem_mem _)
  have hy : ∀ i j : Fin n, i < j → Block.YBelow (c i) (c j) := fun i j hij =>
    List.pairwise_iff_getElem.1 (pairwise_places X) i.1 j.1 _ _ hij
  have hy' : ∀ i j : Fin n, i < j → Block.YBelow (c' i) (c' j) := fun i j hij =>
    List.pairwise_iff_getElem.1 (pairwise_places Y) i.1 j.1 _ _ hij
  have hP : Block.IsPath (fun t j => Block.slide (c j) (c' j) t) :=
    Block.isPath_slide fun u hu => Block.isConfig_segment hr hr' (fun i j hij => by
      rcases lt_or_gt_of_ne hij with h | h
      · exact ⟨0, hy i j h, hy' i j h⟩
      · exact ⟨1, hy j i h, hy' j i h⟩) hu
  have hX : (boundary X).pts =
      ⋃ j, Boundary.movePt (Block.slide (c j) (c' j) 0) '' (A j).pts := by
    simp only [Block.slide_of_le (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    rw [boundary_pts_eq X]
    refine (iSup_mem_list_eq_iSup_fin ((places X).zip (ends X))
      (by rw [List.length_zip, hpX, hn, min_self])
      (fun z => Boundary.movePt z.1 '' (point z.2).pts)).trans ?_
    simp only [List.getElem_zip]
    rfl
  have hY : (boundary Y).pts =
      ⋃ j, Boundary.movePt (Block.slide (c j) (c' j) 1) '' (A j).pts := by
    simp only [Block.slide_of_ge (by norm_num : (2 : ℝ) / 3 ≤ 1)]
    rw [boundary_pts_eq Y, ← he]
    refine (iSup_mem_list_eq_iSup_fin ((places Y).zip (ends X))
      (by rw [List.length_zip, hpY, hn, min_self])
      (fun z => Boundary.movePt z.1 '' (point z.2).pts)).trans ?_
    simp only [List.getElem_zip]
    rfl
  obtain ⟨E, hE⟩ := exists_diagram_tubeFigure A hP _ _ hX hY
  refine ⟨E, hE.trans ?_⟩
  refine Eq.symm ((iSup_mem_list_eq_iSup_fin (((places X).zip (places Y)).zip (ends X))
    (by rw [List.length_zip, List.length_zip, hpX, hpY, hn, min_self, min_self])
    (fun z => (point z.2).tubeFigure (Block.slide z.1.1 z.1.2))).trans ?_)
  simp only [List.getElem_zip]
  rfl

/-! ### The legs of a coupon -/

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The coloured points of a leg of a coupon. -/
theorem points_legFigure (top : Bool) (m : Block) (a : C × Bool) :
    (legFigure top m a).1.image (fun z => (z.1, z.2.2.2)) =
      (fun s => (leg top (m.app (1 / 2, 1 / 2)).2 s, a.1)) '' Icc (0 : ℝ) 1 := by
  ext w
  simp only [legFigure, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨s, hs, x, hx, b, hb, c, rfl⟩, rfl⟩
    exact ⟨s, hs, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨_, ⟨s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- A leg of a coupon has no coupon. -/
theorem legFigure_snd (top : Bool) (m : Block) (a : C × Bool) : (legFigure top m a).2 = ∅ :=
  rfl

/-! ### Expressions without coupons -/

/-- Every coupon of the expression is drawn by a ribbon diagram over the square. An expression
without coupons has this property. -/
def CouponsDrawn : {X Y : FreeMonoidalCategory (C × Bool)} → RibbonDiagramB C X Y → Prop
  | _, _, RibbonDiagramB.id _ => True
  | _, _, RibbonDiagramB.comp f g => CouponsDrawn f ∧ CouponsDrawn g
  | _, _, RibbonDiagramB.tensor f g => CouponsDrawn f ∧ CouponsDrawn g
  | _, _, RibbonDiagramB.struct _ => True
  | _, _, RibbonDiagramB.crossing _ _ => True
  | _, _, RibbonDiagramB.crossingInv _ _ => True
  | _, _, RibbonDiagramB.twist _ => True
  | _, _, RibbonDiagramB.twistInv _ => True
  | _, _, RibbonDiagramB.cup _ => True
  | _, _, RibbonDiagramB.cap _ => True
  | _, _, RibbonDiagramB.coupon X Y f => IsDrawn (RibbonDiagramB.coupon X Y f)

/-- An expression all of whose coupons are drawn is drawn by a ribbon diagram over the square:
the figure defined by recursion on the expression is the figure of a ribbon diagram between the
boundaries of its two rows. In particular every expression without coupons is drawn. -/
theorem isDrawn_of_couponsDrawn {X Y : FreeMonoidalCategory (C × Bool)}
    (T : RibbonDiagramB C X Y) (h : CouponsDrawn T) : IsDrawn T := by
  induction T with
  | id X => exact isDrawn_id X
  | comp f g ihf ihg => exact (ihf h.1).comp (ihg h.2)
  | tensor f g ihf ihg => exact (ihf h.1).tensor (ihg h.2)
  | struct s => exact isDrawn_struct s
  | crossing X Y => exact isDrawn_crossing X Y
  | crossingInv X Y => exact isDrawn_crossingInv X Y
  | twist X => exact isDrawn_twist X
  | twistInv X => exact isDrawn_twistInv X
  | cup V => exact isDrawn_cup V
  | cap V => exact isDrawn_cap V
  | coupon X Y f => exact h

/-- The closure of a diagram that is drawn is drawn. -/
theorem IsDrawn.closure {V : C}
    {T : RibbonDiagramB C (FreeMonoidalCategory.of (V, true)) (FreeMonoidalCategory.of (V, true))}
    (hT : IsDrawn T) : IsDrawn T.closure :=
  (isDrawn_cup V).comp (((hT.comp (isDrawn_twist _)).tensor (isDrawn_id _)).comp
    ((isDrawn_crossing _ _).comp (isDrawn_cap V)))

/-- The closure of a vertical strand, the unknot, is drawn by a ribbon diagram over the square
between empty boundaries. -/
theorem isDrawn_closure_id (V : C) :
    IsDrawn (RibbonDiagramB.id (FreeMonoidalCategory.of (V, true)) : RibbonDiagramB C _ _).closure :=
  (isDrawn_id _).closure

end RibbonDiagramB
