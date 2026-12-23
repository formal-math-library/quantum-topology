import Canon.Lemmas.SharedLemmasB.Proofs.SlicedExpression
import Canon.Other.Proofs.Lemmas.Category.Ribbon.PartialTrace
import Canon.Other.Proofs.QuantumInvariant.RenormalizedInvariant
import Canon.Published3.RibbonGraph.CuttingPresentation

/-!
# Cutting presentations of sliced diagrams

`Canon.HasEdgeColouredIn` and `Canon.IsCuttingPresentation` are stated for sliced diagrams of
coloured ribbon graphs, and the published `Published3.RibbonGraph.IsAdmissibleDiagram` and
`Published3.RibbonGraph.IsCuttingPresentation` for expressions in elementary graphs.  Every
expression has a class of sliced diagrams, and the sliced diagrams in question all lie in the class
of an expression.  For diagrams and expressions of one class the notions agree.

## Main results

* `Published3.Links.CuttingPresentation.hasEdgeColouredIn_iff_isAdmissibleDiagram`
* `Published3.Links.CuttingPresentation.isCuttingPresentation_iff`
* `Published3.Links.CuttingPresentation.exists_homMk_eq_sliced` and
  `Published3.Links.CuttingPresentation.homMk_eq_sliced_wordExpression`: every sliced diagram with
  one end below and the same end above, and every closed one, is in the class of an expression.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace Published3.Links.CuttingPresentation

open Canon Canon.SlicedTangle Canon.SlicedTangle.DiagramCategory
open RibbonDiagramB.OtherBridge RibbonDiagramB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- In a ribbon category two maxima of opposite orientations differ by a crossing and the twist of
the dual. -/
theorem twist_whiskerRight_comp_evaluation {D : Type*} [Category D] [MonoidalCategory D]
    [BraidedCategory D] [RightRigidCategory D] [RibbonCategory D] (A : D) :
    (RibbonCategory.twist Aᘁ).hom ▷ A ≫ (β_ Aᘁ A).hom ≫
      (RibbonCategory.twist A).hom ▷ Aᘁ ≫ (β_ A Aᘁ).hom ≫ ε_ A Aᘁ = ε_ A Aᘁ := by
  calc _ = (RibbonCategory.twist (Aᘁ ⊗ A)).hom ≫ ε_ A Aᘁ := by
        rw [RibbonCategory.twist_tensor]
        simp only [tensorHom_def, Category.assoc, BraidedCategory.braiding_naturality_left_assoc,
          BraidedCategory.braiding_naturality_right_assoc]
    _ = _ := by
      rw [← RibbonCategory.twist_naturality, RibbonCategory.twist_tensorUnit]
      simp

variable [BraidedCategory C] [RibbonCategory C]

/-- The class of the closure of a graph with one end on each line is the class of the closed up
diagram. -/
theorem sliced_closure_eq : ∀ {a : TangleEnd C}
    (E : RibbonDiagramB C (FreeMonoidalCategory.of a) (FreeMonoidalCategory.of a))
    (T : SlicedTangle C (CouponColour C) [a] [a]),
    homMk (X := line (.of a)) (Y := line (.of a)) T = sliced E →
      sliced (closure E) = homMk (X := 𝟙_ _) (Y := 𝟙_ _) T.closeUp
  | (_, true), E, T, hT => sliced_closure E T hT
  | (V, false), E, T, hT => by
    let A : DiagramCategory C (CouponColour C) := point (V, true)
    change ((η_ A Aᘁ ≫ (β_ Aᘁ A).inv) ≫ (𝟙 Aᘁ ⊗ₘ (RibbonCategory.twist A).inv)) ≫
      ((sliced E ≫ (RibbonCategory.twist Aᘁ).hom) ⊗ₘ 𝟙 A) ≫ (β_ Aᘁ A).hom ≫
        ((RibbonCategory.twist A).hom ⊗ₘ 𝟙 Aᘁ) ≫ (β_ A Aᘁ).hom ≫ ε_ A Aᘁ = _
    rw [← hT]
    refine Eq.trans (b := RibbonCategory.leftCoevaluation A ≫
      homMk (X := Aᘁ) (Y := Aᘁ) T ▷ A ≫ ε_ A Aᘁ) ?_ ?_
    · rw [RibbonCategory.leftCoevaluation_eq]
      change ((η_ A Aᘁ ≫ (β_ Aᘁ A).inv) ≫ (𝟙 Aᘁ ⊗ₘ (RibbonCategory.twist A).inv)) ≫
        ((homMk (X := Aᘁ) (Y := Aᘁ) T ≫ (RibbonCategory.twist Aᘁ).hom) ⊗ₘ 𝟙 A) ≫ (β_ Aᘁ A).hom ≫
          ((RibbonCategory.twist A).hom ⊗ₘ 𝟙 Aᘁ) ≫ (β_ A Aᘁ).hom ≫ ε_ A Aᘁ = _
      simp only [Category.assoc, id_tensorHom, tensorHom_id, comp_whiskerRight,
        twist_whiskerRight_comp_evaluation]
    · erw [← generatorHom_cup_down]
      rfl

/-- Every sliced diagram with one end below and the same end above is in the class of an
expression. -/
theorem exists_homMk_eq_sliced {a : TangleEnd C} (T : SlicedTangle C (CouponColour C) [a] [a]) :
    ∃ E : RibbonDiagramB C (FreeMonoidalCategory.of a) (FreeMonoidalCategory.of a),
      homMk (X := line (.of a)) (Y := line (.of a)) T = sliced E := by
  refine ⟨(RibbonDiagramB.struct (nestSingle a).inv).comp ((wordExpression T.slices
    T.isPath).comp (RibbonDiagramB.struct (nestSingle a).hom)), ?_⟩
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm.trans
    (sliced_conj _ _ _ _ rfl rfl (line_nest [a]) (line_nest [a])
      (sliced_wordExpression T.slices T.isPath)).symm

/-- Every closed sliced diagram is in the class of an expression. -/
theorem homMk_eq_sliced_wordExpression (L : ClosedRibbonGraphDiagram C) :
    homMk (X := 𝟙_ _) (Y := 𝟙_ _) L = sliced (wordExpression L.slices L.isPath) :=
  (((Category.id_comp _).trans (Category.comp_id _)).symm.trans
    (sliced_wordExpression L.slices L.isPath).symm)

/-- For diagrams and expressions of one class the notions of a cutting presentation agree. -/
theorem isCuttingPresentation_iff {a : TangleEnd C} {T : SlicedTangle C (CouponColour C) [a] [a]}
    {L : ClosedRibbonGraphDiagram C}
    {E : RibbonDiagramB C (FreeMonoidalCategory.of a) (FreeMonoidalCategory.of a)}
    {M : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (hT : homMk (X := line (.of a)) (Y := line (.of a)) T = sliced E)
    (hL : homMk (X := 𝟙_ _) (Y := 𝟙_ _) L = sliced M) :
    Canon.IsCuttingPresentation L T ↔ RibbonGraph.IsCuttingPresentation a E M :=
  ⟨fun h => SharedLemmasB.sliced_eq_iff.1
      ((sliced_closure_eq E T hT).trans ((Quotient.sound h : _ = _).trans hL)),
    fun h => Quotient.exact ((sliced_closure_eq E T hT).symm.trans
      ((SharedLemmasB.sliced_eq_iff.2 h).trans hL.symm))⟩

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C]
  [RibbonCategory C] in
/-- The colours of a right nested row are those of its ends. -/
theorem mem_endColours_nest {V : C} : ∀ {s : List (TangleEnd C)},
    V ∈ endColours (nest s) ↔ ∃ a ∈ s, a.1 = V
  | [] => Iff.rfl
  | a :: s => by
    rw [nest, endColours_tensor, endColours_of, Set.mem_union, mem_endColours_nest,
      List.exists_mem_cons_iff, Set.mem_singleton_iff, eq_comm]

/-- The colours of the expression of an elementary tangle are those of its ends. -/
theorem mem_strandColours_generatorExpression {V : C} (g : Generator C (CouponColour C)) :
    V ∈ strandColours (generatorExpression g) ↔ ∃ a ∈ g.src ++ g.tgt, a.1 = V := by
  rcases g with ⟨a, b, _ | _⟩ | ⟨W, _ | _⟩ | ⟨W, _ | _⟩ | f
  all_goals simp only [generatorExpression, strandColours, Generator.src, Generator.tgt,
    endColours_of, endColours_tensor, endColours_unit, mem_endColours_nest, Set.mem_union,
    Set.mem_singleton_iff, Set.mem_empty_iff_false, TangleEnd.flip, nest, List.mem_append,
    or_and_right, exists_or, List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false,
    eq_comm (a := V)]
  all_goals tauto

/-- The colours of the expression of a slice are those of the ends on its lines. -/
theorem mem_strandColours_sliceExpression {V : C} (x : Slice C (CouponColour C)) :
    V ∈ strandColours (sliceExpression x) ↔ ∃ a ∈ x.src ++ x.tgt, a.1 = V := by
  simp only [sliceExpression, strandColours, Set.mem_union, mem_endColours_nest,
    mem_strandColours_generatorExpression, endColours_tensor, Slice.src, Slice.tgt,
    List.mem_append, or_and_right, exists_or]
  grind

/-- The colours of the expression of a word of slices are those of the ends on its lines. -/
theorem mem_strandColours_wordExpression {V : C} : ∀ {s t : List (TangleEnd C)}
    (w : List (Slice C (CouponColour C))) (h : IsPath s w t),
    V ∈ strandColours (wordExpression w h) ↔
      (∃ a ∈ s, a.1 = V) ∨ ∃ x ∈ w, ∃ a ∈ x.src ++ x.tgt, a.1 = V
  | _, _, [], h => by simp [wordExpression, strandColours, mem_endColours_nest]
  | _, _, x :: w, h => by
    obtain ⟨rfl, h⟩ := h
    simp only [wordExpression, strandColours, Set.mem_union, mem_endColours_nest,
      mem_strandColours_sliceExpression, mem_strandColours_wordExpression w h,
      List.exists_mem_cons_iff, List.mem_append, or_and_right, exists_or]
    grind

/-- For a closed diagram and an expression of one class the notions of an edge with a colour in a
given class of objects agree. -/
theorem hasEdgeColouredIn_iff_isAdmissibleDiagram (I : ObjectProperty C)
    {L : ClosedRibbonGraphDiagram C}
    {M : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (hL : homMk (X := 𝟙_ _) (Y := 𝟙_ _) L = sliced M) :
    HasEdgeColouredIn L I ↔ RibbonGraph.IsAdmissibleDiagram I M := by
  have h : strandColours (wordExpression L.slices L.isPath) = strandColours M :=
    IsotopicB.strandColours_eq
      (SharedLemmasB.sliced_eq_iff.1 ((homMk_eq_sliced_wordExpression L).symm.trans hL))
  have e := fun V : C => mem_strandColours_wordExpression (V := V) L.slices L.isPath
  constructor
  · rintro ⟨x, hx, a, ha, hI⟩
    exact ⟨a.1, h.le ((e a.1).2 (Or.inr ⟨x, hx, a, ha, rfl⟩)), hI⟩
  · rintro ⟨V, hV, hI⟩
    obtain ⟨a, ha, -⟩ | ⟨x, hx, a, ha, rfl⟩ := (e V).1 (h.ge hV)
    · exact absurd ha List.not_mem_nil
    · exact ⟨x, hx, a, ha, hI⟩

end Published3.Links.CuttingPresentation
