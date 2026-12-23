/-
Instances of the skein relation between closed pieces drawn in a cube.
-/
import Canon.Lemmas.Skein.RibbonSkein.Basic
import Canon.Lemmas.RibbonGraph.SpaceDrawing

/-!
# Skein relations between closed pieces

The identity parametrises an oriented coordinate cube of space.  Diagrams without free ends
which are drawn in a coordinate cube give instances of the skein relation as soon as their
evaluations have the linear combination zero: outside the cube all the graphs are empty.

## Main results

* `RibbonSkein.isOrientedCube_id`: the identity is an oriented coordinate cube of space.
* `RibbonSkein.isRelationInstance_of_figure_eq`: graphs which are the images of closed drawn
  expressions under one oriented coordinate cube form an instance of the skein relation when
  the evaluations of the expressions have the linear combination zero.
* `RibbonSkein.mk_eq_smul_of_figure_eq`, `RibbonSkein.mk_eq_add_of_figure_eq`: the classes of
  such graphs satisfy the linear relations between the evaluations of their expressions.
* `RibbonSkein.mk_drawnGraph_eq_smul`: the classes of two closed drawn expressions whose
  evaluations are proportional are proportional in the skein module of space.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

namespace RibbonSkein

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- The identity of space parametrises an oriented coordinate cube of space. -/
theorem isOrientedCube_id : IsOrientedCube spaceManifoldOrientation (id : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) :=
  ⟨contMDiff_id, Manifold.Orientation.Preserves.id _, injOn_id _⟩

/-- The differential of a map that parametrises an oriented coordinate cube is a linear
isomorphism at every point, so the manifold has dimension three. -/
theorem IsOrientedCube.finrank_eq {β : ℝ × ℝ × ℝ → M} (h : IsOrientedCube o β) :
    Module.finrank ℝ E = 3 := by
  obtain ⟨A, -, -⟩ := h.2.1 0
  exact A.finrank_eq.symm.trans finrank_space

section Parts

variable {β : ℝ × ℝ × ℝ → M} {F : Figure V} {K : Set (ℝ × ℝ × ℝ)}

omit [MonoidalCategory V] [RightRigidCategory V] [IsManifold I ∞ M] in
/-- If all the points and squares of a figure of space lie in a set, the image of the figure
under a map lies in the image of the set: its part there is the whole image. -/
theorem part_image_image (hpt : ∀ z ∈ F.1, z.1 ∈ K) (hsq : ∀ w ∈ F.2, range w.1 ⊆ K) :
    ManifoldFigure.part (Figure.image I β F) (β '' K) = Figure.image I β F := by
  refine Prod.ext ?_ ?_
  · ext z
    simp only [ManifoldFigure.part, Figure.image, mem_ofPred_eq, mem_image,
      and_iff_left_iff_imp]
    rintro ⟨z', hz', rfl⟩
    exact ⟨z'.1, hpt z' hz', rfl⟩
  · ext w
    simp only [ManifoldFigure.part, Figure.image, mem_ofPred_eq, and_iff_left_iff_imp]
    rintro ⟨w', hw', -, hs⟩
    have h0 : (0 : ℝ × ℝ) ∈ unitSquare := ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
    refine ⟨β (w'.1 ⟨0, h0⟩), ?_, w'.1 ⟨0, h0⟩, hsq w' hw' ⟨⟨0, h0⟩, rfl⟩, rfl⟩
    rw [hs.range_eq]
    exact ⟨⟨0, h0⟩, rfl⟩

omit [MonoidalCategory V] [RightRigidCategory V] [IsManifold I ∞ M] in
/-- If all the points and squares of a figure of space lie in a set, the image of the figure
under a map has no part outside the image of the set. -/
theorem part_image_compl_image (hpt : ∀ z ∈ F.1, z.1 ∈ K) (hsq : ∀ w ∈ F.2, range w.1 ⊆ K) :
    ManifoldFigure.part (Figure.image I β F) (β '' K)ᶜ = (∅, ∅) := by
  refine Prod.ext ?_ ?_
  · ext z
    simp only [ManifoldFigure.part, Figure.image, mem_ofPred_eq, mem_image,
      mem_empty_iff_false, iff_false, not_and, mem_compl_iff, not_not]
    rintro ⟨z', hz', rfl⟩
    exact ⟨z'.1, hpt z' hz', rfl⟩
  · ext w
    simp only [ManifoldFigure.part, Figure.image, mem_ofPred_eq, mem_empty_iff_false, iff_false,
      not_and]
    rintro ⟨w', hw', -, hs⟩ ⟨x, hx, hxK⟩
    rw [hs.range_eq] at hx
    obtain ⟨q, rfl⟩ := hx
    exact hxK ⟨w'.1 q, hsq w' hw' ⟨q, rfl⟩, rfl⟩

end Parts

variable {k : Type*} [CommRing k] [BraidedCategory V] [Preadditive V] [Linear k V]
  [MonoidalPreadditive V] [MonoidalLinear k V]
  {θ : 𝟭 V ≅ 𝟭 V}

/-- **Relations between closed pieces.**  Let `β` parametrise an oriented coordinate cube, and
let the graphs `T i` be the images under `β` of the figures drawn by expressions `D i` without
free ends, each of which is the figure of a ribbon diagram of the cube.  If the evaluations of
the expressions satisfy `∑ i, c i • F(D i) = 0`, the graphs form an instance of the skein
relation in the cube `β`: outside the cube all of them are empty. -/
theorem isRelationInstance_of_figure_eq (hθ : TensorCat.IsRibbon θ) {n : ℕ} {c : Fin n → k}
    {T : Fin n → InManifold V o} {β : ℝ × ℝ × ℝ → M} (hβ : IsOrientedCube o β)
    {D : Fin n → RibbonDiagramB V FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (hD : ∀ i, (D i).IsDrawn) (hT : ∀ i, (T i).figure = Figure.image I β (D i).figure)
    (h : ∑ i, c i • RibbonDiagramB.eval θ (D i) = 0) : IsRelationInstance θ o c T β D := by
  have hcube := fun i => figure_subset_cube_of_isDrawn (hD i)
  refine ⟨hθ, hβ, fun i j => ?_, fun i => ?_, h⟩
  · show ManifoldFigure.part (T i).figure (β '' Icc 0 1)ᶜ =
      ManifoldFigure.part (T j).figure (β '' Icc 0 1)ᶜ
    rw [hT i, hT j, part_image_compl_image (hcube i).1 (hcube i).2,
      part_image_compl_image (hcube j).1 (hcube j).2]
  · show ManifoldFigure.part (T i).figure (β '' Icc 0 1) = Figure.image I β (D i).figure
    rw [hT i, part_image_image (hcube i).1 (hcube i).2]

/-- The classes in the skein module of graphs which are the images of closed drawn expressions
under one oriented coordinate cube satisfy every linear relation that the evaluations of the
expressions satisfy. -/
theorem sum_smul_mk_of_figure_eq (hθ : TensorCat.IsRibbon θ) {n : ℕ} {c : Fin n → k}
    {T : Fin n → InManifold V o} {β : ℝ × ℝ × ℝ → M} (hβ : IsOrientedCube o β)
    {D : Fin n → RibbonDiagramB V FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (hD : ∀ i, (D i).IsDrawn) (hT : ∀ i, (T i).figure = Figure.image I β (D i).figure)
    (h : ∑ i, c i • RibbonDiagramB.eval θ (D i) = 0) :
    ∑ i, c i • skeinModule.mk k θ (T i) = 0 :=
  skeinModule.sum_smul_mk_eq_zero (isRelationInstance_of_figure_eq hθ hβ hD hT h)

/-- If two graphs are the images of closed drawn expressions under one oriented coordinate cube
and the evaluation of the first expression is a multiple of the evaluation of the second, the
class of the first graph in the skein module is the same multiple of the class of the second. -/
theorem mk_eq_smul_of_figure_eq (hθ : TensorCat.IsRibbon θ) {T T' : InManifold V o}
    {β : ℝ × ℝ × ℝ → M} (hβ : IsOrientedCube o β)
    {D D' : RibbonDiagramB V FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (hD : D.IsDrawn) (hD' : D'.IsDrawn) (hT : T.figure = Figure.image I β D.figure)
    (hT' : T'.figure = Figure.image I β D'.figure) (a : k)
    (h : RibbonDiagramB.eval θ D = a • RibbonDiagramB.eval θ D') :
    skeinModule.mk k θ T = a • skeinModule.mk k θ T' := by
  have key := sum_smul_mk_of_figure_eq hθ (c := ![1, -a]) (T := ![T, T']) hβ
    (D := ![D, D'])
    (fun i => by
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hD
      · refine Fin.cases ?_ (fun l => l.elim0) j
        exact hD')
    (fun i => by
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hT
      · refine Fin.cases ?_ (fun l => l.elim0) j
        exact hT')
    (by
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, neg_smul, h]
      exact add_neg_cancel _)
  rw [Fin.sum_univ_two] at key
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, neg_smul] at key
  exact add_neg_eq_zero.1 key

/-- If three graphs are the images of closed drawn expressions under one oriented coordinate
cube and the evaluation of the first expression is the sum of the evaluations of the other two,
the class of the first graph in the skein module is the sum of the classes of the other two. -/
theorem mk_eq_add_of_figure_eq (hθ : TensorCat.IsRibbon θ) {T T₁ T₂ : InManifold V o}
    {β : ℝ × ℝ × ℝ → M} (hβ : IsOrientedCube o β)
    {D D₁ D₂ : RibbonDiagramB V FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (hD : D.IsDrawn) (hD₁ : D₁.IsDrawn) (hD₂ : D₂.IsDrawn)
    (hT : T.figure = Figure.image I β D.figure) (hT₁ : T₁.figure = Figure.image I β D₁.figure)
    (hT₂ : T₂.figure = Figure.image I β D₂.figure)
    (h : RibbonDiagramB.eval θ D = RibbonDiagramB.eval θ D₁ + RibbonDiagramB.eval θ D₂) :
    skeinModule.mk k θ T = skeinModule.mk k θ T₁ + skeinModule.mk k θ T₂ := by
  have key := sum_smul_mk_of_figure_eq (k := k) hθ (c := ![1, -1, -1])
    (T := ![T, T₁, T₂]) hβ (D := ![D, D₁, D₂])
    (fun i => by
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hD
      · refine Fin.cases ?_ (fun l => ?_) j
        · exact hD₁
        · refine Fin.cases ?_ (fun m => m.elim0) l
          exact hD₂)
    (fun i => by
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hT
      · refine Fin.cases ?_ (fun l => ?_) j
        · exact hT₁
        · refine Fin.cases ?_ (fun m => m.elim0) l
          exact hT₂)
    (by
      rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, one_smul, neg_smul, h]
      abel)
  rw [Fin.sum_univ_three] at key
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, one_smul, neg_smul] at key
  rw [add_assoc, ← neg_add, add_neg_eq_zero] at key
  exact key

/-! ### Closed expressions drawn in space -/

/-- Closed expressions drawn in space form an instance of the skein relation in the unit cube as
soon as their evaluations have the linear combination zero. -/
theorem isRelationInstance_drawnGraph (hθ : TensorCat.IsRibbon θ) {n : ℕ} (c : Fin n → k)
    (D : Fin n → RibbonDiagramB V FreeMonoidalCategory.unit FreeMonoidalCategory.unit)
    (hD : ∀ i, (D i).IsDrawn) (h : ∑ i, c i • RibbonDiagramB.eval θ (D i) = 0) :
    IsRelationInstance θ spaceManifoldOrientation c (fun i => drawnGraph (D i) (hD i)) id D :=
  isRelationInstance_of_figure_eq hθ isOrientedCube_id hD (fun _ => figure_drawnGraph _ _) h

/-- If the evaluation of a closed drawn expression is a multiple of the evaluation of another
one, the class of the first in the skein module of space is the same multiple of the class of
the second. -/
theorem mk_drawnGraph_eq_smul (hθ : TensorCat.IsRibbon θ)
    {D D' : RibbonDiagramB V FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (hD : D.IsDrawn) (hD' : D'.IsDrawn) (a : k)
    (h : RibbonDiagramB.eval θ D = a • RibbonDiagramB.eval θ D') :
    skeinModule.mk k θ (drawnGraph D hD) = a • skeinModule.mk k θ (drawnGraph D' hD') :=
  mk_eq_smul_of_figure_eq hθ isOrientedCube_id hD hD' (figure_drawnGraph _ _)
    (figure_drawnGraph _ _) a h

/-- If the evaluation of a closed drawn expression is the sum of the evaluations of two other
ones, its class in the skein module of space is the sum of their classes. -/
theorem mk_drawnGraph_eq_add (hθ : TensorCat.IsRibbon θ)
    {D D₁ D₂ : RibbonDiagramB V FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (hD : D.IsDrawn) (hD₁ : D₁.IsDrawn) (hD₂ : D₂.IsDrawn)
    (h : RibbonDiagramB.eval θ D = RibbonDiagramB.eval θ D₁ + RibbonDiagramB.eval θ D₂) :
    skeinModule.mk k θ (drawnGraph D hD) =
      skeinModule.mk k θ (drawnGraph D₁ hD₁) + skeinModule.mk k θ (drawnGraph D₂ hD₂) :=
  mk_eq_add_of_figure_eq hθ isOrientedCube_id hD hD₁ hD₂ (figure_drawnGraph _ _)
    (figure_drawnGraph _ _) (figure_drawnGraph _ _) h

end RibbonSkein
