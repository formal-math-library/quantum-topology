/-
Expressions in elementary graphs drawn in the skein category of the plane.
-/
import Canon.Lemmas.RibbonGraph.Cylinder.Translate
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.RowCoupon
import Canon.Lemmas.RibbonGraph.Surface.PlanePoints.PointFunctor
import Canon.Lemmas.RibbonGraph.Surface.PlanePoints.Tracks

/-!
# Drawn expressions in the plane

An expression in elementary graphs gives, by a drawing in the unit square, a morphism between
rows of points in the skein category of the plane. It depends only on the value of the expression,
and composition of expressions becomes composition. An expression made of moving points is the
track of their motion.

## Main definitions

* `RibbonGraphB.SkeinCat.rowObj`: the object of a row.
* `RibbonGraphB.SkeinCat.drawn`: the morphism of an expression.

## Main statements

* `RibbonGraphB.SkeinCat.drawn_congr`, `drawn_comp`, `drawn_id`.
* `RibbonGraphB.SkeinCat.drawn_eq_frameTrack`: expressions drawn by moving points.
* `RibbonGraphB.toSurface_tubeFigure_point`: one moved point of a row traces a strand.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C]

/-- One point carried along a path of blocks traces the strand of the moved framed point. -/
theorem toSurface_tubeFigure_point [MonoidalCategory C] [RightRigidCategory C] {P : ℝ → Block}
    (hP : ContDiff ℝ ∞ P) (a : C) :
    ((RibbonDiagramB.point (a, true)).tubeFigure P).toSurface =
      frameStrand (fun t => ((P t).app (1 / 2, 1 / 2), (P t).lin (1, 0))) a := by
  have hf : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun z : ℝ × (ℝ × ℝ) => (P z.1).app z.2) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    refine ContDiff.contMDiff ?_
    have := hP.comp (contDiff_fst (F := ℝ × ℝ) (E := ℝ))
    unfold Block.app
    fun_prop
  have hlin : ∀ (m : Block) (p v : ℝ × ℝ),
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) m.app p : ℝ × ℝ →L[ℝ] ℝ × ℝ) v = m.lin v := by
    intro m p v
    have h : HasFDerivAt m.app ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight m.2.1 +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight m.2.2) p :=
      ((hasFDerivAt_fst.smul_const m.2.1).const_add m.1).add (hasFDerivAt_snd.smul_const m.2.2)
    exact (congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ => L v)
      (mfderiv_eq_fderiv.trans h.fderiv)).trans rfl
  have hX : (RibbonDiagramB.point (a, true) : Boundary C).toSurface =
      SurfaceBoundary.single openSquareOpens
        (⟨(1 / 2, 1 / 2), (1, 0)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))
        (show ((1 / 2, 1 / 2) : ℝ × ℝ) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 by norm_num)
        (show ((1, 0) : ℝ × ℝ) ≠ 0 by simp) a true :=
    SurfaceBoundary.ext_pts
      (image_singleton (a := (((1 / 2, 1 / 2) : ℝ × ℝ), ((1, 0) : ℝ × ℝ), a, true)))
  rw [Boundary.toSurface_tubeFigure hP, hX, ← SurfaceFigure.across_eq_mapSpace,
    show (fun q : (ℝ × ℝ) × ℝ => surfacePt (Block.tube P (spacePt q))) =
      levelMap (fun t => (P t).app) id id from rfl]
  exact cylinder_single_across_eq_frameStrand hf contDiff_id
    (u := fun t => ((P t).app (1 / 2, 1 / 2), (P t).lin (1, 0)))
    (by unfold Block.app Block.lin; fun_prop) _ _ a (fun _ => rfl) fun s => hlin _ _ _

namespace SkeinCat

variable [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C] [Preadditive C]
  (k : Type w) [CommRing k] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  (θ : 𝟭 C ≅ 𝟭 C) {X Y Z : FreeMonoidalCategory (C × Bool)}

omit [BraidedCategory C] [Preadditive C] in
/-- The boundary of a row in the plane. -/
abbrev rowBoundary (X : FreeMonoidalCategory (C × Bool)) :
    SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (⊤ : Opens (ℝ × ℝ)) C :=
  (RibbonDiagramB.boundary X).toSurface.inclusion le_top

/-- The object of a row in the plane. -/
abbrev rowObj (X : FreeMonoidalCategory (C × Bool)) : SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) :=
  obj k θ (rowBoundary X)

/-- The morphism of a drawn expression. -/
def drawn (D : RibbonDiagramB C X Y) : rowObj k θ X ⟶ rowObj k θ Y :=
  homMk k θ ((RibbonDiagramB.isDrawn D).choose.toSurface.inclusion le_top)

/-- It is the morphism of every diagram with the figure of the expression. -/
theorem homMk_eq_drawn {D : RibbonDiagramB C X Y}
    {S : SurfaceDiagram (⊤ : Opens (ℝ × ℝ)) (rowBoundary X) (rowBoundary Y)}
    (h : S.figure = (RibbonDiagramB.figure D).toSurface) : homMk k θ S = drawn k θ D := by
  refine (homMk_eq_of_figure_eq k θ ?_).symm
  exact h.trans ((Diagram.figure_toSurface _).trans
    (congrArg Figure.toSurface (RibbonDiagramB.isDrawn D).choose_spec)).symm

/-- It depends only on the value of the expression. -/
theorem drawn_congr (hθ : TensorCat.IsRibbon θ) {D D' : RibbonDiagramB C X Y}
    (h : RibbonDiagramB.eval θ D = RibbonDiagramB.eval θ D') : drawn k θ D = drawn k θ D' :=
  homMk_toSurface_eq_of_eval_eq k θ hθ (U := (⊤ : Opens (ℝ × ℝ))) (fun _ _ => trivial) le_top
    (RibbonDiagramB.isDrawn D).choose_spec (RibbonDiagramB.isDrawn D').choose_spec h

/-- Composed expressions are drawn on top of each other. -/
theorem drawn_comp (D : RibbonDiagramB C X Y) (E : RibbonDiagramB C Y Z) :
    drawn k θ D ≫ drawn k θ E = drawn k θ (D.comp E) := by
  have hS : (RibbonDiagramB.isDrawn D).choose.IsStack (RibbonDiagramB.isDrawn E).choose
      (RibbonDiagramB.isDrawn (D.comp E)).choose := by
    refine ⟨?_, ?_⟩ <;>
    · rw [(RibbonDiagramB.isDrawn (D.comp E)).choose_spec, (RibbonDiagramB.isDrawn D).choose_spec,
        (RibbonDiagramB.isDrawn E).choose_spec]
      rfl
  exact homMk_comp_homMk k θ
    (SurfaceDiagram.IsStack.inclusion le_top ((Diagram.isStack_toSurface_iff _ _ _).2 hS))

/-- The identity expression is the identity. -/
theorem drawn_id : drawn k θ (RibbonDiagramB.id X : RibbonDiagramB C X X) = 𝟙 (rowObj k θ X) :=
  homMk_eq_id k θ (SurfaceDiagram.IsVertical.inclusion le_top
    ((Diagram.isVertical_toSurface_iff _).2 (RibbonDiagramB.isDrawn _).choose_spec))

/-- An expression drawn by moving points is their track. -/
theorem drawn_eq_frameTrack {n : ℕ} {D : RibbonDiagramB C X Y}
    {x : Fin n → ℝ → (ℝ × ℝ) × (ℝ × ℝ)} {a : Fin n → C} (hx : IsFramePath x)
    (hA : (rowBoundary X).pts = framedPoints (x · 0) a)
    (hB : (rowBoundary Y).pts = framedPoints (x · 1) a)
    (h : (RibbonDiagramB.figure D).toSurface = ⨆ i, frameStrand (x i) (a i)) :
    drawn k θ D = frameTrack k θ hx hA hB := by
  obtain ⟨S, hS⟩ := hx.exists_diagram hA hB
  rw [← homMk_eq_frameTrack k θ hx hA hB hS]
  exact (homMk_eq_drawn k θ (hS.trans h.symm)).symm

end SkeinCat

end RibbonGraphB

end
