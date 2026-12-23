/-
The evaluation of the boundary of a row of signed colours.
-/
import Canon.Lemmas.RibbonDiagram.RowComparison
import Canon.Lemmas.RibbonGraph.Eval.Centred
import Canon.Lemmas.RibbonGraph.Eval.Objects
import Canon.Lemmas.RibbonGraph.EvalLaws.FreeObjects

/-!
# The evaluation of the boundary of a row

The boundary `RibbonDiagramB.boundary X` of a bracketed row of signed colours is a centred object
of the category of ribbon diagrams over the square. The objects that its points contribute to
the evaluation are those of the entries of the row, so its evaluation is, up to rebracketing, the
object `RibbonDiagramB.obj X` attached to the row. This comparison
(`RibbonDiagramB.rowEval`) turns the tensorator of the evaluation into the identity of
`RibbonDiagramB.obj (X.tensor Y)`.

* `RibbonDiagramB.isCentred_boundary`: the boundary of a row is centred.
* `RibbonDiagramB.map_ptObj_pointList_boundary`: the objects of its points.
* `RibbonDiagramB.rowEval`: its evaluation is the object attached to the row.
* `RibbonDiagramB.evalObjTensor_comp_rowEval`: compatibility with juxtaposition.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB

noncomputable section

namespace RibbonDiagramB

variable {C : Type u}

/-- The boundary of a row lies on the centre line and is framed towards the viewer. -/
theorem isCentred_boundary : ∀ X : FreeMonoidalCategory (C × Bool), (boundary X).IsCentred
  | FreeMonoidalCategory.of a => by
    intro b hb
    obtain rfl : b = ((1 / 2, 1 / 2), (1, 0), a.1, a.2) := hb
    exact ⟨rfl, rfl⟩
  | FreeMonoidalCategory.unit => fun _ hb => absurd hb (Set.notMem_empty _)
  | FreeMonoidalCategory.tensor X Y =>
    Boundary.IsCentred.tensor (isCentred_boundary X) (isCentred_boundary Y)

variable [Category.{v} C] [MonoidalCategory C]

/-- The two comparisons of the product of a concatenation with the tensor product of the
products are inverse to each other. -/
theorem tensorListAppend_comp_tensorListAppend : ∀ l m : List C,
    (RibbonGraphB.tensorListAppend l m).hom ≫ (tensorListAppend l m).hom = 𝟙 _
  | [], m => (λ_ (tensorList m)).hom_inv_id
  | [a], [] => by
    show ((RibbonGraphB.tensorListAppend [a] ([] : List C)).hom ≫ (ρ_ a).inv) = _
    rw [RibbonGraphB.tensorListAppend_nil_right]
    simp [tensorList]
  | [a], b :: m => by
    refine (Category.comp_id _).trans ?_
    show (ρ_ a).inv ▷ tensorList (b :: m) ≫ (α_ a (𝟙_ C) (tensorList (b :: m))).hom ≫
      a ◁ (λ_ (tensorList (b :: m))).hom ≫ 𝟙 (a ⊗ tensorList (b :: m)) =
        𝟙 (a ⊗ tensorList (b :: m))
    simp
  | a :: b :: l, m => by
    have key : ∀ {P Q R S : C} (e : P ≅ Q) (F : Q ⟶ R) (G : R ⟶ Q) (u : P ⟶ P),
        u = 𝟙 P → F ≫ G = 𝟙 Q → (u ≫ e.hom ≫ F ≫ 𝟙 R) ≫ G ≫ e.inv = 𝟙 P := by
      intro P Q R S e F G u hu h
      rw [hu, Category.id_comp, Category.comp_id, Category.assoc, reassoc_of% h, Iso.hom_inv_id]
    refine key (S := a) (α_ a (tensorList (b :: l)) (tensorList m)) _ _ _
      (id_whiskerRight ..) ?_
    exact (MonoidalCategory.whiskerLeft_comp ..).symm.trans
      ((congrArg (a ◁ ·) (tensorListAppend_comp_tensorListAppend (b :: l) m)).trans
        (MonoidalCategory.whiskerLeft_id ..))

variable [RightRigidCategory C]

/-- The objects that the points of the boundary of a row contribute are those of its entries. -/
theorem map_ptObj_pointList_boundary : ∀ X : FreeMonoidalCategory (C × Bool),
    (boundary X).pointList.map Boundary.ptObj = endObjs X
  | FreeMonoidalCategory.of (V, d) => by
    rw [Boundary.pointList_of_pts_eq_singleton (a := ((1 / 2, 1 / 2), (1, 0), V, d)) rfl]
    cases d <;> rfl
  | FreeMonoidalCategory.unit => by
    show (Boundary.empty : Boundary C).pointList.map Boundary.ptObj = []
    rw [Boundary.pointList_empty]
    rfl
  | FreeMonoidalCategory.tensor X Y => by
    show ((boundary X).tensor (boundary Y)).pointList.map Boundary.ptObj = endObjs X ++ endObjs Y
    rw [Boundary.map_ptObj_pointList_tensor, map_ptObj_pointList_boundary X,
      map_ptObj_pointList_boundary Y]

/-- The evaluation of the boundary of a row is the object attached to the row. -/
def rowEval (X : FreeMonoidalCategory (C × Bool)) : (boundary X).evalObj ≅ obj X :=
  eqToIso (congrArg tensorList (map_ptObj_pointList_boundary X)) ≪≫ rowIso X

/-- **The comparison of the evaluation with the object of a row is compatible with
juxtaposition.** -/
theorem evalObjTensor_comp_rowEval (X Y : FreeMonoidalCategory (C × Bool)) :
    (Boundary.evalObjTensor (boundary X) (boundary Y)).hom ≫ (rowEval (X.tensor Y)).hom =
      (rowEval X).hom ⊗ₘ (rowEval Y).hom := by
  have key : ∀ {l l' m m' n : List C} (hl : l = l') (hm : m = m') (hn : n = l ++ m)
      (hn' : n = l' ++ m'),
      ((RibbonGraphB.tensorListAppend l m).hom ≫ eqToHom (congrArg tensorList hn.symm)) ≫
          eqToHom (congrArg tensorList hn') ≫ (tensorListAppend l' m').hom =
        eqToHom (congrArg tensorList hl) ⊗ₘ eqToHom (congrArg tensorList hm) := by
    intro l l' m m' n hl hm hn hn'
    subst hl hm hn
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
    rw [tensorListAppend_comp_tensorListAppend]
    simp
  have h := key (map_ptObj_pointList_boundary X) (map_ptObj_pointList_boundary Y)
    (Boundary.map_ptObj_pointList_tensor (boundary X) (boundary Y))
    (map_ptObj_pointList_boundary (X.tensor Y))
  unfold rowEval
  simp only [Iso.trans_hom, eqToIso.hom]
  refine Eq.trans ?_ ((congrArg (· ≫ ((rowIso X).hom ⊗ₘ (rowIso Y).hom)) h).trans
    (tensorHom_comp_tensorHom _ _ _ _))
  rw [Boundary.evalObjTensor_hom]
  refine (Category.assoc _ _ _).trans ?_
  simp only [Category.assoc]
  rfl

end RibbonDiagramB

end
