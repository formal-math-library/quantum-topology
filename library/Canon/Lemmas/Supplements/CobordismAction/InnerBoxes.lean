import Canon.Lemmas.HigherCat.ContractibleDiagonal
import Canon.Lemmas.Supplements.CobordismAction.BoxShapes
import Canon.Lemmas.Supplements.CobordismAction.SubBoxes
import Canon.Lemmas.Tangle.Higher.Colimit.EquivalenceCriterion

/-!
# The boxes inside a cell, as a functor on the operators

An operator of cells may shrink the intervals, so no single box in each cell is natural in the
operators.  All boxes inside a cell together are, and as the space of intervals inside given ones is
convex, they have the homotopy type of the shape of the cell.

## Main definitions

* `Supplements.innerBoxes`: the simplices of a diagram over the shapes of cells, with boxes inside
  the cells.

## Main results

* `Supplements.isWeakEquivalence_innerBoxes_shape`: forgetting the boxes is a weak equivalence.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open HigherBord HigherCat HigherFusion

noncomputable section

namespace Supplements

/-- The operator on the parameters of a simplex of the shape of a box. -/
def boxShape.operator {J : BoxCell} {K : (Fin 3 → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (x : ((boxShape.obj J).obj K).obj L) : Fin (L.unop.len + 1) →o Fin (J.cell.dim + 1) :=
  (SSet.stdSimplex.objEquiv x.2).toOrderHom

/-- The maps of the indices of intervals of a simplex of the shape of a box. -/
def boxShape.indices {J : BoxCell} {K : (Fin 3 → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (x : ((boxShape.obj J).obj K).obj L) (i : Fin 3) :
    Fin ((K.unop i).len + 1) →o Fin (J.cell.len i + 1) :=
  (x.1 i).toOrderHom

variable {Y : BoxCell ⥤ NUpleSimplicialSpace.{0} 3} (y : Y ⟶ boxShape)

/-- The boxes inside the cell `J`, together with a simplex of `Y` whose shape names the operator on
the parameters and the intervals of the cell in which those of the box lie. -/
def InnerBox (J : BoxCell) (K : (Fin 3 → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ) : Type :=
  {q : (∀ i : Fin 3, IntSimplex (K.unop i).len L.unop.len) × ((Y.obj J).obj K).obj L //
    IsBoxInside J.cell q.1 (boxShape.operator (((y.app J).app K).app L q.2))
      (boxShape.indices (((y.app J).app K).app L q.2))}

namespace InnerBox

variable {y} {J J' : BoxCell} {K K' : (Fin 3 → SimplexCategory)ᵒᵖ} {L L' : SimplexCategoryᵒᵖ}

/-- The simplex of `Y` under a box. -/
def shape (q : InnerBox y J K L) : ((Y.obj J).obj K).obj L := q.1.2

/-- A box is determined by its intervals and the simplex under it. -/
theorem ext {q q' : InnerBox y J K L} (h : q.1.1 = q'.1.1) (h' : q.shape = q'.shape) : q = q' :=
  Subtype.ext (Prod.ext h h')

/-- The restriction of the parameters of a box. -/
def spatial (f : L ⟶ L') (q : InnerBox y J K L) : InnerBox y J K L' :=
  ⟨(fun i => (q.1.1 i).spatial f.unop.toOrderHom, ((Y.obj J).obj K).map f q.1.2), by
    rw [NatTrans.naturality_apply]
    exact q.2.spatial f.unop.toOrderHom⟩

/-- The box of selected intervals. -/
def reindex (g : K ⟶ K') (q : InnerBox y J K L) : InnerBox y J K' L :=
  ⟨(fun i => (q.1.1 i).reindex (g.unop i).toOrderHom, ((Y.obj J).map g).app L q.1.2), by
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app ((y.app J).naturality g) L) q.1.2
    have h := q.2.reindex fun i => (g.unop i).toOrderHom
    exact e.symm ▸ h⟩

/-- An operator of cells takes the boxes inside its source to the same boxes inside its target. -/
def push (e : J ⟶ J') (q : InnerBox y J K L) : InnerBox y J' K L :=
  ⟨(q.1.1, ((Y.map e).app K).app L q.1.2), by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (y.naturality e) K) L) q.1.2
    exact h.symm ▸ q.2.comp e⟩

variable (y) in
/-- The largest box of a shape, which consists of intervals of the cell. -/
def largest (x : ((Y.obj J).obj K).obj L) : InnerBox y J K L :=
  ⟨(fun i => ((J.cell.I i).reindex (boxShape.indices (((y.app J).app K).app L x) i)).spatial
      (boxShape.operator (((y.app J).app K).app L x)), x), IsBoxInside.largest J.cell _ _⟩

/-- The largest boxes restrict to the largest boxes. -/
theorem largest_map (f : L ⟶ L') (x : ((Y.obj J).obj K).obj L) :
    largest y (((Y.obj J).obj K).map f x) = (largest y x).spatial f := by
  refine InnerBox.ext (funext fun i => ?_) rfl
  change IntSimplex.spatial _ (IntSimplex.reindex (boxShape.indices _ i) _) = _
  rw [NatTrans.naturality_apply]
  exact IntSimplex.spatial_comp f.unop.toOrderHom
    (boxShape.operator (((y.app J).app K).app L x)) _

/-- The boxes on the way from a box to the largest box of its shape. -/
def widen (q : InnerBox y J K L) (c : Fin (L.unop.len + 1) → ℝ) : InnerBox y J K L :=
  ⟨(fun i => IntSimplex.conv c (q.1.1 i) ((largest y q.shape).1.1 i), q.shape),
    q.2.conv (largest y q.shape).2 c⟩

end InnerBox

/-- The boxes inside cells, with simplices of the diagram `Y` over the shapes of cells, as a functor
on the operators of cells. -/
def innerBoxes : BoxCell ⥤ NUpleSimplicialSpace.{0} 3 where
  obj J :=
    { obj K :=
        { obj L := InnerBox y J K L
          map f := ↾fun q : InnerBox y J K _ => q.spatial f
          map_id L := ConcreteCategory.hom_ext _ _ fun q : InnerBox y J K L =>
            InnerBox.ext (funext fun i => IntSimplex.spatial_id (q.1.1 i))
              (ConcreteCategory.congr_hom (((Y.obj J).obj K).map_id L) q.shape)
          map_comp f g := ConcreteCategory.hom_ext _ _ fun q : InnerBox y J K _ =>
            InnerBox.ext (funext fun i => IntSimplex.spatial_comp g.unop.toOrderHom
                f.unop.toOrderHom (q.1.1 i))
              (ConcreteCategory.congr_hom (((Y.obj J).obj K).map_comp f g) q.shape) }
      map {K _} g :=
        { app L := ↾fun q : InnerBox y J K L => q.reindex g
          naturality L _ f := ConcreteCategory.hom_ext _ _ fun q : InnerBox y J K L =>
            show (q.spatial f).reindex g = (q.reindex g).spatial f from InnerBox.ext rfl
              (ConcreteCategory.congr_hom (((Y.obj J).map g).naturality f) q.shape) }
      map_id K := NatTrans.ext <| funext fun L => ConcreteCategory.hom_ext _ _
        fun q : InnerBox y J K L => show q.reindex (𝟙 K) = q from InnerBox.ext rfl
          (ConcreteCategory.congr_hom (NatTrans.congr_app ((Y.obj J).map_id K) L) q.shape)
      map_comp g h := NatTrans.ext <| funext fun L => ConcreteCategory.hom_ext _ _
        fun q : InnerBox y J _ L => show q.reindex (g ≫ h) = (q.reindex g).reindex h from
          InnerBox.ext rfl
            (ConcreteCategory.congr_hom (NatTrans.congr_app ((Y.obj J).map_comp g h) L) q.shape) }
  map {J _} e :=
    { app K :=
        { app L := ↾fun q : InnerBox y J K L => q.push e
          naturality L _ f := ConcreteCategory.hom_ext _ _ fun q : InnerBox y J K L =>
            show (q.spatial f).push e = (q.push e).spatial f from InnerBox.ext rfl
              (ConcreteCategory.congr_hom (((Y.map e).app K).naturality f) q.shape) }
      naturality K _ g := NatTrans.ext <| funext fun L => ConcreteCategory.hom_ext _ _
        fun q : InnerBox y J K L => show (q.reindex g).push e = (q.push e).reindex g from
          InnerBox.ext rfl (ConcreteCategory.congr_hom
            (NatTrans.congr_app ((Y.map e).naturality g) L) q.shape) }
  map_id J := NatTrans.ext <| funext fun K => NatTrans.ext <| funext fun L =>
    ConcreteCategory.hom_ext _ _ fun q : InnerBox y J K L =>
      show q.push (𝟙 J) = q from InnerBox.ext rfl (ConcreteCategory.congr_hom
        (NatTrans.congr_app (NatTrans.congr_app (Y.map_id J) K) L) q.shape)
  map_comp {J _ _} e e' := NatTrans.ext <| funext fun K => NatTrans.ext <| funext fun L =>
    ConcreteCategory.hom_ext _ _ fun q : InnerBox y J K L =>
      show q.push (e ≫ e') = (q.push e).push e' from InnerBox.ext rfl (ConcreteCategory.congr_hom
        (NatTrans.congr_app (NatTrans.congr_app (Y.map_comp e e') K) L) q.shape)

/-- The simplices of `Y` under the boxes. -/
def innerBoxes.shape : innerBoxes y ⟶ Y where
  app J :=
    { app K := { app L := ↾fun q : InnerBox y J K L => q.1.2, naturality _ _ _ := rfl }
      naturality _ _ _ := rfl }
  naturality _ _ _ := rfl

/-- The boxes inside a cell with a given shape form a contractible space. -/
theorem isWeakEquivalence_innerBoxes_shape (J : BoxCell) (K : (Fin 3 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (((innerBoxes.shape y).app J).app K) := by
  let s : (Y.obj J).obj K ⟶ ((innerBoxes y).obj J).obj K :=
    { app L := ↾fun x => InnerBox.largest y x
      naturality L L' f := ConcreteCategory.hom_ext _ _ fun x => InnerBox.largest_map f x }
  have hH {L L'} (f : L ⟶ L') (q : InnerBox y J K L) (c : Fin (L.unop.len + 1) → ℝ) :
      (q.widen c).spatial f = (q.spatial f).widen (c ∘ f.unop.toOrderHom) := by
    refine InnerBox.ext (funext fun i => (IntSimplex.conv_spatial _ _ _ _).trans ?_) rfl
    exact congrArg (fun r : InnerBox y J K L' => IntSimplex.conv _ _ (r.1.1 i))
      (InnerBox.largest_map f q.shape).symm
  refine isWeakEquivalence_of_homotopyInverse _ s (Eq.symm ?_) rfl
  exact HomotopyClass.mk_eq_of_homotopy (homotopyOfEnds
    (HigherTangle.Bridge.cylinderMap (fun L q c => InnerBox.widen q c) hH)
    (HigherTangle.Bridge.ι₀_cylinderMap _ _ fun L q => InnerBox.ext (funext fun i =>
      IntSimplex.conv_eq_left (fun _ => rfl) _ _) rfl)
    (HigherTangle.Bridge.ι₁_cylinderMap _ _ fun L q => InnerBox.ext (funext fun i =>
      IntSimplex.conv_eq_right (fun _ => rfl) _ _) rfl))

end Supplements

end
