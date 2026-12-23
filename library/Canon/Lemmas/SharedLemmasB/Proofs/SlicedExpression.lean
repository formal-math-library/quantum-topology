/-
Expressions in elementary graphs are isotopic exactly when their sliced diagrams are.
-/
import Canon.Bridge.Proofs.CGP.SlicedInverse
import Canon.Lemmas.SharedLemmasB.Proofs.PlainReading
import Canon.Lemmas.RibbonDiagram.RowRibbon

/-!
# Isotopic expressions and isotopic sliced diagrams

Coloured ribbon graphs have two descriptions by generators: expressions in elementary graphs modulo
`RibbonDiagramB.IsotopicB`, and sliced diagrams modulo `Canon.SlicedTangle.Equivalent`.  The rows
and the classes of expressions form a ribbon category, in which every expression has its own class
as value.  This reading factors through sliced diagrams, so the two relations agree.

## Main results

* `SharedLemmasB.sliced_eq_iff`: the two relations agree.
* `SharedLemmasB.exists_sliced_eq`: a sliced diagram between single ends comes from an expression.
-/

universe v u

open CategoryTheory MonoidalCategory

noncomputable section

namespace SharedLemmasB

open RibbonDiagramB RibbonDiagramB.OtherBridge
open Canon Canon.SlicedTangle Canon.SlicedTangle.DiagramCategory

namespace RowReading

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

attribute [local instance] Row.rightRigid

/-- A signed colour as a row. -/
abbrev entry (a : C × Bool) : Row C := FreeMonoidalCategory.of a

/-- A row is the product of its entries. -/
def rebuild : ∀ X : FreeMonoidalCategory (C × Bool),
    (FreeMonoidalCategory.project entry).obj X ≅ (show Row C from X)
  | .of _ => Iso.refl _
  | .unit => Iso.refl _
  | .tensor X Y => rebuild X ⊗ᵢ rebuild Y

/-- Rebracketings of the products of the entries are rebracketings of rows. -/
theorem project_map_comp_rebuild {X Y : FreeMonoidalCategory (C × Bool)} (s : X ⟶ Y) :
    (FreeMonoidalCategory.project entry).map s ≫ (rebuild Y).hom =
      (rebuild X).hom ≫ Row.ofStruct s := by
  have hid : ∀ W : FreeMonoidalCategory (C × Bool),
      𝟙 ((FreeMonoidalCategory.project entry).obj W) ≫ (rebuild W).hom =
        (rebuild W).hom ≫ 𝟙 (show Row C from W) := fun W =>
    (Category.id_comp _).trans (Category.comp_id _).symm
  induction s using FreeMonoidalCategory.Hom.inductionOn with
  | id X => exact (hid X).trans (congrArg (_ ≫ ·) (Row.ofStruct_id X).symm)
  | α_hom X Y Z => exact (associator_naturality _ _ _).symm
  | α_inv X Y Z => exact (associator_inv_naturality _ _ _).symm
  | l_hom X =>
    exact ((congrArg (· ≫ _) (id_tensorHom _ _)).trans (leftUnitor_naturality _)).symm
  | l_inv X =>
    exact (congrArg (_ ≫ ·) (id_tensorHom _ _)).trans (leftUnitor_inv_naturality _).symm
  | ρ_hom X =>
    exact ((congrArg (· ≫ _) (tensorHom_id _ _)).trans (rightUnitor_naturality _)).symm
  | ρ_inv X =>
    exact (congrArg (_ ≫ ·) (tensorHom_id _ _)).trans (rightUnitor_inv_naturality _).symm
  | comp a b ha hb =>
    exact (congrArg (· ≫ _) (Functor.map_comp _ a b)).trans
      (comp_square ha hb (Row.ofStruct_comp a b).symm)
  | @whiskerLeft W Y Z a ha =>
    refine (congrArg (· ≫ _) ((project_map_whiskerLeft _ W a).trans
      (id_tensorHom _ _).symm)).trans ?_
    exact (tensor_square (hid W) ha).trans (congrArg (_ ≫ ·) (Row.ofStruct_whiskerLeft W a).symm)
  | @whiskerRight Y Z a W ha =>
    refine (congrArg (· ≫ _) ((project_map_whiskerRight _ a W).trans
      (tensorHom_id _ _).symm)).trans ?_
    exact (tensor_square ha (hid W)).trans (congrArg (_ ≫ ·) (Row.ofStruct_whiskerRight a W).symm)

/-- Expressions read as their own classes. -/
def interpretation : Interpretation C (Row C) where
  point := entry
  twist A := Row.twist.app A
  cup V := Row.mk (RibbonDiagramB.cup V)
  cap V := Row.mk (RibbonDiagramB.cap V)
  coupon X Y f := (rebuild X).hom ≫
    (show (show Row C from X) ⟶ Y from Row.mk (RibbonDiagramB.coupon X Y f)) ≫ (rebuild Y).inv

/-- The value of an expression is its class. -/
theorem value_comp_rebuild {X Y : FreeMonoidalCategory (C × Bool)} (T : RibbonDiagramB C X Y) :
    interpretation.value T ≫ (rebuild Y).hom =
      (rebuild X).hom ≫ (show (show Row C from X) ⟶ Y from Row.mk T) := by
  have hθ : ∀ X : FreeMonoidalCategory (C × Bool),
      (Row.twist.app ((FreeMonoidalCategory.project entry).obj X)).hom ≫ (rebuild X).hom =
        (rebuild X).hom ≫ (Row.twist.app (show Row C from X)).hom := fun X =>
    (Row.twist.hom.naturality (rebuild X).hom).symm
  induction T with
  | id X => exact (Category.id_comp _).trans (Category.comp_id _).symm
  | comp f g hf hg => exact comp_square hf hg rfl
  | tensor f g hf hg => exact tensor_square hf hg
  | struct s => exact project_map_comp_rebuild s
  | crossing X Y => exact (BraidedCategory.braiding_naturality _ _).symm
  | crossingInv X Y =>
    exact inv_square (β_ _ _) (β_ (show Row C from X) Y)
      (BraidedCategory.braiding_naturality _ _).symm
  | twist X => exact hθ X
  | twistInv X => exact inv_square (Row.twist.app _) (Row.twist.app (show Row C from X)) (hθ X)
  | cup V =>
    exact (congrArg (_ ≫ ·) (id_tensorHom_id _ _)).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  | cap V =>
    exact (Category.comp_id _).trans
      ((congrArg (· ≫ _) (id_tensorHom_id _ _)).trans (Category.id_comp _)).symm
  | coupon X Y f =>
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id _))))

variable (C) in
/-- The rows and the classes of expressions form a ribbon category. -/
@[instance_reducible]
def ribbonCategory : RibbonCategory (Row C) :=
  TensorCat.toOtherRibbonCategory Row.twist Row.isRibbon

attribute [local instance] ribbonCategory

/-- A downward end is the dual of the upward one. -/
theorem endObject_eq_entry : ∀ a : C × Bool, endObject (fun V => entry (V, true)) a = entry a
  | (_, true) => rfl
  | (_, false) => rfl

/-- The reading of expressions as their own classes, with the pairings of the dual rows. -/
def reading : RibbonReading C (Row C) where
  toInterpretation := interpretation
  endObject_eq := endObject_eq_entry
  twist_eq _ := rfl
  coevaluation_eq _ := (congrArg (_ ≫ ·) (id_tensorHom_id _ _)).trans (Category.comp_id _)
  evaluation_eq _ := ((congrArg (· ≫ _) (id_tensorHom_id _ _)).trans (Category.id_comp _)).symm

/-- A coupon does not see the bracketing of its legs. -/
theorem isPlain_reading : PlainReading.IsPlain (reading (C := C)) := by
  intro X X' Y Y' s f t
  have h := Row.sound (IsotopicB.coupon_struct s f t)
  refine (cancel_mono (rebuild Y').hom).1 ((value_comp_rebuild (RibbonDiagramB.coupon X' Y'
    ((FreeMonoidalCategory.project signedObj).map s ≫ f ≫
      (FreeMonoidalCategory.project signedObj).map t))).trans ?_)
  exact (congrArg (_ ≫ ·) h.symm).trans (value_comp_rebuild ((RibbonDiagramB.struct s).comp
    ((RibbonDiagramB.coupon X Y f).comp (RibbonDiagramB.struct t)))).symm

variable [BraidedCategory C] [RibbonCategory C]

/-- Expressions with one class of sliced diagrams are isotopic. -/
theorem isotopicB_of_sliced_eq {X Y : FreeMonoidalCategory (C × Bool)}
    {T T' : RibbonDiagramB C X Y} (h : sliced T = sliced T') : IsotopicB T T' := by
  have e := PlainReading.value_eq_of_sliced_eq isPlain_reading h
  refine Row.isotopic ((cancel_epi (rebuild X).hom).1 ?_)
  exact (value_comp_rebuild T).symm.trans
    ((congrArg (· ≫ _) e).trans (value_comp_rebuild T'))

end RowReading

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C]

/-- **Expressions are isotopic exactly when their sliced diagrams are.** -/
theorem sliced_eq_iff {X Y : FreeMonoidalCategory (C × Bool)} {T T' : RibbonDiagramB C X Y} :
    sliced T = sliced T' ↔ IsotopicB T T' :=
  ⟨RowReading.isotopicB_of_sliced_eq, sliced_eq_of_isotopic⟩

/-- Every sliced diagram between single upward ends is the class of an expression. -/
theorem exists_sliced_eq {V : C}
    (T : SlicedTangle C (CouponColour C) [(V, true)] [(V, true)]) :
    ∃ E : RibbonDiagramB C (FreeMonoidalCategory.of (V, true)) (FreeMonoidalCategory.of (V, true)),
      homMk (X := line (.of (V, true))) (Y := line (.of (V, true))) T = sliced E := by
  refine ⟨(RibbonDiagramB.struct (nestSingle (V, true)).inv).comp ((wordExpression T.slices
    T.isPath).comp (RibbonDiagramB.struct (nestSingle (V, true)).hom)), ?_⟩
  refine Eq.trans ?_ (sliced_conj _ _ _ _ rfl rfl (line_nest [(V, true)]) (line_nest [(V, true)])
    (sliced_wordExpression T.slices T.isPath)).symm
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

end SharedLemmasB

end
