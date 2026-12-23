/-
The double loops of a pointed space, one direction after the other.
-/
import Canon.Lemmas.HigherCat.BasedEvaluation
import Canon.Lemmas.Supplements.CobordismAction.DoubleLoops
import Mathlib.CategoryTheory.Functor.CurryingThree

/-!
# Iterated loops

The double loops of a pointed space can be formed one direction after the other: from the simplices
with all vertices at the base point, which again have a base point.  In this form they have a left
adjoint, which collapses the objects and the arrows in the first direction of a 3-uple simplicial
space to a point in its realisation.

## Main definitions

* `Supplements.iteratedLoops`: the double loops of a pointed simplicial set, in this form.
* `Supplements.iteratedLoopsAdjunction`: their left adjoint.
* `Supplements.iteratedLoopsIso`: on pointed spaces they are the double loops.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open HigherCat HigherCat.Based
open CobordismProgram (shape diagonalIndex)
open CobordismProgram.Bisimplicial (diag)

noncomputable section

/-- Pointed spaces as pointed simplicial sets. -/
def HigherCat.PointedSpace.toUnder : PointedSpace ⥤ Under (𝟙_ SSet.{0}) where
  obj X := Under.mk (SSet.const X.point : 𝟙_ SSet.{0} ⟶ X.space)
  map f := Under.homMk f.1 ((SSet.const_comp _ _).trans (congrArg SSet.const f.2.1))

namespace Supplements

/-! ### The iterated loops and their left adjoint -/

/-- A multi-index of length three consists of three numbers. -/
def threeNumbers : (Fin 3 → SimplexCategory)ᵒᵖ ≌
    SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ where
  functor := (Pi.eval _ 0).op.prod' ((Pi.eval _ 1).op.prod' (Pi.eval _ 2).op)
  inverse :=
    { obj x := op fun | 0 => x.1.unop | 1 => x.2.1.unop | 2 => x.2.2.unop
      map f := Quiver.Hom.op fun | 0 => f.1.unop | 1 => f.2.1.unop | 2 => f.2.2.unop
      map_id _ := Quiver.Hom.unop_inj (Pi.ext _ fun | 0 => rfl | 1 => rfl | 2 => rfl)
      map_comp _ _ := Quiver.Hom.unop_inj (Pi.ext _ fun | 0 => rfl | 1 => rfl | 2 => rfl) }
  unitIso := NatIso.ofComponents (fun _ => Iso.op (Pi.isoMk fun
      | 0 => Iso.refl _ | 1 => Iso.refl _ | 2 => Iso.refl _)) fun _ =>
    Quiver.Hom.unop_inj (Pi.ext _ fun | 0 => rfl | 1 => rfl | 2 => rfl)
  counitIso := Iso.refl _
  functor_unitIso_comp _ := rfl

/-- The double loops of a pointed simplicial set, formed one direction after the other. -/
def iteratedLoops : Under (𝟙_ SSet.{0}) ⥤ NUpleSimplicialSpace.{0} 3 :=
  doubleBased ⋙ (Functor.whiskeringRight _ _ _).obj
    ((Functor.whiskeringRight _ _ _).obj simplexPowers) ⋙ Functor.uncurry₃ ⋙
      (Functor.whiskeringLeft _ _ _).obj threeNumbers.functor

/-- The realisation of a 3-uple simplicial space with its objects and its arrows in the first
direction collapsed to a point. -/
def iteratedCollapse : NUpleSimplicialSpace.{0} 3 ⥤ Under (𝟙_ SSet.{0}) :=
  (Functor.whiskeringLeft _ _ _).obj threeNumbers.inverse ⋙ Functor.curry₃ ⋙
    (Functor.whiskeringRight _ _ _).obj ((Functor.whiskeringRight _ _ _).obj diag) ⋙ doubleCollapse

/-- The realisation of simplicial spaces is left adjoint to the powers by the simplices. -/
def realisationAdjunction : diag ⊣ simplexPowers :=
  Adjunction.mkOfHomEquiv
    { homEquiv := diagEquiv
      homEquiv_naturality_left_symm := fun f g => (diagEquiv _ _).symm_apply_eq.2
        ((congrArg (f ≫ ·) ((diagEquiv _ _).apply_symm_apply g).symm).trans
          (diagEquiv_comp f _).symm)
      homEquiv_naturality_right := diagEquiv_comp_map }

/-- Collapsing is left adjoint to the iterated loops. -/
def iteratedLoopsAdjunction : iteratedCollapse ⊣ iteratedLoops :=
  threeNumbers.congrLeft.toAdjunction.comp (Functor.currying₃.symm.toAdjunction.comp
    (((realisationAdjunction.whiskerRight _).whiskerRight _).comp doubleAdjunction))

/-! ### Maps to the iterated loops -/

/-- The sources of the cells in the double loops: products of three simplices. -/
abbrev loopsSource : (Fin 3 → SimplexCategory) ⥤ SSet.{0} :=
  yoneda ⋙ (Functor.whiskeringLeft _ _ (Type)).obj (diagonalIndex 3).op

/-- The part of the source where one of the first two directions is constant. -/
abbrev loopsPart : loopedCell ⋙ (Functor.whiskeringLeft _ _ (Type)).obj (diagonalIndex 3).op ⟶
    loopsSource :=
  Functor.whiskerRight loopedCell.ι _

/-- A product with the source of a cell is a product with three simplices. -/
def splitSource (k : Fin 3 → SimplexCategory) (W : SSet.{0}) :
    loopsSource.obj k ⊗ W ≅ (shape (𝟭 SimplexCategory)).obj (k 0) ⊗
      (shape (𝟭 SimplexCategory)).obj (k 1) ⊗ (shape (𝟭 SimplexCategory)).obj (k 2) ⊗ W where
  hom := { app q := ↾fun x => (⟨x.1 0⟩, ⟨x.1 1⟩, ⟨x.1 2⟩, x.2) }
  inv :=
    { app q := ↾fun x => (fun | 0 => x.1.down | 1 => x.2.1.down | 2 => x.2.2.1.down, x.2.2.2)
      naturality q q' f := by
        ext x
        exact Prod.ext (Pi.ext _ fun d => match d with | 0 => rfl | 1 => rfl | 2 => rfl) rfl }
  hom_inv_id := by
    ext q x
    · exact Pi.ext _ fun d : Fin 3 => match d with | 0 => rfl | 1 => rfl | 2 => rfl
    · rfl
  inv_hom_id := rfl

namespace iteratedLoops

variable {X X' : Under (𝟙_ SSet.{0})} {k k' : (Fin 3 → SimplexCategory)ᵒᵖ} {W W' : SSet.{0}}

/-- A map to the iterated loops of a multi-index, as a map out of a product with the source. -/
def eval (g : W ⟶ (iteratedLoops.obj X).obj k) : loopsSource.obj k.unop ⊗ W ⟶ X.right :=
  (splitSource k.unop W).hom ≫ doubleBased.eval (X := X) (k := op (k.unop 0)) (l := op (k.unop 1))
    (uncurry (A := (shape (𝟭 SimplexCategory)).obj (k.unop 2)) g)

theorem eval_comp (f : W' ⟶ W) (g : W ⟶ (iteratedLoops.obj X).obj k) :
    eval (f ≫ g) = _ ◁ f ≫ eval g :=
  congrArg (_ ≫ ·) ((congrArg doubleBased.eval (uncurry_natural_left f g)).trans
    (doubleBased.eval_comp _ _))

theorem eval_injective : Function.Injective (eval : (W ⟶ (iteratedLoops.obj X).obj k) → _) :=
  fun _ _ h =>
    uncurry_injective (doubleBased.eval_injective ((Iso.cancel_iso_hom_left _ _ _).1 h))

theorem eval_comp_app (g : W ⟶ (iteratedLoops.obj X).obj k) (f : X ⟶ X') :
    eval (g ≫ (iteratedLoops.map f).app k) = eval g ≫ f.right :=
  (congrArg (_ ≫ ·) ((congrArg doubleBased.eval (uncurry_natural_right g _)).trans
    (doubleBased.eval_comp_app _ _))).trans (Category.assoc _ _ _).symm

theorem eval_comp_map (g : W ⟶ (iteratedLoops.obj X).obj k) (θ : k ⟶ k') :
    eval (g ≫ (iteratedLoops.obj X).map θ) = loopsSource.map θ.unop ▷ W ≫ eval g := by
  let a := ((doubleBased.obj X).map (θ.unop 0).op).app (op (k.unop 1))
  let b := ((doubleBased.obj X).obj (op (k'.unop 0))).map (θ.unop 1).op
  let s := (shape (𝟭 SimplexCategory)).map (θ.unop 2)
  have e : uncurry (A := (shape (𝟭 SimplexCategory)).obj (k'.unop 2))
      (g ≫ (iteratedLoops.obj X).map θ) =
      s ▷ W ≫ (uncurry (A := (shape (𝟭 SimplexCategory)).obj (k.unop 2)) g ≫ a) ≫ b := by
    refine Eq.trans (b := uncurry ((g ≫ (ihom _).map a ≫ (ihom _).map b) ≫ (pre s).app _)) rfl ?_
    refine (uncurry_pre_app _ _ _).trans (congrArg (_ ≫ ·) ?_)
    exact (congrArg uncurry (Category.assoc _ _ _).symm).trans
      ((uncurry_natural_right _ _).trans (congrArg (· ≫ b) (uncurry_natural_right _ _)))
  refine (congrArg (_ ≫ doubleBased.eval ·) e).trans ?_
  refine (congrArg (_ ≫ ·) ((doubleBased.eval_comp _ _).trans (congrArg (_ ≫ ·)
    ((doubleBased.eval_comp_map _ _).trans (congrArg (_ ≫ ·)
      (doubleBased.eval_comp_map_app _ _)))))).trans ?_
  rfl

/-- The constant maps of simplices are those that factor through the point. -/
theorem exists_vertex_iff {p q : SimplexCategory} (φ : p ⟶ q) :
    (∃ v : ⦋0⦌ ⟶ q, SimplexCategory.isTerminalZero.from p ≫ v = φ) ↔
      ∃ a, ∀ x, φ.toOrderHom x = a := by
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨v.toOrderHom 0, fun x => congrArg v.toOrderHom (Subsingleton.elim (α := Fin 1) _ _)⟩
  · rintro ⟨a, h⟩
    exact ⟨SimplexCategory.const _ _ a, SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun x => (h x).symm))⟩

/-- The maps out of a product with the source of a cell that come from maps to the iterated loops
are those that are the base point where one of the first two directions is constant. -/
theorem exists_eval_eq_iff (f : loopsSource.obj k.unop ⊗ W ⟶ X.right) :
    (∃ g : W ⟶ (iteratedLoops.obj X).obj k, eval g = f) ↔
      loopsPart.app k.unop ▷ W ≫ f = toUnit _ ≫ X.hom := by
  obtain ⟨f, rfl⟩ : ∃ f', (splitSource k.unop W).hom ≫ f' = f :=
    ⟨_, Iso.hom_inv_id_assoc _ _⟩
  have h : (∃ g : W ⟶ (iteratedLoops.obj X).obj k, eval g = (splitSource k.unop W).hom ≫ f) ↔
      ∃ g : _ ⟶ ((doubleBased.obj X).obj (op (k.unop 0))).obj (op (k.unop 1)),
        doubleBased.eval g = f :=
    ⟨fun ⟨g, hg⟩ => ⟨_, (Iso.cancel_iso_hom_left _ _ _).1 hg⟩, fun ⟨g, hg⟩ => ⟨curry g,
      congrArg (_ ≫ ·) ((congrArg doubleBased.eval (uncurry_curry g)).trans hg)⟩⟩
  refine h.trans ((doubleBased.exists_eval_eq_iff f).trans ⟨?_, ?_⟩)
  · rintro ⟨h₀, h₁⟩
    ext q ⟨⟨φ, i, hi, h⟩, w⟩
    obtain ⟨v, hv⟩ := (exists_vertex_iff _).2 h
    match i, hi, v, hv with
    | 0, _, v, hv =>
      refine Eq.trans ?_ (congrArg (fun t => t.app q (v, ⟨φ 1⟩, ⟨φ 2⟩, w)) h₀)
      exact congrArg (fun t => f.app q (⟨t⟩, ⟨φ 1⟩, ⟨φ 2⟩, w)) hv.symm
    | 1, _, v, hv =>
      refine Eq.trans ?_ (congrArg (fun t => t.app q (⟨φ 0⟩, v, ⟨φ 2⟩, w)) h₁)
      exact congrArg (fun t => f.app q (⟨φ 0⟩, ⟨t⟩, ⟨φ 2⟩, w)) hv.symm
  · intro h
    constructor
    · ext q ⟨v, y, z, w⟩
      exact congrArg (fun t => t.app q (⟨fun | 0 => _ | 1 => y.down | 2 => z.down, 0, two_pos,
        (exists_vertex_iff _).1 ⟨v, rfl⟩⟩, w)) h
    · ext q ⟨y, v, z, w⟩
      exact congrArg (fun t => t.app q (⟨fun | 0 => y.down | 1 => _ | 2 => z.down, 1, one_lt_two,
        (exists_vertex_iff _).1 ⟨v, rfl⟩⟩, w)) h

/-! ### The comparison -/

/-- The iterated loops of a pointed space are maps out of the sources of cells. -/
def compare (X : PointedSpace) (k : (Fin 3 → SimplexCategory)ᵒᵖ) :
    (iteratedLoops.obj (PointedSpace.toUnder.obj X)).obj k ⟶ (doubleLoops.obj X).obj k :=
  relativeMaps.lift (eval (𝟙 _)) (((exists_eval_eq_iff _).1 ⟨𝟙 _, rfl⟩).trans
    (SSet.comp_const _ _))

theorem eval_compare (X : PointedSpace) (k : (Fin 3 → SimplexCategory)ᵒᵖ) :
    relativeMaps.eval (compare X k) = eval (𝟙 _) :=
  relativeMaps.eval_lift _ _

theorem eval_comp_compare {X : PointedSpace}
    (g : W ⟶ (iteratedLoops.obj (PointedSpace.toUnder.obj X)).obj k) :
    relativeMaps.eval (g ≫ compare X k) = eval g :=
  (relativeMaps.eval_comp _ _).trans ((congrArg (_ ≫ ·) (eval_compare _ _)).trans
    ((eval_comp g (𝟙 _)).symm.trans (congrArg eval (Category.comp_id g))))

instance (X : PointedSpace) (k : (Fin 3 → SimplexCategory)ᵒᵖ) : IsIso (compare X k) :=
  isIso_of_yoneda_map_bijective _ fun W => by
    refine ⟨fun g g' h => eval_injective ?_, fun g => ?_⟩
    · exact (eval_comp_compare g).symm.trans
        ((congrArg relativeMaps.eval h).trans (eval_comp_compare g'))
    · obtain ⟨g', hg'⟩ := (exists_eval_eq_iff (X := PointedSpace.toUnder.obj X)
        (relativeMaps.eval g)).2 ((relativeMaps.whiskerRight_eval g).trans
          (SSet.comp_const _ _).symm)
      exact ⟨g', relativeMaps.eval_injective ((eval_comp_compare g').trans hg')⟩

theorem map_comp_compare (X : PointedSpace) (θ : k ⟶ k') :
    (iteratedLoops.obj (PointedSpace.toUnder.obj X)).map θ ≫ compare X k' =
      compare X k ≫ (doubleLoops.obj X).map θ := by
  refine relativeMaps.eval_injective ((eval_comp_compare _).trans ?_)
  refine (congrArg eval (Category.id_comp _).symm).trans ((eval_comp_map _ θ).trans ?_)
  refine (congrArg (_ ≫ ·) (eval_compare X k).symm).trans ?_
  exact (relativeMaps.eval_comp_pointedMaps_obj_map loopsPart _ _).symm

theorem map_app_comp_compare {X X' : PointedSpace} (f : X ⟶ X')
    (k : (Fin 3 → SimplexCategory)ᵒᵖ) :
    (iteratedLoops.map (PointedSpace.toUnder.map f)).app k ≫ compare X' k =
      compare X k ≫ (doubleLoops.map f).app k := by
  refine relativeMaps.eval_injective ((eval_comp_compare _).trans ?_)
  refine (congrArg eval (Category.id_comp _).symm).trans ((eval_comp_app _ _).trans ?_)
  refine (congrArg (· ≫ f.1) (eval_compare X k).symm).trans ?_
  exact (relativeMaps.eval_comp_pointedMaps_map_app loopsPart _ _).symm

end iteratedLoops

/-- The double loops of a pointed space can be formed one direction after the other. -/
def iteratedLoopsIso : PointedSpace.toUnder ⋙ iteratedLoops ≅ doubleLoops :=
  NatIso.ofComponents (fun X => NatIso.ofComponents (fun k => asIso (iteratedLoops.compare X k))
    (iteratedLoops.map_comp_compare X)) fun f =>
      NatTrans.ext (funext (iteratedLoops.map_app_comp_compare f))

end Supplements

end
