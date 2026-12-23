/-
Expressions with the morphisms of the target lifted up to scalars.
-/
import Canon.Lemmas.RibbonDiagram.CouponArrows
import Canon.Lemmas.RibbonDiagram.CouponDiagram
import Canon.Lemmas.RibbonDiagram.Eval
import Canon.Lemmas.StandardForms.SkeinBaseChange.Proofs.Inverse.ComparedTarget
import Mathlib.RingTheory.Localization.Integer

/-!
# Lifting expressions and their relations up to scalars

Let `F : C ⥤ V` be a monoidal functor over a ring map `k → L` such that every morphism between
images becomes the image of a morphism after multiplication by a nonzero scalar of `k`. A choice
of such a scalar and morphism for every morphism of `ComparedTarget F` lifts figures and
expressions in elementary graphs to `Compared F` with only the colours of coupons changed. The
value of an expression is multiplied by the product of the scalars of its coupons, so a linear
relation among values lifts to a relation after clearing denominators.

## Main definitions

* `StandardForms.SkeinBaseChange.ScaledLift`: the choice of scalars and morphisms.
* `StandardForms.SkeinBaseChange.ScaledLift.liftFigure`, `liftExpr`, `scalarExpr`: lifted figures
  and expressions, and the product of the scalars of an expression.

## Main results

* `StandardForms.SkeinBaseChange.nonempty_scaledLift`: lifts exist.
* `StandardForms.SkeinBaseChange.ScaledLift.figure_liftExpr`: the figure of a lifted expression.
* `StandardForms.SkeinBaseChange.ScaledLift.map_eval_liftExpr`: its value.
* `StandardForms.SkeinBaseChange.ScaledLift.exists_lift_relation`: relations lift.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonDiagramB LatticeConjectures.Skein

universe v u v' u'

noncomputable section

namespace StandardForms.SkeinBaseChange

variable {C : Type u} [Category.{v} C] {V : Type u'} [Category.{v'} V]
  (k : Type*) [CommRing k] (L : Type*) [CommRing L] [Algebra k L]
  [Preadditive V] [Linear L V] (F : C ⥤ V)

/-- For every morphism between compared objects, a nonzero scalar and a morphism of the source
over the multiple by the scalar. -/
structure ScaledLift where
  /-- The scalar. -/
  scalar : Arrow (ComparedTarget F) → k
  /-- The morphism of the source. -/
  hom : ∀ a : Arrow (ComparedTarget F), Quiver.Hom (V := Compared F) a.left a.right
  /-- The scalar is not zero. -/
  scalar_ne_zero : ∀ a, scalar a ≠ 0
  /-- The morphism lies over the multiple. -/
  map_hom : ∀ a, (toTarget F).map (hom a) = algebraMap k L (scalar a) • a.hom

/-- Lifts exist when the morphisms between images are images up to scalars. -/
theorem nonempty_scaledLift
    (hden : ∀ {X Y : C} (g : F.obj X ⟶ F.obj Y),
      ∃ c : k, c ≠ 0 ∧ ∃ f : X ⟶ Y, algebraMap k L c • g = F.map f) :
    Nonempty (ScaledLift k L F) := by
  choose c hc f hf using fun a : Arrow (ComparedTarget F) =>
    hden (X := a.left.left) (Y := a.right.left) (a.left.iso.hom ≫ a.hom.hom ≫ a.right.iso.inv)
  refine ⟨⟨c, fun a => InducedCategory.homMk (f a), hc, fun a => InducedCategory.hom_ext ?_⟩⟩
  change a.left.iso.inv ≫ F.map (f a) ≫ a.right.iso.hom = algebraMap k L (c a) • a.hom.hom
  rw [← hf a, Linear.smul_comp, Linear.comp_smul]
  simp

variable {k L F} (l : ScaledLift k L F)

namespace ScaledLift

/-- The lifted arrow. -/
def arrow (a : Arrow (ComparedTarget F)) : Arrow (Compared F) :=
  Arrow.mk (l.hom a)

/-- A figure with the morphisms of its coupons lifted. -/
def liftFigure (A : Figure (ComparedTarget F)) : Figure (Compared F) :=
  (A.1, (fun w : (unitSquare → ℝ × ℝ × ℝ) × Arrow (ComparedTarget F) => (w.1, l.arrow w.2)) '' A.2)

/-- Lifting keeps unions of figures. -/
theorem liftFigure_sup (A B : Figure (ComparedTarget F)) :
    l.liftFigure (A ⊔ B) = l.liftFigure A ⊔ l.liftFigure B :=
  Prod.ext rfl (image_union _ A.2 B.2)

/-- Lifting commutes with maps of space. -/
theorem liftFigure_map (h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (A : Figure (ComparedTarget F)) :
    l.liftFigure (A.map h) = (l.liftFigure A).map h :=
  Prod.ext rfl (by simp only [ScaledLift.liftFigure, Figure.map, image_image])

/-- A figure without coupons is its own lift. -/
theorem liftFigure_of_snd_eq_empty {A : Figure (ComparedTarget F)} (h : A.2 = ∅) :
    l.liftFigure A = (A.1, ∅) := by
  rw [ScaledLift.liftFigure, h, image_empty]

variable [MonoidalCategory C] [MonoidalCategory V] [RightRigidCategory C] [RightRigidCategory V]

section Rows

variable [F.Monoidal]

omit [Preadditive V] [Linear L V] in
variable (F) in
/-- A row has the same object for both kinds of morphisms. -/
theorem obj_row : ∀ X : FreeMonoidalCategory (ComparedTarget F × Bool),
    (toTarget F).obj (RibbonDiagramB.obj (C := Compared F) X) =
      RibbonDiagramB.obj (C := ComparedTarget F) X
  | .of (_, true) => rfl
  | .of (_, false) => rfl
  | .unit => rfl
  | .tensor X Y => congrArg₂ (fun a b : ComparedTarget F => a ⊗ b) (obj_row X) (obj_row Y)

omit [Preadditive V] [Linear L V] [RightRigidCategory C] [RightRigidCategory V] in
variable (F) in
/-- A list has the same product for both kinds of morphisms. -/
theorem tensorList_eq : ∀ m : List (ComparedTarget F),
    (toTarget F).obj (tensorList (C := Compared F) m) = tensorList (C := ComparedTarget F) m
  | [] => rfl
  | [_] => rfl
  | a :: b :: m => congrArg (fun x : ComparedTarget F => a ⊗ x) (tensorList_eq (b :: m))

omit [Preadditive V] [Linear L V] in
variable (F) in
/-- A row has the same entries for both kinds of morphisms. -/
theorem endObjs_eq : ∀ X : FreeMonoidalCategory (ComparedTarget F × Bool),
    @Eq (List (ComparedTarget F)) (endObjs (C := Compared F) X)
      (endObjs (C := ComparedTarget F) X)
  | .of (_, true) => rfl
  | .of (_, false) => rfl
  | .unit => rfl
  | .tensor X Y => congrArg₂ (· ++ ·) (endObjs_eq X) (endObjs_eq Y)

omit [Preadditive V] [Linear L V] in
variable (F) in
/-- A row has the same product of entries for both kinds of morphisms. -/
theorem rowProduct_eq (X : FreeMonoidalCategory (ComparedTarget F × Bool)) :
    (toTarget F).obj (tensorList (endObjs (C := Compared F) X)) =
      tensorList (endObjs (C := ComparedTarget F) X) :=
  (tensorList_eq F _).trans (congrArg (tensorList (C := ComparedTarget F)) (endObjs_eq F X))

/-- The colour of a coupon as its square shows it. -/
def couponArrow (X Y : FreeMonoidalCategory (ComparedTarget F × Bool))
    (f : RibbonDiagramB.obj X ⟶ RibbonDiagramB.obj Y) : Arrow (ComparedTarget F) :=
  Arrow.mk ((rowIso X).hom ≫ f ≫ (rowIso Y).inv)

/-- The lifted morphism of a coupon, between the products of the entries of its rows. -/
def liftCoupon (X Y : FreeMonoidalCategory (ComparedTarget F × Bool))
    (f : RibbonDiagramB.obj X ⟶ RibbonDiagramB.obj Y) :
    tensorList (endObjs (C := Compared F) X) ⟶ tensorList (endObjs (C := Compared F) Y) :=
  eqToHom (C := Compared F) (rowProduct_eq F X) ≫ l.hom (couponArrow X Y f) ≫
    eqToHom (C := Compared F) (rowProduct_eq F Y).symm

/-- The lifted morphism of a coupon is the chosen morphism, up to renaming objects. -/
theorem liftCoupon_heq (X Y : FreeMonoidalCategory (ComparedTarget F × Bool))
    (f : RibbonDiagramB.obj X ⟶ RibbonDiagramB.obj Y) :
    l.liftCoupon X Y f ≍ l.hom (couponArrow X Y f) :=
  (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

/-- The lifted morphism of a coupon lies over the multiple, up to renaming objects. -/
theorem map_liftCoupon_heq (X Y : FreeMonoidalCategory (ComparedTarget F × Bool))
    (f : RibbonDiagramB.obj X ⟶ RibbonDiagramB.obj Y) :
    (toTarget F).map (l.liftCoupon X Y f) ≍ algebraMap k L (l.scalar (couponArrow X Y f)) •
      ((rowIso X).hom ≫ f ≫ (rowIso Y).inv) := by
  have key : ∀ {P Q P' Q' : Compared F} {g : P ⟶ Q} {g' : P' ⟶ Q'}, P = P' → Q = Q' → g ≍ g' →
      (toTarget F).map g ≍ (toTarget F).map g' := by
    intro _ _ _ _ _ _ h1 h2 h3
    subst h1 h2 h3
    rfl
  exact (key (rowProduct_eq F X) (rowProduct_eq F Y) (l.liftCoupon_heq X Y f)).trans
    (heq_of_eq (l.map_hom _))

/-- An expression with the morphisms of its coupons lifted. -/
def liftExpr : {X Y : FreeMonoidalCategory (ComparedTarget F × Bool)} →
    RibbonDiagramB (ComparedTarget F) X Y → RibbonDiagramB (Compared F) X Y
  | _, _, .id X => .id (C := Compared F) X
  | _, _, .comp f g => (liftExpr f).comp (liftExpr g)
  | _, _, .tensor f g => (liftExpr f).tensor (liftExpr g)
  | _, _, .struct s => .struct (C := Compared F) s
  | _, _, .crossing X Y => .crossing (C := Compared F) X Y
  | _, _, .crossingInv X Y => .crossingInv (C := Compared F) X Y
  | _, _, .twist X => .twist (C := Compared F) X
  | _, _, .twistInv X => .twistInv (C := Compared F) X
  | _, _, .cup W => .cup (C := Compared F) W
  | _, _, .cap W => .cap (C := Compared F) W
  | _, _, .coupon X Y f => .coupon (C := Compared F) X Y
      ((rowIso (C := Compared F) X).inv ≫ l.liftCoupon X Y f ≫ (rowIso (C := Compared F) Y).hom)

/-- The product of the scalars of the coupons of an expression. -/
def scalarExpr : {X Y : FreeMonoidalCategory (ComparedTarget F × Bool)} →
    RibbonDiagramB (ComparedTarget F) X Y → k
  | _, _, .comp f g => scalarExpr f * scalarExpr g
  | _, _, .tensor f g => scalarExpr f * scalarExpr g
  | _, _, .coupon X Y f => l.scalar (couponArrow X Y f)
  | _, _, .id _ => 1
  | _, _, .struct _ => 1
  | _, _, .crossing _ _ => 1
  | _, _, .crossingInv _ _ => 1
  | _, _, .twist _ => 1
  | _, _, .twistInv _ => 1
  | _, _, .cup _ => 1
  | _, _, .cap _ => 1

/-- The product of the scalars of an expression is not zero. -/
theorem scalarExpr_ne_zero [IsDomain k] {X Y : FreeMonoidalCategory (ComparedTarget F × Bool)}
    (D : RibbonDiagramB (ComparedTarget F) X Y) : l.scalarExpr D ≠ 0 := by
  induction D with
  | comp f g hf hg => exact mul_ne_zero hf hg
  | tensor f g hf hg => exact mul_ne_zero hf hg
  | coupon X Y f => exact l.scalar_ne_zero _
  | _ => exact one_ne_zero

/-- **The figure of a lifted expression is the lifted figure.** -/
theorem figure_liftExpr {X Y : FreeMonoidalCategory (ComparedTarget F × Bool)}
    (D : RibbonDiagramB (ComparedTarget F) X Y) :
    RibbonDiagramB.figure (l.liftExpr D) = l.liftFigure (RibbonDiagramB.figure D) := by
  have hnone : ∀ {X Y : FreeMonoidalCategory (ComparedTarget F × Bool)}
      (D : RibbonDiagramB (ComparedTarget F) X Y),
      (RibbonDiagramB.figure (l.liftExpr D)).arrows = ∅ → (RibbonDiagramB.figure D).arrows = ∅ →
      (RibbonDiagramB.figure (l.liftExpr D)).2 = (l.liftFigure (RibbonDiagramB.figure D)).2 :=
    fun D h h' => by
      rw [image_eq_empty.1 h, ScaledLift.liftFigure, image_eq_empty.1 h', image_empty]
  induction D with
  | id X => exact (l.liftFigure_of_snd_eq_empty (A := (boundary X).cylinder) rfl).symm
  | comp f g hf hg =>
    simp only [ScaledLift.liftExpr, RibbonDiagramB.figure, liftFigure_sup, liftFigure_map, hf, hg]
  | tensor f g hf hg =>
    simp only [ScaledLift.liftExpr, RibbonDiagramB.figure, liftFigure_sup, liftFigure_map]
    rw [← hf, ← hg]
  | @struct X Y s =>
    refine Prod.ext ?_ (hnone (.struct s) (arrows_figure _) (arrows_figure _))
    simp only [ScaledLift.liftExpr, ScaledLift.liftFigure, RibbonDiagramB.figure, Prod.fst_iSup]
    rfl
  | crossing X Y =>
    exact Prod.ext rfl (hnone (.crossing X Y) (arrows_figure _) (arrows_figure _))
  | crossingInv X Y =>
    exact Prod.ext rfl (hnone (.crossingInv X Y) (arrows_figure _) (arrows_figure _))
  | twist X => exact Prod.ext rfl (hnone (.twist X) (arrows_figure _) (arrows_figure _))
  | twistInv X => exact Prod.ext rfl (hnone (.twistInv X) (arrows_figure _) (arrows_figure _))
  | cup W =>
    refine Prod.ext ?_ (hnone (.cup W) (arrows_figure _) (arrows_figure _))
    simp only [ScaledLift.liftExpr, ScaledLift.liftFigure, RibbonDiagramB.figure,
      Boundary.arcsFigure, Prod.fst_iSup]
    rfl
  | cap W =>
    refine Prod.ext ?_ (hnone (.cap W) (arrows_figure _) (arrows_figure _))
    simp only [ScaledLift.liftExpr, ScaledLift.liftFigure, RibbonDiagramB.figure,
      Boundary.arcsFigure, Prod.fst_iSup]
    rfl
  | coupon X Y f =>
    refine Prod.ext ?_ ?_
    · simp only [ScaledLift.liftExpr, ScaledLift.liftFigure, RibbonDiagramB.figure, Prod.fst_sup,
        Prod.fst_iSup]
      rfl
    simp only [ScaledLift.liftExpr, ScaledLift.liftFigure, RibbonDiagramB.figure, Prod.snd_sup,
      iSup_legFigure_snd, sup_eq_union, empty_union, image_singleton]
    refine congrArg (fun a => ({(_, a)} : Set _)) ?_
    refine arrow_mk_eq_of_heq (rowProduct_eq F X) (rowProduct_eq F Y) ?_
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
    exact l.liftCoupon_heq X Y f

omit [Preadditive V] [Linear L V] [RightRigidCategory C] [RightRigidCategory V]
  [MonoidalCategory C] [MonoidalCategory V] [F.Monoidal] in
variable (F) in
/-- Rows are kept by the map to the morphisms of the target. -/
theorem mapRow_toTarget : ∀ X : FreeMonoidalCategory (ComparedTarget F × Bool),
    (mapRow (toTarget F)).obj X = X
  | .of _ => rfl
  | .unit => rfl
  | .tensor X Y => congrArg₂ FreeMonoidalCategory.tensor (mapRow_toTarget X) (mapRow_toTarget Y)

end Rows

section Value

variable [BraidedCategory C] [BraidedCategory V] [MonoidalPreadditive V] [MonoidalLinear L V]

omit [BraidedCategory C] [BraidedCategory V] [RightRigidCategory C] [RightRigidCategory V]
  [MonoidalCategory C] in
/-- The tensor product of multiples. -/
theorem smul_tensorHom_smul {W : Type*} [Category W] [MonoidalCategory W] [Preadditive W]
    [Linear L W] [MonoidalPreadditive W] [MonoidalLinear L W] {P Q P' Q' : W} (a b : L)
    (f : P ⟶ Q) (g : P' ⟶ Q') : a • f ⊗ₘ b • g = (a * b) • (f ⊗ₘ g) := by
  rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def,
    MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
    Linear.comp_smul, smul_smul]

/-- **The value of a lifted expression lies over the product of the scalars times the value.** -/
theorem map_eval_liftExpr [F.Braided] {θ : 𝟭 C ≅ 𝟭 C} {θV : 𝟭 V ≅ 𝟭 V}
    (hF : ∀ X, F.map (θ.hom.app X) = θV.hom.app (F.obj X))
    {X Y : FreeMonoidalCategory (ComparedTarget F × Bool)}
    (D : RibbonDiagramB (ComparedTarget F) X Y) :
    (toTarget F).map (RibbonDiagramB.eval (Compared.twist F θ) (l.liftExpr D)) =
      algebraMap k L (l.scalarExpr D) •
        (eqToHom (obj_row F X) ≫ RibbonDiagramB.eval (ComparedTarget.twist F θV) D ≫
          eqToHom (obj_row F Y).symm :
          (toTarget F).obj (RibbonDiagramB.obj (C := Compared F) X) ⟶
            (toTarget F).obj (RibbonDiagramB.obj (C := Compared F) Y)) := by
  have hT := isRecolouring_toTarget (F := F) hF
  have hob : ∀ X : FreeMonoidalCategory (ComparedTarget F × Bool),
      (toTarget F).obj (RibbonDiagramB.obj (C := Compared F) X) = RibbonDiagramB.obj X :=
    obj_row F
  suffices h : (toTarget F).map (RibbonDiagramB.eval (Compared.twist F θ) (l.liftExpr D)) ≍
      algebraMap k L (l.scalarExpr D) • RibbonDiagramB.eval (ComparedTarget.twist F θV) D by
    rw [← Linear.comp_smul, ← Linear.smul_comp]
    exact (conj_eqToHom_iff_heq' _ _ (hob X) (hob Y).symm).2 h
  have hone : ∀ {P Q P' Q' : ComparedTarget F} {f : P ⟶ Q} {g : P' ⟶ Q'}, f ≍ g →
      P = P' → Q = Q' → f ≍ algebraMap k L (1 : k) • g := by
    intro P Q P' Q' f g h hP hQ
    subst hP hQ h
    rw [map_one, one_smul]
  induction D with
  | id X => exact hone ((heq_of_eq ((toTarget F).map_id _)).trans (id_heq (hob X))) (hob X) (hob X)
  | comp f g hf hg =>
    simp only [ScaledLift.liftExpr, ScaledLift.scalarExpr, RibbonDiagramB.eval_comp]
    rw [(toTarget F).map_comp, map_mul, ← smul_smul, ← Linear.comp_smul, ← Linear.smul_comp]
    exact heq_comp (hob _) (hob _) (hob _) hf hg
  | tensor f g hf hg =>
    refine (hT.map_tensorHom _ _).trans
      ((tensorHom_heq (hob _) (hob _) (hob _) (hob _) hf hg).trans (heq_of_eq ?_))
    rw [smul_tensorHom_smul, ← map_mul]
    rfl
  | @struct X Y s =>
    refine hone ((hT.map_project s).trans ?_) (hob _) (hob _)
    have key : ∀ {X X' Y Y' : FreeMonoidalCategory (ComparedTarget F × Bool)} (s : X ⟶ Y)
        (s' : X' ⟶ Y'), X = X' → Y = Y' → (FreeMonoidalCategory.project signedObj).map s ≍
          (FreeMonoidalCategory.project signedObj).map s' := by
      intro _ _ _ _ s s' h1 h2
      subst h1 h2
      rw [Subsingleton.elim s s']
    exact key _ _ (mapRow_toTarget F X) (mapRow_toTarget F Y)
  | crossing X Y =>
    exact hone ((hT.map_braiding _ _).trans (braiding_heq (hob X) (hob Y)))
      (hob (X.tensor Y)) (hob (Y.tensor X))
  | crossingInv X Y =>
    exact hone (inv_heq ((toTarget F).mapIso (β_ _ _)) (β_ _ _) (hob (X.tensor Y))
      (hob (Y.tensor X)) ((hT.map_braiding _ _).trans (braiding_heq (hob X) (hob Y))))
      (hob (Y.tensor X)) (hob (X.tensor Y))
  | twist X =>
    exact hone ((heq_of_eq (hT.map_twist _)).trans
      (app_heq (ComparedTarget.twist F θV).hom (hob X))) (hob X) (hob X)
  | twistInv X =>
    exact hone (inv_heq ((toTarget F).mapIso ((Compared.twist F θ).app _))
      ((ComparedTarget.twist F θV).app _) (hob X) (hob X)
      ((heq_of_eq (hT.map_twist _)).trans (app_heq (ComparedTarget.twist F θV).hom (hob X))))
      (hob X) (hob X)
  | cup W => exact hone (hT.map_coevaluation W) rfl rfl
  | cap W => exact hone (hT.map_evaluation W) rfl rfl
  | coupon X Y f =>
    change (toTarget F).map ((rowIso (C := Compared F) X).inv ≫ l.liftCoupon X Y f ≫
      (rowIso (C := Compared F) Y).hom) ≍ algebraMap k L (l.scalar (couponArrow X Y f)) • f
    rw [(toTarget F).map_comp, (toTarget F).map_comp]
    have hrow : ∀ Z : FreeMonoidalCategory (ComparedTarget F × Bool),
        (toTarget F).map (rowIso (C := Compared F) Z).hom ≍ (rowIso Z).hom := fun Z => by
      refine (hT.map_rowIso Z).trans ?_
      rw [mapRow_toTarget F Z]
    refine (heq_comp (hob X) (rowProduct_eq F X) (hob Y)
      (inv_heq ((toTarget F).mapIso (rowIso (C := Compared F) X)) (rowIso X) (rowProduct_eq F X)
        (hob X) (hrow X))
      (heq_comp (rowProduct_eq F X) (rowProduct_eq F Y) (hob Y) (l.map_liftCoupon_heq X Y f)
        (hrow Y))).trans (heq_of_eq ?_)
    simp [Linear.smul_comp, Linear.comp_smul]

/-- **A relation among values lifts** after clearing denominators. -/
theorem exists_lift_relation [Preadditive C] [Linear k C] [F.Additive] [F.Faithful] [IsDomain k]
    [IsDomain L] [IsFractionRing k L] [F.Braided]
    (hlin : ∀ {X Y : C} (a : k) (f : X ⟶ Y), F.map (a • f) = algebraMap k L a • F.map f)
    {θ : 𝟭 C ≅ 𝟭 C} {θV : 𝟭 V ≅ 𝟭 V}
    (hF : ∀ X, F.map (θ.hom.app X) = θV.hom.app (F.obj X))
    {X Y : FreeMonoidalCategory (ComparedTarget F × Bool)} {ι : Type*} [Fintype ι] (c : ι → L)
    (D : ι → RibbonDiagramB (ComparedTarget F) X Y)
    (h : ∑ i, c i • RibbonDiagramB.eval (ComparedTarget.twist F θV) (D i) = 0) :
    ∃ N : k, N ≠ 0 ∧ ∃ d : ι → k,
      (∀ i, algebraMap k L (d i * l.scalarExpr (D i)) = algebraMap k L N * c i) ∧
      ∑ i, d i • RibbonDiagramB.eval (Compared.twist F θ) (l.liftExpr (D i)) = 0 := by
  have hinj := IsFractionRing.injective k L
  let s : k := ∏ i, l.scalarExpr (D i)
  have hs : s ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => l.scalarExpr_ne_zero (D i)
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors k) Finset.univ c
  choose n hn using fun i => hb i (Finset.mem_univ i)
  classical
  have e : ∀ i, algebraMap k L (n i * ∏ j ∈ Finset.univ.erase i, l.scalarExpr (D j)) *
      algebraMap k L (l.scalarExpr (D i)) = algebraMap k L (b * s) * c i := fun i => by
    rw [← map_mul, mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ i), map_mul, map_mul, hn,
      Algebra.smul_def, mul_assoc, mul_assoc, mul_comm (c i)]
  refine ⟨b * s, mul_ne_zero (nonZeroDivisors.coe_ne_zero b) hs,
    fun i => n i * ∏ j ∈ Finset.univ.erase i, l.scalarExpr (D j),
    fun i => (map_mul _ _ _).trans (e i), ?_⟩
  have hadd : (toTarget F).Additive :=
    ⟨fun {P Q f g} => InducedCategory.hom_ext (by
      change P.iso.inv ≫ F.map (f.hom + g.hom) ≫ Q.iso.hom = _
      rw [F.map_add, Preadditive.add_comp, Preadditive.comp_add]
      rfl)⟩
  have hsmul : ∀ {P Q : Compared F} (a : k) (f : P ⟶ Q),
      (toTarget F).map (a • f) = algebraMap k L a • (toTarget F).map f := fun {P Q} a f =>
    InducedCategory.hom_ext (by
      change P.iso.inv ≫ F.map (a • f.hom) ≫ Q.iso.hom =
        algebraMap k L a • (P.iso.inv ≫ F.map f.hom ≫ Q.iso.hom)
      rw [hlin, Linear.smul_comp, Linear.comp_smul])
  refine (toTarget F).map_injective ?_
  rw [Functor.map_sum, Functor.map_zero]
  have ht : ∀ i, (toTarget F).map ((n i * ∏ j ∈ Finset.univ.erase i, l.scalarExpr (D j)) •
      RibbonDiagramB.eval (Compared.twist F θ) (l.liftExpr (D i))) =
      algebraMap k L (b * s) • (eqToHom (obj_row F X) ≫
        (c i • RibbonDiagramB.eval (ComparedTarget.twist F θV) (D i)) ≫
          eqToHom (obj_row F Y).symm) := fun i => by
    rw [hsmul, l.map_eval_liftExpr hF, smul_smul, e, ← smul_smul, Linear.smul_comp,
      Linear.comp_smul]
  rw [Finset.sum_congr rfl fun i _ => ht i, ← Finset.smul_sum, ← Preadditive.comp_sum,
    ← Preadditive.sum_comp, h, Limits.zero_comp, Limits.comp_zero, smul_zero]

end Value

end ScaledLift

end StandardForms.SkeinBaseChange

end
