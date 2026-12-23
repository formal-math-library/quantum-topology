import Canon.HigherFusion.Ribbon.FixedPoint.Proofs.CalculusValues
import Canon.HigherFusion.Ribbon.FixedPoint.Proofs.CellValues
import Canon.Lemmas.HigherFusion.Ribbon.Proofs.BoxDescent
import Canon.Lemmas.HigherFusion.Ribbon.Proofs.SimplexSections
import Canon.Lemmas.Supplements.CobordismAction.EndomorphismFamilies

/-!
# The values of sections on cells

Let a space `X` have a map to the ∞-groupoid `Brd` of graphical calculi that comes from one diagram
on the boxes with a simplex of `X`, and let this diagram have on cells the values of a functor from
the simplices of `X` to rigid braided categories.  Then the calculi of sections have naturally the
same values on cells: both are the sections of a diagram on the boxes with a simplex, over the
simplices to which a simplex of `X` goes.

## Main definitions

* `Supplements.simplicesFrom σ`: the simplices of `X` to which `σ` goes.
* `Supplements.cellSections M`: the sections of a diagram `M` on the boxes with a simplex.
* `Supplements.liftedElements Φ`: the simplices of a space over `Brd`, as simplices of `Brd`.

## Main result

* `Supplements.exists_transformations_cellValues`
-/

open CategoryTheory Simplicial Opposite CartesianMonoidalCategory HigherBord HigherCat HigherFusion
open CobordismLurie

noncomputable section

namespace Supplements

variable {X : SSet.{0}}

/-- The simplices to which a simplex `σ` of `X` goes, with the operators from it. -/
def simplicesFrom (σ : X.Elements) : SSet.{0} where
  obj n := {y : X.obj n × (σ.1 ⟶ n) // X.map y.2 σ.2 = y.1}
  map θ := ↾fun y => ⟨(X.map θ y.1.1, y.1.2 ≫ θ),
    (X.map_comp_apply _ _ _).trans (congrArg (X.map θ) y.2)⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext
    (Prod.ext (X.map_id_apply _ _) (Category.comp_id _))
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext
    (Prod.ext (X.map_comp_apply _ _ _) (Category.assoc _ _ _).symm)

/-- They form a contractible simplicial set, the standard simplex. -/
theorem isWeakEquivalence_toUnit_simplicesFrom (σ : X.Elements) :
    IsWeakEquivalence (toUnit (simplicesFrom σ)) := by
  let e : simplicesFrom σ ≅ operatorSSet σ.1.unop := NatIso.ofComponents fun n =>
    (show (simplicesFrom σ).obj n ≃ (Fin (n.unop.len + 1) →o Fin (σ.1.unop.len + 1)) from
      { toFun y := y.1.2.unop.toOrderHom
        invFun b :=
          let θ : n.unop ⟶ σ.1.unop := SimplexCategory.Hom.mk b
          ⟨(X.map θ.op σ.2, θ.op), rfl⟩
        left_inv y := Subtype.ext (Prod.ext y.2 rfl)
        right_inv _ := rfl }).toIso
  exact (congrArg IsWeakEquivalence (toUnit_unique _ _)).mpr
    ((isWeakEquivalence_of_isIso e.hom).comp (isWeakEquivalence_toUnit_operatorSSet σ.1.unop))

/-- An operator from `σ` to `τ` makes the simplices to which `τ` goes such simplices for `σ`. -/
def simplicesFrom.precomp {σ τ : X.Elements} (g : σ ⟶ τ) : simplicesFrom τ ⟶ simplicesFrom σ where
  app _ := ↾fun y => ⟨(y.1.1, g.1 ≫ y.1.2), (X.map_comp_apply _ _ _).trans
    ((congrArg (X.map y.1.2) g.2).trans y.2)⟩
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext
    (Prod.ext rfl (Category.assoc _ _ _).symm)

variable [ModObj smallRotations X]

/-- The simplices to which `σ` goes, over the parameters of boxes. -/
def simplicesFrom.toBoxes (σ : X.Elements) :
    boxesOver (simplicesFrom σ) ⟶ BoxCell.toPicture.op ⋙ pictureSimplices X where
  app _ := ↾fun y => y.1.1
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun y =>
    ((boxValues (𝟙 X)).naturality_apply f y.1.1).symm

variable (M : (BoxCell.toPicture.op ⋙ pictureSimplices X).Elements ⥤ SSet.{0})

variable {M} in
/-- The values of sections only depend on the operators. -/
theorem descend_apply_congr {σ : X.Elements} {J : BoxCellᵒᵖ} {m : SimplexCategoryᵒᵖ}
    (s : ((descend (CategoryOfElements.map (simplicesFrom.toBoxes σ) ⋙ M)).obj J).obj m)
    {K : BoxCellᵒᵖ} {x : X.obj (boxParam.op.obj K)} {θ θ' : σ.1 ⟶ boxParam.op.obj K} (h h')
    (f : J ⟶ K) (e : θ = θ') : s.1 ⟨K, ⟨(x, θ), h⟩⟩ f = s.1 ⟨K, ⟨(x, θ'), h'⟩⟩ f := by
  subst e
  rfl

/-- The sections of a diagram on boxes with simplices over the simplices to which a simplex goes. -/
def cellSections : X.Elements ⥤ BoxCellᵒᵖ ⥤ SSet.{0} where
  obj σ := descend (CategoryOfElements.map (simplicesFrom.toBoxes σ) ⋙ M)
  map g := descend.pull (Functor.whiskerLeft boxParam.op (simplicesFrom.precomp g))
    (CategoryOfElements.map (simplicesFrom.toBoxes _) ⋙ M)
  map_id _ := NatTrans.ext <| funext fun _ => SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _
    fun s => Subtype.ext <| funext fun _ => funext fun f =>
      descend_apply_congr s _ _ f (Category.id_comp _)
  map_comp _ _ := NatTrans.ext <| funext fun _ => SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _
    fun s => Subtype.ext <| funext fun _ => funext fun f =>
      descend_apply_congr s _ _ f (Category.assoc _ _ _)

variable {M} {T : X.Elements ⥤ NUpleSimplicialSpace.{0} 3}

/-- The operator of an element as an arrow of simplices. -/
def simplicesFrom.arrow {σ : X.Elements} (w : (boxesOver (simplicesFrom σ)).Elements) :
    σ ⟶ ((boxSimplices X).obj ((CategoryOfElements.map (toBoxes σ)).obj w)).1 :=
  ⟨w.2.1.2, w.2.2⟩

/-- The arrows of elements are natural. -/
theorem simplicesFrom.arrow_comp {σ : X.Elements} {w w' : (boxesOver (simplicesFrom σ)).Elements}
    (v : w ⟶ w') : arrow w ≫ ((boxSimplices X).map ((CategoryOfElements.map (toBoxes σ)).map v)).1 =
      arrow w' :=
  Subtype.ext (congrArg (fun y => y.1.2) v.2)

/-- The values of a functor on the simplices of `X` on the boxes with simplices. -/
def toCellSections.value (b : boxSimplices X ⋙ Functor.uncurry.obj T ⟶ M) (σ : X.Elements) :
    CategoryOfElements.π (boxesOver (simplicesFrom σ)) ⋙ BoxCell.toIndex.op ⋙ T.obj σ ⟶
      CategoryOfElements.map (simplicesFrom.toBoxes σ) ⋙ M where
  app w := (T.map (simplicesFrom.arrow w)).app (BoxCell.toIndex.op.obj w.1) ≫
    b.app ((CategoryOfElements.map (simplicesFrom.toBoxes σ)).obj w)
  naturality w w' v := by
    let v' := (CategoryOfElements.map (simplicesFrom.toBoxes σ)).map v
    have h₁ : ((T.map ((boxSimplices X).map v').1).app (BoxCell.toIndex.op.obj w.1) ≫
        (T.obj _).map (BoxCell.toIndex.op.map v.1)) ≫ b.app _ = b.app _ ≫ M.map v' :=
      b.naturality v'
    have h₂ := congrArg (fun t => t.app (BoxCell.toIndex.op.obj w.1))
      ((T.map_comp (simplicesFrom.arrow w) ((boxSimplices X).map v').1).symm.trans
        (congrArg T.map (simplicesFrom.arrow_comp v)))
    have h₃ := (T.map (simplicesFrom.arrow w')).naturality (BoxCell.toIndex.op.map v.1)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ b.app _) h₃).trans ?_)
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg ((T.map (simplicesFrom.arrow w)).app _ ≫ ·) h₁)
    refine (congrArg (fun t => (t ≫ _) ≫ b.app _) h₂.symm).trans ?_
    exact (congrArg (· ≫ b.app _) (Category.assoc _ _ _)).trans (Category.assoc _ _ _)

/-- The values of a functor on the simplices of `X` as sections. -/
def toCellSections (b : boxSimplices X ⋙ Functor.uncurry.obj T ⟶ M) :
    T ⋙ (Functor.whiskeringLeft _ _ _).obj BoxCell.toIndex.op ⟶ cellSections M where
  app σ := descend.lift (toCellSections.value b σ)
  naturality σ τ g := by
    refine NatTrans.ext <| funext fun J => SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _
      fun t => Subtype.ext <| funext fun w => funext fun f => ?_
    let w' := (CategoryOfElements.map (Functor.whiskerLeft boxParam.op
      (simplicesFrom.precomp g))).obj w
    have h₁ : g ≫ simplicesFrom.arrow w = simplicesFrom.arrow w' := rfl
    have h₂ := congrArg (fun e => e.app m t) ((T.map g).naturality (BoxCell.toIndex.op.map f))
    have h₃ := congrArg (fun e => (e.app (BoxCell.toIndex.op.obj w.1)).app m
      (((T.obj σ).map (BoxCell.toIndex.op.map f)).app m t)) (T.map_comp g (simplicesFrom.arrow w))
    exact congrArg ((b.app ((CategoryOfElements.map (simplicesFrom.toBoxes τ)).obj w)).app m)
      ((congrArg (((T.map (simplicesFrom.arrow w)).app _).app m) h₂.symm).trans h₃.symm)

/-- The simplices of a space over `Brd`, as simplices of `Brd`. -/
def liftedElements (Φ : liftSSet.{1} X ⟶ Brd) : X.Elements ⥤ Brd.Elements where
  obj x := ⟨x.1, Φ.app x.1 (ULift.up x.2)⟩
  map {x y} f := ⟨f.1, (NatTrans.naturality_apply Φ f.1 (⟨x.2⟩ : ULift.{1} (X.obj x.1))).symm.trans
    (congrArg (fun z => Φ.app y.1 (ULift.up z)) f.2)⟩

section Sections

/-- The boxes with simplices to which `σ` goes, with the constant framings. -/
def framedBoxes (σ : X.Elements) :
    (boxesOver (simplicesFrom σ)).Elements ⥤ (solidFramings σ.1.unop).Elements where
  obj w := ⟨BoxCell.toPicture.op.obj w.1, (1, w.2.1.2.unop.toOrderHom)⟩
  map {w w'} v := ⟨BoxCell.toPicture.op.map v.1, Prod.ext (ContinuousMap.ext fun s => by
    change (1 : Matrix.rotationGroup 3)⁻¹ * 1 = 1
    rw [inv_one, one_mul]) (congrArg (fun y => y.1.2.unop.toOrderHom) v.2)⟩
  map_id w := Subtype.ext (BoxCell.toPicture.op.map_id w.1)
  map_comp v v' := Subtype.ext (BoxCell.toPicture.op.map_comp v.1 v'.1)

/-- A framed box over a simplex as a box with a simplex. -/
theorem framedBoxes_obj_snd (σ : X.Elements) (w : (boxesOver (simplicesFrom σ)).Elements) :
    (pictureSimplices.ofSimplex (p := σ.1.unop) σ.2).app _ ((framedBoxes σ).obj w).2 = w.2.1.1 :=
  (oneApp_smulApp smallRotations X _).trans w.2.2

/-- Framed boxes over a simplex as boxes with simplices. -/
def framedBoxes.toBoxes (σ : X.Elements) : framedBoxes σ ⋙
      CategoryOfElements.map (pictureSimplices.ofSimplex (p := σ.1.unop) σ.2) ⟶
    CategoryOfElements.map (simplicesFrom.toBoxes σ) ⋙
      Functor.Elements.precomp BoxCell.toPicture.op (pictureSimplices X) where
  app w := ⟨𝟙 _, ((pictureSimplices X).map_id_apply _ _).trans (framedBoxes_obj_snd σ w)⟩
  naturality _ _ _ := Subtype.ext ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- A diagram takes an equality of elements to an equality. -/
theorem map_elements_eqToHom {C D : Type*} [Category* C] [Category* D] {P : C ⥤ Type}
    (K : P.Elements ⥤ D) {c : C} {x y : P.obj c} (h : P.map (𝟙 c) x = y) :
    K.map (X := ⟨c, x⟩) (Y := ⟨c, y⟩) ⟨𝟙 c, h⟩ =
      eqToHom (congrArg (fun z => K.obj ⟨c, z⟩) ((P.map_id_apply c x).symm.trans h)) := by
  obtain rfl : x = y := (P.map_id_apply c x).symm.trans h
  exact K.map_id _

/-- An equality of objects of a category of equivalences is one of diagrams. -/
theorem eqToHom_val {C : Type} [SmallCategory C] {P : (C ⥤ SSet.{0}) → Prop}
    {F G : EquivalenceCategory P} (h : F = G) :
    (eqToHom h).1 = eqToHom (congrArg EquivalenceCategory.diagram h) := by
  subst h
  rfl

variable {Φ : liftSSet.{1} X ⟶ Brd} {H : (pictureSimplices X).Elements ⥤ SSet.{0}}
  (hΦ : ∀ {p : SimplexCategory} (x : X.obj (op p)), (Φ.app (op p) (ULift.up x)).1 =
    CategoryOfElements.map (pictureSimplices.ofSimplex x) ⋙ H)
  (a : Functor.Elements.precomp BoxCell.toPicture.op _ ⋙ H ⟶ M)
  {G : CalculusFamilies ⦋0⦌} {σ τ : X.Elements}

/-- The values on cells of a map from a constant family. -/
def cellsValue (v : (constantCalculi σ.1.unop).obj G ⟶ toFamily ((liftedElements Φ).obj σ)) :
    CategoryOfElements.π (boxesOver (simplicesFrom σ)) ⋙ cells ⋙ G.diagram ⟶
      CategoryOfElements.map (simplicesFrom.toBoxes σ) ⋙ M :=
  Functor.whiskerLeft (framedBoxes σ) (v.1 ≫ eqToHom (hΦ σ.2)) ≫
    Functor.whiskerRight (framedBoxes.toBoxes σ) H ≫
      Functor.whiskerLeft (CategoryOfElements.map (simplicesFrom.toBoxes σ)) a

/-- They are weak equivalences. -/
theorem isWeakEquivalence_cellsValue (ha : ∀ x, IsWeakEquivalence (a.app x))
    (v : (constantCalculi σ.1.unop).obj G ⟶ toFamily ((liftedElements Φ).obj σ)) (w) :
    IsWeakEquivalence ((cellsValue hΦ a v).app w) := by
  have h₁ : IsIso ((eqToHom (hΦ σ.2)).app ((framedBoxes σ).obj w)) := inferInstance
  have h₂ : IsIso (H.map ((framedBoxes.toBoxes σ).app w)) := by
    have := map_elements_eqToHom H ((framedBoxes.toBoxes σ).app w).2
    exact (congrArg (fun f => IsIso f) this).mpr inferInstance
  exact ((v.2 _).comp (@isWeakEquivalence_of_isIso _ _ _ h₁)).comp
    ((@isWeakEquivalence_of_isIso _ _ _ h₂).comp (ha _))

/-- They are natural in the calculus. -/
theorem cellsValue_map {G' : CalculusFamilies ⦋0⦌} (u : G' ⟶ G)
    (v : (constantCalculi σ.1.unop).obj G ⟶ toFamily ((liftedElements Φ).obj σ)) :
    cellsValue hΦ a ((constantCalculi σ.1.unop).map u ≫ v) =
      Functor.whiskerLeft (CategoryOfElements.π (boxesOver (simplicesFrom σ)))
        (Functor.whiskerLeft cells u.1) ≫ cellsValue hΦ a v :=
  rfl

/-- They are natural in the simplex. -/
theorem cellsValue_mapFace (g : σ ⟶ τ)
    (v : (constantCalculi σ.1.unop).obj G ⟶ toFamily ((liftedElements Φ).obj σ)) :
    cellsValue hΦ a (mapFace ((liftedElements Φ).map g) v) =
      Functor.whiskerLeft (CategoryOfElements.map (Functor.whiskerLeft boxParam.op
        (simplicesFrom.precomp g))) (cellsValue hΦ a v) := by
  refine NatTrans.ext <| funext fun w => ?_
  let w' := (CategoryOfElements.map
    (Functor.whiskerLeft boxParam.op (simplicesFrom.precomp g))).obj w
  let f := (liftedElements Φ).map g
  let E {A B : SSet.{0}} (f : A ⟶ B) : Prop := ∃ h, f = eqToHom h
  have hc {A B C : SSet.{0}} {f : A ⟶ B} {g : B ⟶ C} : E f → E g → E (f ≫ g) := by
    rintro ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    exact ⟨rfl, Category.comp_id _⟩
  have hu {A B : SSet.{0}} {f g : A ⟶ B} : E f → E g → f = g :=
    fun ⟨_, h⟩ ⟨_, h'⟩ => h.trans h'.symm
  have h₁ : E ((eqToHom (restrict_toFamily f)).1.app ((framedBoxes τ).obj w)) := by
    rw [eqToHom_val]
    exact ⟨_, eqToHom_app _ _⟩
  have key : (eqToHom (restrict_toFamily f)).1.app ((framedBoxes τ).obj w) ≫
      (eqToHom (hΦ τ.2)).app ((framedBoxes τ).obj w) ≫ H.map ((framedBoxes.toBoxes τ).app w) =
      (eqToHom (hΦ σ.2)).app ((framedBoxes σ).obj w') ≫ H.map ((framedBoxes.toBoxes σ).app w') :=
    hu (hc h₁ (hc ⟨_, eqToHom_app _ _⟩ ⟨_, map_elements_eqToHom H _⟩))
      (hc ⟨_, eqToHom_app _ _⟩ ⟨_, map_elements_eqToHom H _⟩)
  have e₁ {A B C D E F : SSet.{0}} (p : A ⟶ B) (q : B ⟶ C) (r : C ⟶ D) (s : D ⟶ E) (t : E ⟶ F) :
      ((p ≫ q) ≫ r) ≫ s ≫ t = p ≫ (q ≫ r ≫ s) ≫ t := by simp
  have e₂ {A B D E F : SSet.{0}} (p : A ⟶ B) (r : B ⟶ D) (s : D ⟶ E) (t : E ⟶ F) :
      (p ≫ r) ≫ s ≫ t = p ≫ (r ≫ s) ≫ t := by simp
  refine (e₁ (v.1.app ((framedBoxes σ).obj w')) _ _ _ _).trans (Eq.trans ?_ (e₂ _ _ _ _).symm)
  exact congrArg (fun t => v.1.app ((framedBoxes σ).obj w') ≫ t ≫ a.app _) key

/-- The calculi of sections as sections of the diagram on boxes with simplices. -/
def sectionsToCellSections : liftedElements Φ ⋙ simplexSections ⋙ calculusValues ⋙
    EquivalenceCategory.forget _ ⟶ cellSections M where
  app σ := descend.lift
    (cellsValue hΦ a (familySections.value (toFamily ((liftedElements Φ).obj σ))))
  naturality σ τ g := by
    refine (descend.comp_lift _ _).trans ?_
    refine congrArg descend.lift ((cellsValue_map hΦ a (sectionsToFace ((liftedElements Φ).map g))
      _).symm.trans ((congrArg (cellsValue hΦ a) ?_).trans (cellsValue_mapFace hΦ a g _)))
    exact familySections.lift_value _

end Sections

section WeakEquivalences

open Published3 (IsInjectivelyFibrant)

variable (hM : IsInjectivelyFibrant M)
  (hc : ∀ {x y : (BoxCell.toPicture.op ⋙ pictureSimplices X).Elements} (f : x ⟶ y),
    IsIso (BoxCell.toIndex.map f.1.unop) → IsWeakEquivalence (M.map f))

include hM hc in
/-- The sections have the values of the diagram. -/
theorem isWeakEquivalence_descend_lift {σ : X.Elements} {B : BoxCellᵒᵖ ⥤ SSet.{0}}
    {k : CategoryOfElements.π (boxesOver (simplicesFrom σ)) ⋙ B ⟶
      CategoryOfElements.map (simplicesFrom.toBoxes σ) ⋙ M}
    (hk : ∀ w, IsWeakEquivalence (k.app w)) (J : BoxCellᵒᵖ) :
    IsWeakEquivalence ((descend.lift k).app J) := by
  let θ : σ.1 ⟶ boxParam.op.obj J := (SimplexCategory.const (boxParam.obj J.unop) σ.1.unop 0).op
  let w : (boxesOver (simplicesFrom σ)).Elements := ⟨J, ⟨(X.map θ σ.2, θ), rfl⟩⟩
  refine .of_comp_right (isWeakEquivalence_counit_boxesOver
    (isWeakEquivalence_toUnit_simplicesFrom σ)
      (isInjectivelyFibrant_elements (α := simplicesFrom.toBoxes σ) hM) (fun f hf => hc _ hf) w) ?_
  exact (congrArg IsWeakEquivalence (descend.lift_counit k w)).mpr (hk w)

end WeakEquivalences

/-- **The sections have the values on cells**, naturally in the simplex. -/
theorem exists_transformations_cellValues {Φ : liftSSet.{1} X ⟶ Brd}
    {H : (pictureSimplices X).Elements ⥤ SSet.{0}}
    (hΦ : ∀ {p : SimplexCategory} (x : X.obj (op p)), (Φ.app (op p) (ULift.up x)).1 =
      CategoryOfElements.map (pictureSimplices.ofSimplex x) ⋙ H)
    {T : X.Elements ⥤ RigidBraided}
    (hT : AreEquivalent (Functor.Elements.precomp BoxCell.toPicture.op _ ⋙ H)
      (boxSimplices X ⋙ Functor.uncurry.obj (T ⋙ EquivalenceCategory.forget _))) :
    ∃ S : X.Elements ⥤ CellValues, Nonempty (T ⋙ cellValues ⟶ S) ∧
      Nonempty (liftedElements Φ ⋙ simplexSections ⋙ calculusValues ⟶ S) := by
  obtain ⟨N, a, b, hN, ha, hb⟩ := hT
  have hM := isInjectivelyFibrant_cobar hN
  have hu := cobar.isWeakEquivalence_unit_app N
  let a' := a ≫ cobar.unit N
  let b' := b ≫ cobar.unit N
  have ha' (x) : IsWeakEquivalence (a'.app x) := (ha x).comp (hu x)
  have hb' (x) : IsWeakEquivalence (b'.app x) := (hb x).comp (hu x)
  have hc {x y : (BoxCell.toPicture.op ⋙ pictureSimplices X).Elements} (f : x ⟶ y)
      (hf : IsIso (BoxCell.toIndex.map f.1.unop)) : IsWeakEquivalence ((cobar N).map f) := by
    refine .of_comp_left (hb' x) ((congrArg IsWeakEquivalence (b'.naturality f)).mp ?_)
    have : IsIso ((boxSimplices X).map f).2 :=
      inferInstanceAs (IsIso (BoxCell.toIndex.map f.1.unop).op)
    exact (((T.map ((boxSimplices X).map f).1).2 _).comp (isWeakEquivalence_of_isIso
      ((T.obj ((boxSimplices X).obj y).1).diagram.map ((boxSimplices X).map f).2))).comp (hb' y)
  have hT (σ : X.Elements) (J) : IsWeakEquivalence (((toCellSections b').app σ).app J) :=
    isWeakEquivalence_descend_lift hM hc (fun w => ((T.map (simplicesFrom.arrow w)).2 _).comp
      (hb' ((CategoryOfElements.map (simplicesFrom.toBoxes σ)).obj w))) J
  have hS (σ : X.Elements) (J) : IsWeakEquivalence (((sectionsToCellSections hΦ a').app σ).app J) :=
    isWeakEquivalence_descend_lift hM hc (isWeakEquivalence_cellsValue hΦ a' ha' _) J
  have kS (σ : X.Elements) (J) : SSet.KanComplex (((cellSections (cobar N)).obj σ).obj J) :=
    kanComplex_of_isInjectivelyFibrant (isInjectivelyFibrant_descend
      (isInjectivelyFibrant_elements (α := simplicesFrom.toBoxes σ) hM)) J
  have hg {σ τ : X.Elements} (g : σ ⟶ τ) (J) :
      IsWeakEquivalence (((cellSections (cobar N)).map g).app J) := by
    have h := congrArg (fun t => t.app J) ((toCellSections b').naturality g)
    exact .of_comp_left (hT σ J) ((congrArg (fun t => IsWeakEquivalence t) h).mp
      (((T.map g).2 _).comp (hT τ J)))
  have hC (σ : X.Elements) : AreEquivalent ((cellSections (cobar N)).obj σ)
      (BoxCell.toIndex.op ⋙ (T.obj σ).diagram) :=
    (AreEquivalent.of_isWeakEquivalence (kS σ) ((toCellSections b').app σ) (hT σ)).symm
  let S : X.Elements ⥤ CellValues := EquivalenceCategory.lift (cellSections (cobar N))
    (fun σ => ⟨kS σ, T.obj σ, hC σ⟩) hg
  exact ⟨S, ⟨{ app σ := ⟨(toCellSections b').app σ, hT σ⟩
               naturality _ _ g := Subtype.ext ((toCellSections b').naturality g) }⟩,
    ⟨{ app σ := ⟨(sectionsToCellSections hΦ a').app σ, hS σ⟩
       naturality _ _ g := Subtype.ext ((sectionsToCellSections hΦ a').naturality g) }⟩⟩

end Supplements

end
