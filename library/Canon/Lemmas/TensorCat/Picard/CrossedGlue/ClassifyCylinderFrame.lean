/-
Comparisons carry frames to frames.
-/
import Canon.Lemmas.TensorCat.GradedExtension.CompositeFamily
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.ClassifyUnit

/-!
# Frames compared with frames

In a product of module categories compared with the tensor product, two frames make the third
functor a frame: the product always, and a factor when the other one is sent to the unit by some
object.

* `TensorCat.GradedExtension.CentralStructure.IsFrame.of_comparison`: the product.
* `TensorCat.GradedExtension.CentralStructure.IsFrame.of_comparison_right`: the second factor.
* `TensorCat.GradedExtension.CentralStructure.exists_isFrame_of_isEquivalent`: a frame of a module
  category equivalent to `C`.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w t

namespace GradedExtension

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type t} [Group G]
  {E : GradedExtension C G}

/-- The left lineator of a compared product followed by the passing, seen through the second
factor. -/
private theorem left_comp_move {T : Type*} [Category T] [MonoidalCategory T]
    {X A B Ax Bx Q Qx Q₁ Q₂ : T} (K : Q ≅ A ⊗ B) {K₁ : Q₁ ⟶ Ax ⊗ B} {K₂ : Q₂ ⟶ A ⊗ Bx}
    {R : Q₁ ⟶ Q₂} {dL : Q₁ ⟶ Qx} {lq : Qx ⟶ X ⊗ Q} {la : Ax ⟶ X ⊗ A} {ra : Ax ⟶ A ⊗ X}
    {lb : Bx ⟶ X ⊗ B} {mA : X ⊗ A ⟶ A ⊗ X} {mB : X ⊗ B ⟶ B ⊗ X} {mQ : X ⊗ Q ⟶ Q ⊗ X}
    (ha : ra = la ≫ mA)
    (hn : X ◁ K.hom ≫ (α_ X A B).inv ≫ mA ▷ B ≫ (α_ A X B).hom ≫ A ◁ mB ≫ (α_ A B X).inv =
      mQ ≫ K.hom ▷ X)
    (left : dL ≫ lq ≫ X ◁ K.hom = K₁ ≫ la ▷ B ≫ (α_ X A B).hom)
    (bal : R ≫ K₂ ≫ A ◁ lb = K₁ ≫ ra ▷ B ≫ (α_ A X B).hom) :
    dL ≫ lq ≫ mQ ≫ K.hom ▷ X = R ≫ K₂ ≫ A ◁ (lb ≫ mB) ≫ (α_ A B X).inv := by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, reassoc_of% bal, ← hn,
    reassoc_of% left, ha]
  simp

/-- Whiskering by an object isomorphic to the unit is injective. -/
private theorem eq_of_whiskerLeft {T : Type*} [Category T] [MonoidalCategory T] {A X Y : T}
    (e : A ≅ 𝟙_ T) {f g : X ⟶ Y} (h : A ◁ f = A ◁ g) : f = g := by
  rw [← MonoidalCategory.whiskerLeft_iff, ← cancel_epi (e.hom ▷ X), ← whisker_exchange,
    ← whisker_exchange, h]

variable [BraidedCategory C.carrier]

namespace CentralStructure.IsFrame

variable {κ : E.CentralStructure} {M N P : SemisimpleModuleCat k C}
  {c : FinBimodCat.Composite M.revBimod N.revBimod P.revBimod}
  (hc : @SemisimpleModuleCat.IsModuleComposite k _ C (reverseBraiding C.carrier) _ _ _ c)
  {a : M.revBimod ⟶ E.toBimod} {b : N.revBimod ⟶ E.toBimod} {q : P.revBimod ⟶ E.toBimod}
  (ha : κ.IsFrame a) (K : Comparison c a b q)

include hc ha K

/-- The laws of a comparison with a frame on the first factor, on pure objects. -/
theorem lineators_of_comparison (m : M.revBimod.carrier) (n : N.revBimod.carrier)
    (x : C.carrier) :
    let R := (intoTotal q).map (c.functor.balancing m x n).hom
    let dL := (intoTotal q).map (δₗ (c.functor.functor.flip.obj n) x m)
    let p := (c.functor.functor.obj m).obj n
    dL ≫ rightLineator q p x ≫ (K.iso m n).hom ▷ (E.ι.obj x).obj =
        R ≫ (K.iso m (x ⊙ₗ n)).hom ≫ (intoTotal a).obj m ◁ rightLineator b n x ≫
          (α_ _ _ _).inv ∧
      dL ≫ leftLineator q x p ≫ (κ.move x ((intoTotal q).obj p)).hom ≫
          (K.iso m n).hom ▷ (E.ι.obj x).obj =
        R ≫ (K.iso m (x ⊙ₗ n)).hom ≫
          (intoTotal a).obj m ◁ (leftLineator b x n ≫ (κ.move x ((intoTotal b).obj n)).hom) ≫
            (α_ _ _ _).inv := by
  intro R dL p
  have key : R ≫ (intoTotal q).map (δᵣ (c.functor.functor.obj m) n x) = dL :=
    ((intoTotal q).map_comp _ _).symm.trans
      (congrArg (intoTotal q).map ((Iso.eq_inv_comp (c.functor.balancing m x n)).1 (hc m x n)))
  refine ⟨?_, ?_⟩
  · exact (congrArg (· ≫ _) key.symm).trans
      ((Category.assoc _ _ _).trans (congrArg (R ≫ ·) (K.right m n x)))
  · exact left_comp_move (K.iso m n) (K₁ := (K.iso (m ⊙ᵣ x) n).hom)
      (K₂ := (K.iso m (x ⊙ₗ n)).hom) (la := leftLineator a x m) (ra := rightLineator a m x)
      (lb := leftLineator b x n) (lq := leftLineator q x p)
      (mA := (κ.move x ((intoTotal a).obj m)).hom) (mB := (κ.move x ((intoTotal b).obj n)).hom)
      (mQ := (κ.move x _).hom) (ha m x)
      (by erw [← κ.move_tensor]; exact κ.move_naturality_right x (K.iso m n).hom)
      (K.left x m n) (K.balancing m x n)

/-- The product of frames compared with their tensor product is a frame. -/
theorem of_comparison (hb : κ.IsFrame b) : κ.IsFrame q := by
  intro y x
  obtain ⟨m, n, π, hπ⟩ := c.exists_epi_pure y
  obtain ⟨h₁, h₂⟩ := lineators_of_comparison hc ha K m n x
  have h : rightLineator q ((c.functor.functor.obj m).obj n) x =
      leftLineator q x ((c.functor.functor.obj m).obj n) ≫
        (κ.move x ((intoTotal q).obj ((c.functor.functor.obj m).obj n))).hom := by
    refine (cancel_mono ((K.iso m n).hom ▷ (E.ι.obj x).obj)).1 ?_
    refine (cancel_epi ((intoTotal q).map (δₗ (c.functor.functor.flip.obj n) x m))).1
      (h₁.trans (Eq.trans ?_ (h₂.symm.trans ?_)))
    · exact congrArg (fun t => _ ≫ _ ≫ (intoTotal a).obj m ◁ t ≫ _) (hb n x)
    · exact congrArg (_ ≫ ·) (Category.assoc _ _ _).symm
  obtain ⟨_, -, _⟩ := (P.revBimod.leftAction_bilinear.1 x).comp q.isRightExactLinear
  have : Epi ((intoTotal q).map (x ⊴ₗ π)) :=
    Functor.map_epi ((MonoidalLeftAction.curriedAction C.carrier P.revBimod.carrier).obj x ⋙
      q.toFunctor) π
  have hl := leftLineator_naturality q x π
  have hr := rightLineator_naturality q π x
  change (intoTotal q).map (x ⊴ₗ π) ≫ _ = _ at hr
  refine (cancel_epi ((intoTotal q).map (x ⊴ₗ π))).1 ?_
  refine hr.trans ((congrArg (· ≫ _) h).trans ((Category.assoc _ _ _).trans (Eq.trans ?_
    ((reassoc_of% hl) _).symm)))
  exact congrArg (leftLineator q x _ ≫ ·) (κ.move_naturality_right x ((intoTotal q).map π)).symm

/-- A functor compared with two frames is a frame when the other factor meets the unit. -/
theorem of_comparison_right (hq : κ.IsFrame q) {m : M.revBimod.carrier}
    (e : (intoTotal a).obj m ≅ 𝟙_ E.total.carrier) : κ.IsFrame b := by
  intro n x
  obtain ⟨h₁, h₂⟩ := lineators_of_comparison hc ha K m n x
  have hd := h₁.symm.trans (((congrArg (fun t => _ ≫ t ≫ _) (hq _ x)).trans
    (congrArg (_ ≫ ·) (Category.assoc _ _ _))).trans h₂)
  exact eq_of_whiskerLeft e ((cancel_mono _).1
    ((Iso.cancel_iso_hom_left (K.iso m (x ⊙ₗ n)) _ _).1
      ((Iso.cancel_iso_hom_left ((intoTotal q).mapIso (c.functor.balancing m x n)) _ _).1 hd)))

end CentralStructure.IsFrame

/-- An equation of images after a morphism. -/
private theorem map_comp_eq_of_eq {A B : Type*} [Category A] [Category B] (F : A ⥤ B) {X Y Z Z' : A}
    (f : X ⟶ Y) {g : Y ⟶ Z} {g' : Y ⟶ Z'} {W W' : B} {r : F.obj Z ⟶ W} {l : F.obj Z' ⟶ W'}
    {m : W' ⟶ W} (h : F.map g ≫ r = (F.map g' ≫ l) ≫ m) :
    F.map (f ≫ g) ≫ r = (F.map (f ≫ g') ≫ l) ≫ m := by
  simp only [Functor.map_comp, Category.assoc, h]

variable [IsSemisimple C.carrier]

open SemisimpleModuleCat in
/-- A module category equivalent to `C` has a frame onto the trivial component that meets the
unit. -/
theorem CentralStructure.exists_isFrame_of_isEquivalent (κ : E.CentralStructure)
    {M : SemisimpleModuleCat k C} (h : M.IsEquivalent (self C)) :
    ∃ (U : M.revBimod ⟶ FinBimodCat.regular C) (m : M.revBimod.carrier),
      U.toFunctor.IsEquivalence ∧ κ.IsFrame (U ≫ E.unitMap) ∧
        Nonempty ((intoTotal (U ≫ E.unitMap)).obj m ≅ 𝟙_ E.total.carrier) := by
  obtain ⟨F, -, hF⟩ := h
  let V : M.revBimod ⟶ (self C).revBimod :=
    @moduleFunctor k _ C (reverseBraiding C.carrier) M (self C) F.toFunctor F.leftLinear
      F.isRightExactLinear
  exact ⟨V ≫ revSelfToRegular C, F.toFunctor.objPreimage (𝟙_ C.carrier), hF, fun m b =>
    map_comp_eq_of_eq E.incl (δₗ F.toFunctor b m) (κ.isFrame_unitFrame (F.toFunctor.obj m) b),
    ⟨E.incl.mapIso (F.toFunctor.objObjPreimageIso (𝟙_ C.carrier)) ≪≫
      (Functor.Monoidal.εIso E.incl).symm⟩⟩

end GradedExtension

end TensorCat

end
