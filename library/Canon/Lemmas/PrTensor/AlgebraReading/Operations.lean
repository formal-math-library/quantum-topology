import Canon.Lemmas.PrTensor.AlgebraReading.Arrows
import Mathlib.CategoryTheory.Pi.Basic

/-!
# Operations of a diagram of categories

Let `A` be a diagram of categories on the nerve of a category, and let the category of `A` at an
object `c` be equivalent, by the functors of several arrows out of `c`, to the product of some
categories.  Then every further arrow out of `c` gives a functor of several variables, an operation.
The operations are compatible with the functors of `A`.

## Main definitions and results

* `ComparisonTheorems.TCPresentation.CatDiagram.Parts`: several arrows out of an object.
* `ComparisonTheorems.TCPresentation.CatDiagram.Parts.operation`: the operation of a further arrow.
* `ComparisonTheorems.TCPresentation.CatDiagram.Parts.operationIso`: its values at the parts of an object.
* `ComparisonTheorems.TCPresentation.CatDiagram.Parts.operationIso_restrict`: they are compatible with the
  functors of the diagram.
-/

universe v v₁ v₂ v₃ u u₁ u₂ u₃ w

open CategoryTheory

namespace ComparisonTheorems.TCPresentation.CatDiagram

variable {J : Type u} [Category.{v} J] (A : CatDiagram.{max u v, v₁, u₁} (nerve J))

/-- Several arrows `i k : c ⟶ b k` out of an object, and functors from the categories of a diagram
at their targets. -/
structure Parts (c : J) {I : Type w} (C : I → Type u₂) [∀ k, Category.{v₂} (C k)] where
  /-- The target of an arrow. -/
  target (k : I) : J
  /-- The arrow. -/
  part (k : I) : c ⟶ target k
  /-- The functor from the category at the target. -/
  toCat (k : I) : A.value (target k) ⥤ C k

namespace Parts

variable {A} {b c x y : J} {I : Type w} {C : I → Type u₂} [∀ k, Category.{v₂} (C k)]
  {D : Type u₃} [Category.{v₃} D] (S : A.Parts c C)

/-- The functor that sends an object over `x` to its images along several arrows. -/
def images (r : ∀ k, x ⟶ S.target k) : A.value x ⥤ ∀ k, C k :=
  Functor.pi' fun k => A.arrow (r k) ⋙ S.toCat k

/-- The images along composites with an arrow are those of the image along this arrow. -/
noncomputable def imagesComp {h : x ⟶ y} {r : ∀ k, y ⟶ S.target k} {r' : ∀ k, x ⟶ S.target k}
    (hr : ∀ k, h ≫ r k = r' k) : A.arrow h ⋙ S.images r ≅ S.images r' :=
  NatIso.ofComponents (fun p => Pi.isoMk fun k => (S.toCat k).mapIso ((A.arrowComp (hr k)).app p))
    fun f => funext fun k => ((S.toCat k).map_comp _ _).symm.trans
      ((congrArg (S.toCat k).map ((A.arrowComp (hr k)).hom.naturality f)).trans
        ((S.toCat k).map_comp _ _))

/-- Morphisms under a composite of three functors are collected. -/
theorem map_comp_map_comp {V W X Y : Type*} [Category V] [Category W] [Category X] [Category Y]
    (F : V ⥤ W) (G : W ⥤ X) (H : X ⥤ Y) {a b : V} (f : a ⟶ b) {c : W} (g : F.obj b ⟶ c) {d : X}
    (h : G.obj c ⟶ d) :
    (F ⋙ G ⋙ H).map f ≫ H.map (G.map g ≫ h) = H.map (G.map (F.map f ≫ g) ≫ h) := by
  simp

/-- The functors of the parts are an equivalence to the product. -/
class IsSpine : Prop where
  /-- The functor to the product is an equivalence. -/
  isEquivalence : (S.images S.part).IsEquivalence

variable [S.IsSpine]

instance : (S.images S.part).IsEquivalence :=
  IsSpine.isEquivalence

/-- An object is recovered from its parts. -/
noncomputable def recover : S.images S.part ⋙ (S.images S.part).inv ≅ 𝟭 (A.value c) :=
  (S.images S.part).asEquivalence.unitIso.symm

/-- The operation of an arrow out of an object whose category is a product. -/
noncomputable def operation (o : c ⟶ b) (G : A.value b ⥤ D) : (∀ k, C k) ⥤ D :=
  (S.images S.part).inv ⋙ A.arrow o ⋙ G

/-- The value of an operation at the images of an object. -/
noncomputable def operationIso {o : c ⟶ b} (G : A.value b ⥤ D) {h : x ⟶ c}
    {r : ∀ k, x ⟶ S.target k} (hr : ∀ k, h ≫ S.part k = r k) {s : x ⟶ b} (hs : h ≫ o = s) :
    S.images r ⋙ S.operation o G ≅ A.arrow s ⋙ G :=
  Functor.isoWhiskerRight (S.imagesComp hr).symm _ ≪≫
    Functor.isoWhiskerLeft (A.arrow h) (Functor.isoWhiskerRight S.recover (A.arrow o ⋙ G)) ≪≫
      Functor.isoWhiskerRight (A.arrowComp hs) G

/-- The value of an operation at the images of an object, written out. -/
theorem operationIso_hom_app {o : c ⟶ b} (G : A.value b ⥤ D) {h : x ⟶ c}
    {r : ∀ k, x ⟶ S.target k} (hr : ∀ k, h ≫ S.part k = r k) {s : x ⟶ b} (hs : h ≫ o = s)
    (p : A.value x) : (S.operationIso G hr hs).hom.app p =
      G.map ((A.arrow o).map ((S.images S.part).inv.map ((S.imagesComp hr).inv.app p) ≫
        S.recover.hom.app ((A.arrow h).obj p)) ≫ (A.arrowComp hs).hom.app p) := by
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Category.assoc]
  rfl

/-- The values of an operation at the images of an object are compatible with the functors of the
diagram. -/
theorem operationIso_restrict (hA : A.IsCoherent) {o : c ⟶ b} (G : A.value b ⥤ D) {g : y ⟶ x}
    {h : x ⟶ c} {h' : y ⟶ c} (hg : g ≫ h = h') {r : ∀ k, x ⟶ S.target k}
    {r' : ∀ k, y ⟶ S.target k} (hr : ∀ k, h ≫ S.part k = r k) (hr' : ∀ k, h' ≫ S.part k = r' k)
    (hgr : ∀ k, g ≫ r k = r' k) {s : x ⟶ b} {s' : y ⟶ b} (hs : h ≫ o = s) (hs' : h' ≫ o = s')
    (hgs : g ≫ s = s') (p : A.value y) :
    (S.operation o G).map ((S.imagesComp hgr).hom.app p) ≫ (S.operationIso G hr' hs').hom.app p =
      (S.operationIso G hr hs).hom.app ((A.arrow g).obj p) ≫
        G.map ((A.arrowComp hgs).hom.app p) := by
  have e₁ : (S.imagesComp hgr).hom.app p ≫ (S.imagesComp hr').inv.app p =
      (S.imagesComp hr).inv.app ((A.arrow g).obj p) ≫
        (S.images S.part).map ((A.arrowComp hg).hom.app p) := by
    have e : (S.imagesComp hr).hom.app ((A.arrow g).obj p) ≫ (S.imagesComp hgr).hom.app p =
        (S.images S.part).map ((A.arrowComp hg).hom.app p) ≫ (S.imagesComp hr').hom.app p :=
      funext fun k => ((S.toCat k).map_comp _ _).symm.trans ((congrArg (S.toCat k).map
        (hA.arrowComp_assoc hg (hr' k) (hr k) (hgr k) p).symm).trans ((S.toCat k).map_comp _ _))
    rw [← cancel_epi ((S.imagesComp hr).hom.app ((A.arrow g).obj p)), reassoc_of% e,
      Iso.hom_inv_id_app, Iso.hom_inv_id_app_assoc]
    exact Category.comp_id _
  have e₂ := S.recover.hom.naturality ((A.arrowComp hg).hom.app p)
  have e₃ := hA.arrowComp_assoc hg hs' hs hgs p
  have e₄ : (S.images S.part).inv.map ((S.imagesComp hgr).hom.app p) ≫
      (S.images S.part).inv.map ((S.imagesComp hr').inv.app p) ≫
        S.recover.hom.app ((A.arrow h').obj p) =
      ((S.images S.part).inv.map ((S.imagesComp hr).inv.app ((A.arrow g).obj p)) ≫
        S.recover.hom.app ((A.arrow h).obj ((A.arrow g).obj p))) ≫ (A.arrowComp hg).hom.app p := by
    rw [← Functor.map_comp_assoc, e₁, Functor.map_comp, Category.assoc, Category.assoc]
    exact congrArg (_ ≫ ·) e₂
  rw [operationIso_hom_app, operationIso_hom_app]
  refine (map_comp_map_comp _ _ G _ _ _).trans ((congrArg G.map ?_).trans (G.map_comp _ _))
  rw [e₄, Functor.map_comp, Category.assoc, e₃, Category.assoc]

end Parts

end ComparisonTheorems.TCPresentation.CatDiagram
