/-
The trees of pants in a linear system of pieces with a braided monoidal category of the circle.
-/
import Canon.CategoryTheory.Bicategory.Linear.PseudomonoidCategory
import Canon.Lemmas.BordismPresentation.Presentation.ModelOfData
import Canon.Lemmas.DelignePseudomonoid.OfBraided
import Canon.Lemmas.ShortProofs.TuraevViro.Generators.CylinderCells
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.LinearSystem

/-!
# Trees of pants in linear categories

Let a braided monoidal category `C` be made the category of the object of modular data by a
linear equivalence `E` with product comparisons `μ`, and colour the letters by the images of
objects of `C`.  Then the values of one pair of pants, of the two trees of two pairs of pants and
of a pair of pants after the exchange of the legs are the images of the tensor products in `C`;
glued pieces go to the composites of their morphisms, and the associator, braiding and twist of
the data act on pieces as those of `C`.

## Main definitions

* `ShortProofs.TuraevViroExtended.Pieces.mulTree`, `leftTree`, `rightTree`, `swapTree`: the
  identifications.

## Main results

* `ShortProofs.TuraevViroExtended.Pieces.glue_comp_leftTree`, `glue_comp_rightTree`,
  `glue_comp_swapTree`: glued pieces.
* `ShortProofs.TuraevViroExtended.Pieces.act_alpha_comp_rightTree`, `act_beta_comp_swapTree`,
  `act_theta`: the three cells.
-/

open CategoryTheory Bicategory MonoidalCategory BordismPresentation
open CategoryTheory.FinSemisimpleLinCat CategoryTheory.FinSemisimpleLinCat.DeligneSymMonBicat
open scoped CategoryTheory.Prod

universe w v u' u

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

variable {k : Type w} [Field k] (V : DeligneSymMonBicat.{w, v, u'} k)
  (D : ModularObjectData V.toSymMonBicat)

/-- The category of the data. -/
abbrev dataCat : FinSemisimpleLinCat.{w, v, u'} k := D.obj

/-- The product of the data. -/
abbrev dataMul : V.monoidal.tensorObj (dataCat V D) (dataCat V D) ⟶ dataCat V D := D.mul

variable {C : Type u'} [Category.{v} C] [MonoidalCategory C] (E : C ≌ dataCat V D)
  (μ : ∀ X Y : C, E.functor.obj (X ⊗ Y) ≅
    V.mulObj (dataMul V D) (E.functor.obj X) (E.functor.obj Y))
  {I : Type u} (W : I → C)

/-- The colours of the letters. -/
abbrev dataColour : ∀ _ : PUnit.{u + 1}, I → dataCat V D := fun _ i => E.functor.obj (W i)

/-- The value of a sentence in the data. -/
abbrev dataMap {a b : FreeMonoidalCategory PUnit.{u + 1}}
    (s : BinarySentence RibbonGen₁.{u} a b) :=
  sentenceMap V (fun _ => dataCat V D) (dataHom.{_, _, _, u} D) s

/-- The value of coloured ends of a sentence in the data. -/
abbrev dataTarget {a b : FreeMonoidalCategory PUnit.{u + 1}}
    (s : BinarySentence RibbonGen₁.{u} a b) (X : WordColour I a) :=
  (dataMap V D s).functor.obj (colourPure V (fun _ => dataCat V D) (dataColour V D E W) a X)

/-- One pair of pants. -/
def mulTree (i j : I) :
    dataTarget V D E W RibbonGen₁.m (i, j) ≅ E.functor.obj (W i ⊗ W j) :=
  (μ (W i) (W j)).symm

/-- The tree with the left pair glued first. -/
def leftTree (i j l : I) :
    dataTarget V D E W (RibbonGen₁.m.comp (RibbonGen₁.m.tensor (RibbonGen₁.one RibbonGen₁.A)))
        ((i, j), l) ≅
      E.functor.obj ((W i ⊗ W j) ⊗ W l) :=
  (dataMul V D).functor.mapIso (V.box.mapPure (dataMul V D) (𝟙 (dataCat V D))
      (V.box.pure (E.functor.obj (W i)) (E.functor.obj (W j))) (E.functor.obj (W l)) ≪≫
    V.pureIso (μ (W i) (W j)).symm (Iso.refl (E.functor.obj (W l)))) ≪≫ (μ (W i ⊗ W j) (W l)).symm

/-- The tree with the right pair glued first. -/
def rightTree (i j l : I) :
    dataTarget V D E W ((RibbonGen₁.m.comp
        ((RibbonGen₁.one RibbonGen₁.A).tensor RibbonGen₁.m)).comp RibbonGen₁.a) ((i, j), l) ≅
      E.functor.obj (W i ⊗ (W j ⊗ W l)) :=
  (dataMul V D).functor.mapIso
      ((V.monoidal.tensorHom (𝟙 (dataCat V D)) (dataMul V D)).functor.mapIso
          (V.assocPure (E.functor.obj (W i)) (E.functor.obj (W j)) (E.functor.obj (W l))) ≪≫
        V.box.mapPure (𝟙 (dataCat V D)) (dataMul V D) (E.functor.obj (W i))
          (V.box.pure (E.functor.obj (W j)) (E.functor.obj (W l))) ≪≫
        V.pureIso (Iso.refl (E.functor.obj (W i))) (μ (W j) (W l)).symm) ≪≫
    (μ (W i) (W j ⊗ W l)).symm

/-- One pair of pants after the exchange of its legs. -/
def swapTree (i j : I) :
    dataTarget V D E W (RibbonGen₁.m.comp RibbonGen₁.σ) (i, j) ≅ E.functor.obj (W j ⊗ W i) :=
  (dataMul V D).functor.mapIso (V.braidPure (E.functor.obj (W i)) (E.functor.obj (W j))) ≪≫
    (μ (W j) (W i)).symm

section Core

variable {A : FinSemisimpleLinCat.{w, v, u'} k} (m : V.monoidal.tensorObj A A ⟶ A)
  {a b c z y P Q : A}

/-- A pair glued on the left, through the comparisons. -/
theorem comp_mapPure_left (f : z ⟶ V.mulObj m a b) (g : y ⟶ V.mulObj m z c)
    (e : V.mulObj m a b ≅ P) (e' : V.mulObj m P c ≅ Q) :
    (g ≫ m.functor.map (V.box.pureHom f (𝟙 c) ≫ (V.box.mapPure m (𝟙 A) (V.box.pure a b) c).inv)) ≫
        (m.functor.mapIso (V.box.mapPure m (𝟙 A) (V.box.pure a b) c ≪≫
          V.pureIso e (Iso.refl c)) ≪≫ e').hom =
      g ≫ V.mulHom m (f ≫ e.hom) (𝟙 c) ≫ e'.hom := by
  have h : (V.box.pureHom f (𝟙 c) ≫ (V.box.mapPure m (𝟙 A) (V.box.pure a b) c).inv) ≫
      ((V.box.mapPure m (𝟙 A) (V.box.pure a b) c).hom ≫ V.box.pureHom e.hom (𝟙 c)) =
      V.box.pureHom (f ≫ e.hom) (𝟙 c) := by
    rw [Category.assoc, Iso.inv_hom_id_assoc]
    exact (V.box.pureHom_comp _ _ _ _).symm.trans
      (congrArg (V.box.pureHom _) (Category.id_comp _))
  have h' := congrArg (fun x => g ≫ m.functor.map x ≫ e'.hom) h
  simp only [Functor.map_comp, Category.assoc] at h'
  simp only [Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp, Category.assoc]
  exact h'

/-- A pair glued on the right, through the comparisons. -/
theorem comp_mapPure_right (f : z ⟶ V.mulObj m b c) (g : y ⟶ V.mulObj m a z)
    (e : V.mulObj m b c ≅ P) (e' : V.mulObj m a P ≅ Q) :
    ((g ≫ m.functor.map (V.box.pureHom (𝟙 a) f ≫
          (V.box.mapPure (𝟙 A) m a (V.box.pure b c)).inv)) ≫
        m.functor.map ((V.monoidal.tensorHom (𝟙 A) m).functor.map (V.assocPure a b c).inv)) ≫
        (m.functor.mapIso ((V.monoidal.tensorHom (𝟙 A) m).functor.mapIso (V.assocPure a b c) ≪≫
          V.box.mapPure (𝟙 A) m a (V.box.pure b c) ≪≫ V.pureIso (Iso.refl a) e) ≪≫ e').hom =
      g ≫ V.mulHom m (𝟙 a) (f ≫ e.hom) ≫ e'.hom := by
  have h : (V.box.pureHom (𝟙 a) f ≫ (V.box.mapPure (𝟙 A) m a (V.box.pure b c)).inv) ≫
      ((V.monoidal.tensorHom (𝟙 A) m).functor.map (V.assocPure a b c).inv ≫
        (V.monoidal.tensorHom (𝟙 A) m).functor.map (V.assocPure a b c).hom ≫
        (V.box.mapPure (𝟙 A) m a (V.box.pure b c)).hom ≫ V.box.pureHom (𝟙 a) e.hom) =
      V.box.pureHom (𝟙 a) (f ≫ e.hom) := by
    rw [← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp,
      Category.assoc, Iso.inv_hom_id_assoc]
    exact (V.box.pureHom_comp _ _ _ _).symm.trans
      (congrArg (fun x => V.box.pureHom x _) (Category.id_comp _))
  have h' := congrArg (fun x => g ≫ m.functor.map x ≫ e'.hom) h
  simp only [Functor.map_comp, Category.assoc] at h'
  simp only [Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp, Category.assoc]
  exact h'

/-- A pair after the exchange of its legs, through the comparisons. -/
theorem comp_braidPure (f : y ⟶ V.mulObj m b a) (e : V.mulObj m b a ≅ P) :
    (f ≫ m.functor.map (V.braidPure a b).inv) ≫
        (m.functor.mapIso (V.braidPure a b) ≪≫ e).hom = f ≫ e.hom := by
  rw [Iso.trans_hom, Functor.mapIso_hom, Category.assoc, ← Functor.map_comp_assoc,
    Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]

/-- The associator through the comparisons. -/
theorem app_assoc_comp (α : V.monoidal.tensorHom m (𝟙 A) ≫ m ≅
      V.monoidal.assocApp A A A ≫ V.monoidal.tensorHom (𝟙 A) m ≫ m)
    {R S : A} (e₁ : V.mulObj m a b ≅ P) (e₂ : V.mulObj m P c ≅ Q) (e₃ : V.mulObj m b c ≅ R)
    (e₄ : V.mulObj m a R ≅ S) (h : Q ⟶ S)
    (he : h ≫ e₄.inv ≫ V.mulHom m (𝟙 a) e₃.inv =
      e₂.inv ≫ V.mulHom m e₁.inv (𝟙 c) ≫ (V.assocObj m α a b c).hom) :
    NatTrans.app α.hom (V.box.pure (V.box.pure a b) c) ≫
        (m.functor.mapIso ((V.monoidal.tensorHom (𝟙 A) m).functor.mapIso (V.assocPure a b c) ≪≫
          V.box.mapPure (𝟙 A) m a (V.box.pure b c) ≪≫ V.pureIso (Iso.refl a) e₃) ≪≫ e₄).hom =
      (m.functor.mapIso (V.box.mapPure m (𝟙 A) (V.box.pure a b) c ≪≫
          V.pureIso e₁ (Iso.refl c)) ≪≫ e₂).hom ≫ h := by
  have hl : V.mulHom m e₁.inv (𝟙 c) = (m.functor.mapIso (V.pureIso e₁ (Iso.refl c))).inv := rfl
  have hr : V.mulHom m (𝟙 a) e₃.inv = (m.functor.mapIso (V.pureIso (Iso.refl a) e₃)).inv := rfl
  rw [hl, hr] at he
  have he' := congrArg (fun x => ((m.functor.mapIso (V.box.mapPure m (𝟙 A) (V.box.pure a b) c)) ≪≫
    m.functor.mapIso (V.pureIso e₁ (Iso.refl c)) ≪≫ e₂).hom ≫ x ≫
      (m.functor.mapIso (V.pureIso (Iso.refl a) e₃) ≪≫ e₄).hom) he
  simp only [assocObj, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.mapIso_inv,
    Category.assoc, Functor.map_comp, Iso.map_inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id, Iso.map_hom_inv_id_assoc, Iso.hom_inv_id_assoc,
    appIso] at he'
  simp only [Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp, Category.assoc]
  exact he'.symm

end Core

variable (hμ : ∀ {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y'),
  E.functor.map (f ⊗ₘ g) ≫ (μ X' Y').hom =
    (μ X Y).hom ≫ V.mulHom (dataMul V D) (E.functor.map f) (E.functor.map g))

include hμ in
/-- Naturality of the comparison, backwards. -/
theorem mulHom_comp_comparison_inv {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    V.mulHom (dataMul V D) (E.functor.map f) (E.functor.map g) ≫ (μ X' Y').inv =
      (μ X Y).inv ≫ E.functor.map (f ⊗ₘ g) := by
  rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, hμ]

include hμ in
/-- Two pieces glued on the left are the composite of their morphisms. -/
theorem glue_comp_leftTree {i j l z y : I}
    (v : pieceHom V (fun _ => dataCat V D) (dataHom.{_, _, _, u} D) (dataColour V D E W)
      RibbonGen₁.m (i, j) z)
    (w : pieceHom V (fun _ => dataCat V D) (dataHom.{_, _, _, u} D) (dataColour V D E W)
      RibbonGen₁.m (z, l) y)
    {v₀ : W z ⟶ W i ⊗ W j} (hv : v ≫ (mulTree V D E μ W i j).hom = E.functor.map v₀)
    {w₀ : W y ⟶ W z ⊗ W l} (hw : w ≫ (mulTree V D E μ W z l).hom = E.functor.map w₀) :
    pieceGlue V (fun _ => dataCat V D) (dataHom D) (dataColour V D E W) RibbonGen₁.m
        (RibbonGen₁.m.tensor (RibbonGen₁.one RibbonGen₁.A)) ((i, j), l) (z, l) y
        (pieceUnion V (fun _ => dataCat V D) (dataHom D) (dataColour V D E W) RibbonGen₁.m
          (RibbonGen₁.one RibbonGen₁.A) (i, j) z l l v (𝟙 _)) w ≫
      (leftTree V D E μ W i j l).hom = E.functor.map (w₀ ≫ (v₀ ⊗ₘ 𝟙 (W l))) := by
  refine ((congrArg (· ≫ _) ((pieceGlue_apply ..).trans (congrArg
    (fun x => w ≫ (dataMul V D).functor.map x) (pieceUnion_apply ..)))).trans
    (comp_mapPure_left V (dataMul V D) v w (μ (W i) (W j)).symm (μ (W i ⊗ W j) (W l)).symm)).trans
      ?_
  refine Eq.trans ?_ (((congrArg (· ≫ E.functor.map (v₀ ⊗ₘ 𝟙 (W l))) hw).trans
    (E.functor.map_comp _ _).symm))
  refine Eq.trans (congrArg (w ≫ ·) ?_) (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (mulHom_comp_comparison_inv V D E μ hμ v₀ (𝟙 (W l)))
  exact congrArg (· ≫ _) (congrArg₂ (V.mulHom (dataMul V D)) hv (E.functor.map_id _).symm)

include hμ in
/-- Two pieces glued on the right are the composite of their morphisms. -/
theorem glue_comp_rightTree {i j l z y : I}
    (v : pieceHom V (fun _ => dataCat V D) (dataHom.{_, _, _, u} D) (dataColour V D E W)
      RibbonGen₁.m (j, l) z)
    (w : pieceHom V (fun _ => dataCat V D) (dataHom.{_, _, _, u} D) (dataColour V D E W)
      RibbonGen₁.m (i, z) y)
    {v₀ : W z ⟶ W j ⊗ W l} (hv : v ≫ (mulTree V D E μ W j l).hom = E.functor.map v₀)
    {w₀ : W y ⟶ W i ⊗ W z} (hw : w ≫ (mulTree V D E μ W i z).hom = E.functor.map w₀) :
    pieceGlue V (fun _ => dataCat V D) (dataHom D) (dataColour V D E W)
        (RibbonGen₁.m.comp ((RibbonGen₁.one RibbonGen₁.A).tensor RibbonGen₁.m)) RibbonGen₁.a
        ((i, j), l) (i, (j, l)) y (symPure V (fun _ => dataCat V D) (dataColour V D E W)
          (.assoc RibbonGen₁.A RibbonGen₁.A RibbonGen₁.A) ((i, j), l)).inv
        (pieceGlue V (fun _ => dataCat V D) (dataHom D) (dataColour V D E W) RibbonGen₁.m
          ((RibbonGen₁.one RibbonGen₁.A).tensor RibbonGen₁.m) (i, (j, l)) (i, z) y
          (pieceUnion V (fun _ => dataCat V D) (dataHom D) (dataColour V D E W)
            (RibbonGen₁.one RibbonGen₁.A) RibbonGen₁.m i i (j, l) z (𝟙 _) v) w) ≫
      (rightTree V D E μ W i j l).hom = E.functor.map (w₀ ≫ (𝟙 (W i) ⊗ₘ v₀)) := by
  refine ((congrArg (· ≫ _) ((pieceGlue_apply ..).trans (congrArg
    (fun x => x ≫ (dataMul V D).functor.map
      ((V.monoidal.tensorHom (𝟙 (dataCat V D)) (dataMul V D)).functor.map
        (V.assocPure (E.functor.obj (W i)) (E.functor.obj (W j)) (E.functor.obj (W l))).inv))
    ((pieceGlue_apply ..).trans (congrArg
      (fun x => w ≫ (dataMul V D).functor.map x) (pieceUnion_apply ..)))))).trans
    (comp_mapPure_right V (dataMul V D) v w (μ (W j) (W l)).symm (μ (W i) (W j ⊗ W l)).symm)).trans
      ?_
  refine Eq.trans ?_ (((congrArg (· ≫ E.functor.map (𝟙 (W i) ⊗ₘ v₀)) hw).trans
    (E.functor.map_comp _ _).symm))
  refine Eq.trans (congrArg (w ≫ ·) ?_) (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (mulHom_comp_comparison_inv V D E μ hμ (𝟙 (W i)) v₀)
  exact congrArg (· ≫ _) (congrArg₂ (V.mulHom (dataMul V D)) (E.functor.map_id _).symm hv)

/-- A piece after the exchange of the legs is its morphism. -/
theorem glue_comp_swapTree {i j y : I}
    (v : pieceHom V (fun _ => dataCat V D) (dataHom.{_, _, _, u} D) (dataColour V D E W)
      RibbonGen₁.m (j, i) y) :
    pieceGlue V (fun _ => dataCat V D) (dataHom D) (dataColour V D E W) RibbonGen₁.m RibbonGen₁.σ
        (i, j) (j, i) y (symPure V (fun _ => dataCat V D) (dataColour V D E W)
          (.braid RibbonGen₁.A RibbonGen₁.A) (i, j)).inv v ≫
      (swapTree V D E μ W i j).hom = v ≫ (mulTree V D E μ W j i).hom := by
  exact (congrArg (· ≫ _) (pieceGlue_apply ..)).trans
    (comp_braidPure V (dataMul V D) v (μ (W j) (W i)).symm)

/-- The associator of the data is that of `C` on pieces. -/
theorem act_alpha_comp_rightTree
    (hα : ∀ X Y Z : C, E.functor.map (α_ X Y Z).hom ≫ (μ X (Y ⊗ Z)).hom ≫
        V.mulHom (dataMul V D) (𝟙 (E.functor.obj X)) (μ Y Z).hom =
      (μ (X ⊗ Y) Z).hom ≫ V.mulHom (dataMul V D) (μ X Y).hom (𝟙 (E.functor.obj Z)) ≫
        (V.assocObj (dataMul V D) D.assoc (E.functor.obj X) (E.functor.obj Y)
          (E.functor.obj Z)).hom)
    {i j l y : I}
    (x : pieceHom V (fun _ => dataCat V D) (dataHom.{_, _, _, u} D) (dataColour V D E W)
      (RibbonGen₁.m.comp (RibbonGen₁.m.tensor (RibbonGen₁.one RibbonGen₁.A))) ((i, j), l) y) :
    pieceCell V (fun _ => dataCat V D) (dataHom D) (dataColour V D E W)
        (V.toSymMonBicat.evalParagraph (fun _ => dataCat V D) (dataHom D)
          (fun c : CylinderCell _ _ => dataHom₂ D c.1)
          (Paragraph.ofGen (G₂ := CylinderCell.{u}) ⟨.alpha, .alpha⟩)) ((i, j), l) y x ≫
      (rightTree V D E μ W i j l).hom =
      x ≫ (leftTree V D E μ W i j l).hom ≫ E.functor.map (α_ (W i) (W j) (W l)).hom := by
  refine ((congrArg (· ≫ _) (pieceCell_apply ..)).trans (Category.assoc _ _ _)).trans
    (congrArg (x ≫ ·) ?_)
  exact app_assoc_comp V (dataMul V D) D.assoc (μ (W i) (W j)).symm (μ (W i ⊗ W j) (W l)).symm
    (μ (W j) (W l)).symm (μ (W i) (W j ⊗ W l)).symm _ (hα (W i) (W j) (W l))

/-- The braiding of the data is that of `C` on pieces. -/
theorem act_beta_comp_swapTree [BraidedCategory C]
    (hβ : ∀ X Y : C, E.functor.map (β_ X Y).hom ≫ (μ Y X).hom =
      (μ X Y).hom ≫ (V.braidObj (dataMul V D) D.braid (E.functor.obj X) (E.functor.obj Y)).hom)
    {i j y : I}
    (x : pieceHom V (fun _ => dataCat V D) (dataHom.{_, _, _, u} D) (dataColour V D E W)
      RibbonGen₁.m (i, j) y) :
    pieceCell V (fun _ => dataCat V D) (dataHom D) (dataColour V D E W)
        (V.toSymMonBicat.evalParagraph (fun _ => dataCat V D) (dataHom D)
          (fun c : CylinderCell _ _ => dataHom₂ D c.1)
          (Paragraph.ofGen (G₂ := CylinderCell.{u}) ⟨.beta, .beta⟩)) (i, j) y x ≫
      (swapTree V D E μ W i j).hom =
      x ≫ (mulTree V D E μ W i j).hom ≫ E.functor.map (β_ (W i) (W j)).hom := by
  refine ((congrArg (· ≫ _) (pieceCell_apply ..)).trans (Category.assoc _ _ _)).trans
    (congrArg (x ≫ ·) ?_)
  refine (cancel_epi (μ (W i) (W j)).hom).1 (Eq.trans ?_ (Iso.hom_inv_id_assoc _ _).symm)
  refine ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm).trans ?_
  exact ((congrArg (· ≫ _) (hβ (W i) (W j)).symm).trans (Category.assoc _ _ _)).trans
    ((congrArg (_ ≫ ·) (Iso.hom_inv_id _)).trans (Category.comp_id _))

omit [MonoidalCategory C] in
/-- The twist of the data is that of `C` on pieces. -/
theorem act_theta (θ : 𝟭 C ≅ 𝟭 C)
    (hθ : ∀ X : C, E.functor.map (θ.hom.app X) =
      (appIso (C := dataCat V D) (D := dataCat V D) D.twist (E.functor.obj X)).hom)
    {i y : I}
    (x : pieceHom V (fun _ => dataCat V D) (dataHom.{_, _, _, u} D) (dataColour V D E W)
      (RibbonGen₁.one RibbonGen₁.A) i y) :
    pieceCell V (fun _ => dataCat V D) (dataHom D) (dataColour V D E W)
        (V.toSymMonBicat.evalParagraph (fun _ => dataCat V D) (dataHom D)
          (fun c : CylinderCell _ _ => dataHom₂ D c.1)
          (Paragraph.ofGen (G₂ := CylinderCell.{u}) ⟨.theta, .theta⟩)) i y x =
      x ≫ E.functor.map (θ.hom.app (W i)) := by
  exact (pieceCell_apply ..).trans (congrArg (x ≫ ·) (hθ (W i)).symm)

end ShortProofs.TuraevViroExtended.Pieces

end
