/-
The spaces of the pieces of the four generators in linear categories.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Category.Modular
import Canon.Lemmas.ShortProofs.TuraevViro.Generators.LinearTrees

/-!
# The pieces of the generators in linear categories

Through an equivalence of a monoidal category `C` with the category of the object of modular
data, with product and unit comparisons, the spaces of the pieces of the pants, the copants, the
cup and the cap are spaces of morphisms of `C`: the pants and the cup directly, the copants and
the cap by the adjunctions of the biadjoint relations.

## Main definitions

* `ShortProofs.TuraevViroExtended.Pieces.mulPiece`, `comulPiece`, `unitPiece`, `counitPiece`: the
  four identifications.
* `ShortProofs.TuraevViroExtended.Pieces.treePiece`: the same for a sentence into the circle read
  through an isomorphism of its value.
-/

open CategoryTheory Bicategory MonoidalCategory BordismPresentation
open BordismPresentation.CategoryOfModularObject
open CategoryTheory.FinSemisimpleLinCat CategoryTheory.FinSemisimpleLinCat.DeligneSymMonBicat
open scoped CategoryTheory.Prod

universe w v u' u

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

variable {k : Type w} [Field k]

/-- An adjunction of linear functors as a linear equivalence of morphism spaces. -/
def adjunctionHomEquiv {A B : Type*} [Category A] [Category B] [Preadditive A] [Preadditive B]
    [Linear k A] [Linear k B] {F : A ⥤ B} {G : B ⥤ A} [G.Additive] [G.Linear k] (adj : F ⊣ G)
    (X : A) (Y : B) : (F.obj X ⟶ Y) ≃ₗ[k] (X ⟶ G.obj Y) where
  toFun := adj.homEquiv X Y
  invFun := (adj.homEquiv X Y).symm
  left_inv := (adj.homEquiv X Y).left_inv
  right_inv := (adj.homEquiv X Y).right_inv
  map_add' f g := by simp [Adjunction.homEquiv_unit]
  map_smul' a f := by simp [Adjunction.homEquiv_unit]

/-- A linear equivalence of categories as a linear equivalence of morphism spaces. -/
def mapHomEquiv {A B : Type*} [Category A] [Category B] [Preadditive A] [Preadditive B]
    [Linear k A] [Linear k B] (E : A ≌ B) [E.functor.Additive] [E.functor.Linear k] (X Y : A) :
    (X ⟶ Y) ≃ₗ[k] (E.functor.obj X ⟶ E.functor.obj Y) :=
  LinearEquiv.ofBijective (E.functor.mapLinearMap k)
    ⟨E.functor.map_injective, E.functor.map_surjective⟩

variable (V : DeligneSymMonBicat.{w, v, u'} k) (D : ModularObjectData V.toSymMonBicat)
  {C : Type u'} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  (E : C ≌ dataCat V D) [E.functor.Additive] [E.functor.Linear k]
  (μ : ∀ X Y : C, E.functor.obj (X ⊗ Y) ≅
    V.mulObj (dataMul V D) (E.functor.obj X) (E.functor.obj Y))
  {I : Type u} (W : I → C)

/-- The coproduct of the data. -/
abbrev dataComul : dataCat V D ⟶ V.monoidal.tensorObj (dataCat V D) (dataCat V D) := D.comul

/-- The unit of the data. -/
abbrev dataUnit : V.monoidal.tensorUnit.unit ⟶ dataCat V D := D.unit

/-- The counit of the data. -/
abbrev dataCounit : dataCat V D ⟶ V.monoidal.tensorUnit.unit := D.counit

/-- The pieces of the pants as morphisms of `C`. -/
def mulPiece (i j y : I) :
    pieceHom V (fun _ => dataCat V D) (dataHom.{_, _, _, u} D) (dataColour V D E W)
        RibbonGen₁.m (i, j) y ≃ₗ[k] (W y ⟶ W i ⊗ W j) :=
  Linear.homCongr k (C := (dataCat V D).carrier) (Iso.refl (E.functor.obj (W y)))
      (μ (W i) (W j)).symm ≪≫ₗ
    (mapHomEquiv E (W y) (W i ⊗ W j)).symm

/-- A piece of the pants read through the tree is its morphism. -/
theorem map_mulPiece {i j y : I}
    (v : pieceHom V (fun _ => dataCat V D) (dataHom.{_, _, _, u} D) (dataColour V D E W)
      RibbonGen₁.m (i, j) y) :
    E.functor.map (mulPiece V D E μ W i j y v) = v ≫ (mulTree V D E μ W i j).hom :=
  ((mapHomEquiv E (W y) (W i ⊗ W j)).apply_symm_apply _).trans
    ((Linear.homCongr_apply k _ _ _).trans (congrArg (· ≫ _) (Category.id_comp _)))

/-- The pieces of a sentence into the circle, read through an isomorphism of its value with the
image of an object of `C`. -/
def treePiece {a : FreeMonoidalCategory PUnit.{u + 1}}
    {s : BinarySentence RibbonGen₁.{u} a RibbonGen₁.A} {X : WordColour I a} {Z : C}
    (e : dataTarget V D E W s X ≅ E.functor.obj Z) (y : I) :
    pieceHom V (fun _ => dataCat V D) (dataHom.{_, _, _, u} D) (dataColour V D E W) s X y ≃ₗ[k]
      (W y ⟶ Z) :=
  Linear.homCongr k (C := (dataCat V D).carrier) (Iso.refl (E.functor.obj (W y))) e ≪≫ₗ
    (mapHomEquiv E (W y) Z).symm

omit [MonoidalCategory C] in
/-- A piece read through an isomorphism is its morphism. -/
theorem map_treePiece {a : FreeMonoidalCategory PUnit.{u + 1}}
    {s : BinarySentence RibbonGen₁.{u} a RibbonGen₁.A} {X : WordColour I a} {Z : C}
    (e : dataTarget V D E W s X ≅ E.functor.obj Z) {y : I}
    (v : pieceHom V (fun _ => dataCat V D) (dataHom.{_, _, _, u} D) (dataColour V D E W) s X y) :
    E.functor.map (treePiece V D E W e y v) = v ≫ e.hom :=
  ((mapHomEquiv E (W y) Z).apply_symm_apply _).trans
    ((Linear.homCongr_apply k _ _ _).trans (congrArg (· ≫ _) (Category.id_comp _)))

/-- The pieces of the cup as morphisms of `C`. -/
def unitPiece (ι : E.functor.obj (𝟙_ C) ≅
      (dataUnit V D).functor.obj V.unitObj)
    (x : WordColour I (.unit : FreeMonoidalCategory PUnit.{u + 1})) (y : I) :
    pieceHom V (fun _ => dataCat V D) (dataHom.{_, _, _, u} D) (dataColour V D E W)
        RibbonGen₁.u x y ≃ₗ[k] (W y ⟶ 𝟙_ C) :=
  Linear.homCongr k (C := (dataCat V D).carrier) (Iso.refl (E.functor.obj (W y))) ι.symm ≪≫ₗ (mapHomEquiv E (W y) (𝟙_ C)).symm

/-- The pieces of the copants as morphisms of `C`. -/
def comulPiece (hD : D.BiadjointLaw) (i j y : I) :
    pieceHom V (fun _ => dataCat V D) (dataHom.{_, _, _, u} D) (dataColour V D E W)
        RibbonGen₁.Δ y (i, j) ≃ₗ[k] (W i ⊗ W j ⟶ W y) :=
  (adjunctionHomEquiv (adjunctionFunctor (F := dataMul V D) (G := dataComul V D)
      D.eta D.epsilon hD.1.1 hD.1.2)
      (V.box.pure (E.functor.obj (W i)) (E.functor.obj (W j))) (E.functor.obj (W y))).symm ≪≫ₗ
    Linear.homCongr k (C := (dataCat V D).carrier) (μ (W i) (W j)).symm
        (Iso.refl (E.functor.obj (W y))) ≪≫ₗ
      (mapHomEquiv E (W i ⊗ W j) (W y)).symm

/-- The pieces of the cap as morphisms of `C`. -/
def counitPiece (hD : D.BiadjointLaw) (ι : E.functor.obj (𝟙_ C) ≅
      (dataUnit V D).functor.obj V.unitObj)
    (x : WordColour I (.unit : FreeMonoidalCategory PUnit.{u + 1})) (y : I) :
    pieceHom V (fun _ => dataCat V D) (dataHom.{_, _, _, u} D) (dataColour V D E W)
        RibbonGen₁.e y x ≃ₗ[k] (𝟙_ C ⟶ W y) :=
  (adjunctionHomEquiv (adjunctionFunctor (F := dataUnit V D) (G := dataCounit V D)
      D.nu D.mu hD.2.1.1 hD.2.1.2)
      V.unitObj (E.functor.obj (W y))).symm ≪≫ₗ
    Linear.homCongr k (C := (dataCat V D).carrier) ι.symm (Iso.refl (E.functor.obj (W y))) ≪≫ₗ (mapHomEquiv E (𝟙_ C) (W y)).symm

end ShortProofs.TuraevViroExtended.Pieces

end
