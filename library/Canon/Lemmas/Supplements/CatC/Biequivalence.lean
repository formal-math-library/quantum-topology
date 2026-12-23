import Canon.Lemmas.Supplements.Bicategory.LocalEquivalences
import Canon.Lemmas.Supplements.CatC.Labels
import Canon.Lemmas.FurtherProofs.TVRT.Labels.Line
import Canon.Lemmas.StatementNotions.HomotopyBicategory.EquivalentObjects

/-!
# A presented `Cat_ℂ` has the homotopy 2-category `Cat_ℂ`

A presentation of `Cat_ℂ` asks for labels of the cells of `K⟨1⟩`, compatible with composition up to
natural isomorphism.  The labels are then the values of a biequivalence from the bicategory of
finitely cocomplete linear categories, right exact linear functors and natural transformations to
the homotopy 2-category of `K⟨1⟩`: the comparisons can be chosen coherently, as every category is
that of the right exact linear functors from vector spaces to it.

## Main definitions and results

* `Supplements.CatC.labelPseudofunctor P`: the homomorphism of bicategories.
* `Supplements.CatC.isBiequivalence_labelPseudofunctor`: it is a biequivalence.
-/

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace HigherFusion CobordismLurie
open FurtherProofs.TVRT (evalLine isEquivalence_evalLine)

noncomputable section

namespace Supplements.CatC

section Line

variable (A B : CatCObj)

/-- The underlying functors of right exact linear functors. -/
def underlying : (A ⟶ B) ⥤ (A.carrier ⥤ B.carrier) where
  obj F := F.functor
  map η := η

instance : (underlying A B).Full := ⟨fun η => ⟨η, rfl⟩⟩

instance : (underlying A B).Faithful := ⟨fun h => h⟩

attribute [local instance] isEquivalence_evalLine

/-- Composition with a functor, evaluated at the line, is the functor. -/
def postcomposingEvalIso : underlying A B ⋙ (Functor.whiskeringLeft _ _ _).obj (evalLine A) ≅
    postcomposing catCVect A B ⋙ (Functor.whiskeringRight _ _ _).obj (evalLine B) :=
  NatIso.ofComponents (fun F => NatIso.ofComponents (fun _ => Iso.refl _) fun f =>
      (Category.comp_id (F.functor.map (f.app _))).trans (Category.id_comp _).symm) fun η =>
    NatTrans.ext (funext fun G =>
      (Category.comp_id (η.app (G.functor.obj _))).trans (Category.id_comp _).symm)

instance : (postcomposing catCVect A B).Faithful :=
  have := Functor.Faithful.of_iso (postcomposingEvalIso A B)
  Functor.Faithful.of_comp _ ((Functor.whiskeringRight _ _ _).obj (evalLine B))

instance : (postcomposing catCVect A B).Full :=
  have := Functor.Full.of_iso (postcomposingEvalIso A B)
  Functor.Full.of_comp_faithful _ ((Functor.whiskeringRight _ _ _).obj (evalLine B))

end Line

section Variables

open CategoryTheory.Prod

variable {A B C X Y Z : Type*} [Category* A] [Category* B] [Category* C] [Category* X] [Category* Y]
  [Category* Z] {F : A ⥤ X} {G : B ⥤ Y} {H : C ⥤ Z} {M : X × Y ⥤ Z} {N : A × B ⥤ C}
  (φ : F.prod G ⋙ M ≅ N ⋙ H)

/-- A comparison of functors of two variables is natural in the first. -/
theorem naturality_fst {a a' : A} (η : a ⟶ a') (b : B) {k : N.obj (a, b) ⟶ N.obj (a', b)}
    (hk : N.map (η ×ₘ 𝟙 b) = k) : M.map (F.map η ×ₘ 𝟙 (G.obj b)) ≫ (φ.app (a', b)).hom =
      (φ.app (a, b)).hom ≫ H.map k := by
  subst hk
  have h := φ.hom.naturality (η ×ₘ 𝟙 b)
  simpa using h

/-- A comparison of functors of two variables is natural in the second. -/
theorem naturality_snd (a : A) {b b' : B} (η : b ⟶ b') {k : N.obj (a, b) ⟶ N.obj (a, b')}
    (hk : N.map (𝟙 a ×ₘ η) = k) : M.map (𝟙 (F.obj a) ×ₘ G.map η) ≫ (φ.app (a, b')).hom =
      (φ.app (a, b)).hom ≫ H.map k := by
  subst hk
  have h := φ.hom.naturality (𝟙 a ×ₘ η)
  simpa using h

variable {D : Type*} [Bicategory D] {a b c : D}

/-- Horizontal composition with an identity on the right is whiskering. -/
theorem uncurry_precomposing_map_id {f f' : a ⟶ b} (η : f ⟶ f') (g : b ⟶ c) :
    (Functor.uncurry.obj (precomposing a b c)).map (η ×ₘ 𝟙 g) = η ▷ g :=
  (congrArg (η ▷ g ≫ ·) (whiskerLeft_id f' g)).trans (Category.comp_id _)

/-- Horizontal composition with an identity on the left is whiskering. -/
theorem uncurry_precomposing_id_map (f : a ⟶ b) {g g' : b ⟶ c} (η : g ⟶ g') :
    (Functor.uncurry.obj (precomposing a b c)).map (𝟙 f ×ₘ η) = f ◁ η :=
  (congrArg (· ≫ f ◁ η) (id_whiskerRight f g)).trans (Category.id_comp _)

end Variables

variable {K : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2} (P : CatCPresentation K)

/-- The labels are equivalences on the categories of 1-morphisms and carry composition to
composition. -/
def localEquivalences :
    LocalEquivalences CatCObj (HomotopyBicategory (catCCells K) (isNFoldSegal_cells P)) where
  obj A := ⟨P.obj A⟩
  functor A B := label P A B
  isEquivalence A B := isEquivalence_label P A B
  o := catCVect
  full _ _ := inferInstance
  faithful _ _ := inferInstance
  compIso {A B} F G := (nonempty_compIso P catCVect A B).some.app (F, G)
  whiskerRight_compIso η G := naturality_fst (nonempty_compIso P catCVect _ _).some η G
    (uncurry_precomposing_map_id η G)
  whiskerLeft_compIso F _ _ η := naturality_snd (nonempty_compIso P catCVect _ _).some F η
    (uncurry_precomposing_id_map F η)

/-- The labels, as a homomorphism from the bicategory `Cat_ℂ` to the homotopy 2-category of
`K⟨1⟩`. -/
def labelPseudofunctor :
    CatCObj ⥤ᵖ HomotopyBicategory (catCCells K) (isNFoldSegal_cells P) :=
  (localEquivalences P).toPseudofunctor

/-- Its value at a category is the object that the category labels. -/
theorem labelPseudofunctor_obj (A : CatCObj) : (labelPseudofunctor P).obj A = ⟨P.obj A⟩ :=
  rfl

/-- Its value at a functor is the 1-morphism that the functor labels. -/
theorem arrow_labelPseudofunctor_map {A B : CatCObj} (F : A ⟶ B) :
    ((labelPseudofunctor P).map F).arrow = P.one F :=
  rfl

/-- Its value at a transformation is the class of the 2-morphism that the transformation labels. -/
theorem labelPseudofunctor_map₂ {A B : CatCObj} {F G : A ⟶ B} (η : F ⟶ G) :
    (labelPseudofunctor P).map₂ η = (toHom (isNFoldSegal_cells P) _ _).map (twoClass P η) :=
  rfl

/-- The homotopy 2-category of `K⟨1⟩` is `Cat_ℂ`: the labels are a biequivalence. -/
theorem isBiequivalence_labelPseudofunctor : (labelPseudofunctor P).IsBiequivalence :=
  (localEquivalences P).isBiequivalence_toPseudofunctor fun x => by
    obtain ⟨A, hA⟩ := P.isCatC.obj_essSurj x.obj
    obtain ⟨f, g, ⟨η⟩, ⟨ε⟩⟩ := StatementNotions.HomotopyBicategory.equivalent_of_isEquivalentObj
      (a := (⟨P.obj A⟩ : HomotopyBicategory (catCCells K) (isNFoldSegal_cells P))) (b := x) hA
    exact ⟨A, ⟨Bicategory.Equivalence.mkOfAdjointifyCounit η ε⟩⟩

end Supplements.CatC

end
