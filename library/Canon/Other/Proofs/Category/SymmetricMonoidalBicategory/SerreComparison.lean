import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.CalabiYau
import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Homomorphism
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.SerreLift

/-!
# Serre automorphisms and symmetric monoidal homomorphisms

A symmetric monoidal homomorphism `Z` carries a dual with an adjoint of its evaluation to one of
the image, and the Serre automorphism built there is the image of the Serre automorphism: the
comparison cells of `Z` are pasted piece by piece. Changing to the chosen data of the image gives
the comparison of Serre automorphisms that transports trivialisations along `Z`.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

namespace Canon

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- The inverse of an adjoint equivalence is left adjoint to it. -/
abbrev Equivalence.invAdjunction {a b : C} (e : a ≌ b) : e.inv ⊣ e.hom where
  unit := e.counit.inv
  counit := e.unit.inv
  left_triangle := by
    rw [← rightZigzagIso_inv, e.right_triangle]
    simp
  right_triangle := by
    rw [← leftZigzagIso_inv, e.left_triangle]
    simp

/-- The adjunction of an adjoint equivalence. -/
abbrev Equivalence.homAdjunction {a b : C} (e : a ≌ b) : e.hom ⊣ e.inv :=
  ⟨e.unit.hom, e.counit.hom, e.left_triangle_hom, e.right_triangle_hom⟩

namespace BicatSquare

/-- A square with identity sides as an invertible 2-cell. -/
abbrev isoOfIdSides {a b : C} {u v : a ⟶ b} (s : BicatSquare u v (𝟙 a) (𝟙 b)) : u ≅ v :=
  (ρ_ u).symm ≪≫ s.symm ≪≫ λ_ v

/-- A square over an equivalence whose other side is the image of one gives a square over the
inverses. -/
abbrev mateMap (F : B ⥤ᵖ C) {a' b' : B} {e' : a' ≌ b'} {a b : C} {e : a ≌ b} {f : a ⟶ F.obj a'}
    {g : b ⟶ F.obj b'} (s : BicatSquare e.hom (F.map e'.hom) f g) :
    BicatSquare e.inv (F.map e'.inv) g f :=
  (λ_ _).symm ≪≫ whiskerRightIso e.counit.symm _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso e.inv ((α_ _ _ _).symm ≪≫ whiskerRightIso s.symm _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso f ((F.mapComp _ _).symm ≪≫ F.map₂Iso e'.unit.symm ≪≫ F.mapId _) ≪≫ ρ_ f)

end BicatSquare

variable [SymmetricMonoidalBicategoryData B] [SymmetricMonoidalBicategoryData C]

namespace SymmetricMonoidalHomomorphismData

variable (Z : SymmetricMonoidalHomomorphismData B C)

section

variable {X D : B}

/-- The image of an evaluation, between the comparisons. -/
abbrev imageEv (e : tensorObj X D ⟶ unit) : tensorObj (Z.obj X) (Z.obj D) ⟶ unit :=
  (Z.tensorComparison X D).hom ≫ Z.map e ≫ Z.unitComparison.inv

/-- The image of a coevaluation, between the comparisons. -/
abbrev imageCoev (c : unit ⟶ tensorObj X D) : (unit : C) ⟶ tensorObj (Z.obj X) (Z.obj D) :=
  (Z.unitComparison.hom ≫ Z.map c) ≫ (Z.tensorComparison X D).inv

/-- The image of an evaluation with its square. -/
abbrev imageEvSquare (e : tensorObj X D ⟶ unit) :
    BicatSquare (Z.imageEv e) (Z.map e) (Z.tensorComparison X D).hom Z.unitComparison.hom :=
  (ρ_ _).symm ≪≫ whiskerLeftIso _ Z.unitComparison.counit.symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (α_ _ _ _) _

/-- The image of a coevaluation with its square. -/
abbrev imageCoevSquare (c : unit ⟶ tensorObj X D) :
    BicatSquare (Z.imageCoev c) (Z.map c) Z.unitComparison.hom (Z.tensorComparison X D).hom :=
  (ρ_ _).symm ≪≫ whiskerLeftIso _ (Z.tensorComparison X D).counit.symm ≪≫ (α_ _ _ _).symm

/-- The image of the right unitor, over the comparisons. -/
abbrev rightUnitorSquare (X : B) :
    BicatSquare (rightUnitor (Z.obj X)).hom (Z.map (rightUnitor X).hom) (𝟙 (Z.obj X))
      (tensorHom (𝟙 (Z.obj X)) Z.unitComparison.hom ≫ (Z.tensorComparison X unit).hom) :=
  λ_ _ ≪≫ Z.rightUnitCell X

/-- The image of the left unitor, over the comparisons. -/
abbrev leftUnitorSquare (X : B) :
    BicatSquare (leftUnitor (Z.obj X)).hom (Z.map (leftUnitor X).hom)
      (tensorHom Z.unitComparison.hom (𝟙 (Z.obj X)) ≫ (Z.tensorComparison unit X).hom)
      (𝟙 (Z.obj X)) :=
  α_ _ _ _ ≪≫ Z.leftUnitCell X ≪≫ (ρ_ _).symm

/-- The image of the associator, over the comparisons. -/
abbrev associatorSquare (a b c : B) :
    BicatSquare (associator (Z.obj a) (Z.obj b) (Z.obj c)).hom (Z.map (associator a b c).hom)
      (tensorHom (Z.tensorComparison a b).hom (𝟙 (Z.obj c)) ≫
        (Z.tensorComparison (tensorObj a b) c).hom)
      (tensorHom (𝟙 (Z.obj a)) (Z.tensorComparison b c).hom ≫
        (Z.tensorComparison a (tensorObj b c)).hom) :=
  α_ _ _ _ ≪≫ (Z.associativityCell a b c).symm

/-- The image of a map tensored on the left with `a`, over the comparisons. -/
abbrev tensorLeftSquare (a : B) {b b' : B} {p : b ⟶ b'} {c c' : C} {u : c ⟶ c'}
    {f : c ⟶ Z.obj b} {g : c' ⟶ Z.obj b'} (s : BicatSquare u (Z.map p) f g) :
    BicatSquare (tensorHom (𝟙 (Z.obj a)) u) (Z.map (tensorHom (𝟙 a) p))
      (tensorHom (𝟙 (Z.obj a)) f ≫ (Z.tensorComparison a b).hom)
      (tensorHom (𝟙 (Z.obj a)) g ≫ (Z.tensorComparison a b').hom) :=
  BicatSquare.comp (BicatSquare.tensor (BicatSquare.id (𝟙 (Z.obj a))) s)
    (Z.tensorComparisonNatSecond a p).symm

/-- The image of a map tensored on the right with `a`, over the comparisons. -/
abbrev tensorRightSquare (a : B) {b b' : B} {p : b ⟶ b'} {c c' : C} {u : c ⟶ c'}
    {f : c ⟶ Z.obj b} {g : c' ⟶ Z.obj b'} (s : BicatSquare u (Z.map p) f g) :
    BicatSquare (tensorHom u (𝟙 (Z.obj a))) (Z.map (tensorHom p (𝟙 a)))
      (tensorHom f (𝟙 (Z.obj a)) ≫ (Z.tensorComparison b a).hom)
      (tensorHom g (𝟙 (Z.obj a)) ≫ (Z.tensorComparison b' a).hom) :=
  BicatSquare.comp (BicatSquare.tensor s (BicatSquare.id (𝟙 (Z.obj a))))
    (Z.tensorComparisonNatFirst p a).symm

/-- The image of a composite of five. -/
abbrev mapComp₅ {a b c d e f : B} (g₁ : a ⟶ b) (g₂ : b ⟶ c) (g₃ : c ⟶ d) (g₄ : d ⟶ e)
    (g₅ : e ⟶ f) :
    Z.map (g₁ ≫ g₂ ≫ g₃ ≫ g₄ ≫ g₅) ≅ Z.map g₁ ≫ Z.map g₂ ≫ Z.map g₃ ≫ Z.map g₄ ≫ Z.map g₅ :=
  Z.mapComp g₁ _ ≪≫ whiskerLeftIso _ (Z.mapComp g₂ _ ≪≫ whiskerLeftIso _ (Z.mapComp g₃ _ ≪≫
    whiskerLeftIso _ (Z.mapComp g₄ g₅)))

/-- The first zigzag of the images is the image of the zigzag. -/
abbrev imageZigzagFst (e : tensorObj X D ⟶ unit) (c : unit ⟶ tensorObj D X) :
    zigzagFst (Z.imageEv e) (Z.imageCoev c) ≅ Z.map (zigzagFst e c) :=
  BicatSquare.isoOfIdSides
      (BicatSquare.paste (Z.rightUnitorSquare X) <|
        BicatSquare.paste (Z.tensorLeftSquare X (Z.imageCoevSquare c)) <|
        BicatSquare.paste (BicatSquare.mateMap Z.toPseudofunctor (Z.associatorSquare X D X)) <|
        BicatSquare.paste (Z.tensorRightSquare X (Z.imageEvSquare e)) (Z.leftUnitorSquare X)) ≪≫
    (Z.mapComp₅ _ _ _ _ _).symm

/-- The second zigzag of the images is the image of the zigzag. -/
abbrev imageZigzagSnd (e : tensorObj X D ⟶ unit) (c : unit ⟶ tensorObj D X) :
    zigzagSnd (Z.imageEv e) (Z.imageCoev c) ≅ Z.map (zigzagSnd e c) :=
  BicatSquare.isoOfIdSides
      (BicatSquare.paste (BicatSquare.mateMap Z.toPseudofunctor (Z.leftUnitorSquare D)) <|
        BicatSquare.paste (Z.tensorRightSquare D (Z.imageCoevSquare c)) <|
        BicatSquare.paste (Z.associatorSquare D X D) <|
        BicatSquare.paste (Z.tensorLeftSquare D (Z.imageEvSquare e))
          (BicatSquare.mateMap Z.toPseudofunctor (Z.rightUnitorSquare D))) ≪≫
    (Z.mapComp₅ _ _ _ _ _).symm

end

/-- The image of a dual with a right adjoint of its evaluation: the values of `Z` on the dual,
the evaluation and the coevaluation, composed with the comparisons of `Z`, and the composite of
the adjunctions. -/
def imageSerreData {X : B} (d : SerreData X) : SerreData (Z.obj X) where
  dual := Z.obj d.dual
  ev := Z.imageEv d.ev
  coev := Z.imageCoev d.coev
  zigzag := ⟨Z.imageZigzagFst d.ev d.coev ≪≫ Z.map₂Iso d.zigzag.some ≪≫ Z.mapId X⟩
  zigzag' := ⟨Z.imageZigzagSnd d.ev d.coev ≪≫ Z.map₂Iso d.zigzag'.some ≪≫ Z.mapId d.dual⟩
  evRight := Z.imageCoev d.evRight
  adj := (Equivalence.homAdjunction (Z.tensorComparison X d.dual)).comp
    ((Z.toPseudofunctor.mapAdjunction d.adj).comp (Equivalence.invAdjunction Z.unitComparison))

/-- The Serre automorphism built from the image data is the image of the Serre automorphism: the
pasting of the comparison cells of `Z` along the seven pieces. For other choices of data on the
image it is composed with the Serre square between the two choices.

-/
def imageSerreIso {X : B} (d : SerreData X) :
    serreAutomorphism (Z.imageSerreData d) ≅ Z.map (serreAutomorphism d) :=
  BicatSquare.isoOfIdSides
      (BicatSquare.paste (Z.rightUnitorSquare X) <|
        BicatSquare.paste (Z.tensorLeftSquare X (Z.imageCoevSquare d.evRight)) <|
        BicatSquare.paste (BicatSquare.mateMap Z.toPseudofunctor (Z.associatorSquare X X d.dual)) <|
        BicatSquare.paste (Z.tensorRightSquare d.dual (Z.braidingCell X X)) <|
        BicatSquare.paste (Z.associatorSquare X X d.dual) <|
        BicatSquare.paste (Z.tensorLeftSquare X (Z.imageEvSquare d.ev))
          (BicatSquare.mateMap Z.toPseudofunctor (Z.rightUnitorSquare X))) ≪≫
    (Z.mapComp _ _ ≪≫ whiskerLeftIso _ (Z.mapComp _ _ ≪≫ whiskerLeftIso _
      (Z.mapComp _ _ ≪≫ whiskerLeftIso _ (Z.mapComp _ _ ≪≫ whiskerLeftIso _
        (Z.mapComp _ _ ≪≫ whiskerLeftIso _ (Z.mapComp _ _)))))).symm

end SymmetricMonoidalHomomorphismData

section

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] [SymmetricMonoidalBicategoryData B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C] [SymmetricMonoidalBicategory C]

namespace SymmetricMonoidalHomomorphism

variable (Z : SymmetricMonoidalHomomorphism B C)

/-- A lift of the identity from the chosen data of an image to the image data. -/
noncomputable def changeLift {X : B} (d : SerreData X)
    (h : IsFullyDualizableObject (Z.obj X)) :
    SerreData.EvalLift (𝟙 (Z.obj X)) h.serreData (Z.imageSerreData d) :=
  (h.serreData.exists_lift (Z.imageSerreData d) ⟨𝟙 _, ⟨(λ_ _).symm⟩, ⟨λ_ _⟩⟩).some

/-- The comparison `λ_Z` between the Serre automorphism of the image of `X` and the image of the
Serre automorphism of `X`: change to the image data by the Serre square of a lift of the identity,
then paste the comparison cells of `Z` along the pieces of the Serre automorphism. Every lift of
the identity gives the same cell. -/
noncomputable def serreComparison {X : B} (d : SerreData X)
    (h : IsFullyDualizableObject (Z.obj X)) :
    serreAutomorphism h.serreData ≅ Z.map (serreAutomorphism d) :=
  BicatSquare.isoOfIdSides (serreSquare (Z.changeLift d h)).symm ≪≫ Z.imageSerreIso d

/-- The trivialisation of the Serre automorphism of an image given by a trivialisation of the
Serre automorphism: the comparison `λ_Z` followed by the image. -/
noncomputable def trivialisationImage {X : B} {d : SerreData X}
    (h : IsFullyDualizableObject (Z.obj X)) (t : serreAutomorphism d ≅ 𝟙 X) :
    serreAutomorphism h.serreData ≅ 𝟙 (Z.obj X) :=
  Z.serreComparison d h ≪≫ Z.map₂Iso t ≪≫ Z.mapId X

end SymmetricMonoidalHomomorphism

end

end Canon
