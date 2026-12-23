import Canon.Other.Proofs.Category.SemisimpleLinearCategory.TensorFunctor
import Canon.Other.Proofs.Lemmas.Category.Semisimple.PairExtension
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Associator, unitors and braiding of the tensor product of semisimple linear categories

The associator moves the brackets of `(X ⊠ Y) ⊠ Z`, the unitors remove or add the line and the
braiding exchanges the factors; each is an adjoint equivalence of linear categories.
-/

universe u

noncomputable section

namespace Canon.SemisimpleLinearCategory

open CategoryTheory Bicategory

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A B C : SemisimpleLinearCategory.{u, u, u + 1} k}

/-- The braiding: the linear functor sending `X ⊠ Y` to `Y ⊠ X`.

It is chosen by the universal property, hence unique up to a unique isomorphism compatible with
`braidingPairIso`. -/
def braiding (A B : SemisimpleLinearCategory.{u, u, u + 1} k) : tensor A B ⟶ tensor B A :=
  (exists_swapExtension A B).choose

/-- The braiding on `X ⊠ Y`, naturally in the two objects. -/
def braidingPairIso (A B : SemisimpleLinearCategory.{u, u, u + 1} k) :
    Functor.uncurry.obj (boxTimes A B) ⋙ (braiding A B).functor ≅
      CategoryTheory.Prod.swap A.carrier B.carrier ⋙ Functor.uncurry.obj (boxTimes B A) :=
  (exists_swapExtension A B).choose_spec.some

/-- The braiding is labelled by exchanging the labels. -/
instance Labelled.braiding (P : Presentation A) (Q : Presentation B) :
    Labelled (SemisimpleLinearCategory.braiding A B) (P.tensor Q) (Q.tensor P) where
  map := CategoryTheory.Prod.swap P.Label Q.Label
  iso := Functor.isoWhiskerLeft (P.functor.prod Q.functor) (braidingPairIso A B)

/-- The associator: the linear functor sending `(X ⊠ Y) ⊠ Z` to `X ⊠ (Y ⊠ Z)`.

It is chosen by the universal property, hence unique up to a unique isomorphism compatible with
`associatorTripleIso`. -/
def associatorHom (A B C : SemisimpleLinearCategory.{u, u, u + 1} k) :
    tensor (tensor A B) C ⟶ tensor A (tensor B C) :=
  (exists_reassocExtension A B C).choose

/-- The associator on `(X ⊠ Y) ⊠ Z`, naturally in the three objects. -/
def associatorTripleIso (A B C : SemisimpleLinearCategory.{u, u, u + 1} k) :
    (((Presentation.self A).tensor (.self B)).tensor (.self C)).functor ⋙
        (associatorHom A B C).functor ≅
      CategoryTheory.prod.associator A.carrier B.carrier C.carrier ⋙
        ((Presentation.self A).tensor ((Presentation.self B).tensor (.self C))).functor :=
  (exists_reassocExtension A B C).choose_spec.some

/-- The associator is labelled by moving the brackets. -/
instance Labelled.associatorHom (P : Presentation A) (Q : Presentation B) (R : Presentation C) :
    Labelled (SemisimpleLinearCategory.associatorHom A B C) ((P.tensor Q).tensor R)
      (P.tensor (Q.tensor R)) where
  map := CategoryTheory.prod.associator P.Label Q.Label R.Label
  iso := Functor.isoWhiskerLeft ((P.functor.prod Q.functor).prod R.functor)
    (associatorTripleIso A B C)

/-- The inverse associator, a composite of associators and braidings. -/
abbrev associatorInv (A B C : SemisimpleLinearCategory.{u, u, u + 1} k) :
    tensor A (tensor B C) ⟶ tensor (tensor A B) C :=
  braiding A (tensor B C) ≫ associatorHom B C A ≫ braiding B (tensor C A) ≫
    associatorHom C A B ≫ braiding C (tensor A B)

/-- The unit of the associator, the identity on `(X ⊠ Y) ⊠ Z` up to the defining isomorphisms. -/
def associatorUnit (A B C : SemisimpleLinearCategory.{u, u, u + 1} k) :
    𝟙 (tensor (tensor A B) C) ≅ associatorHom A B C ≫ associatorInv A B C :=
  coherentIso _ _ (((Presentation.self A).tensor (.self B)).tensor (.self C)) (id rfl)

/-- The counit of the associator, the identity on `X ⊠ (Y ⊠ Z)` up to the defining isomorphisms. -/
def associatorCounit (A B C : SemisimpleLinearCategory.{u, u, u + 1} k) :
    associatorInv A B C ≫ associatorHom A B C ≅ 𝟙 (tensor A (tensor B C)) :=
  coherentIso _ _ ((Presentation.self A).tensor ((Presentation.self B).tensor (.self C))) (id rfl)

/-- The associator as an adjoint equivalence: it sends `(X ⊠ Y) ⊠ Z` to `X ⊠ (Y ⊠ Z)`.


-/
def associatorEquivalence (A B C : SemisimpleLinearCategory.{u, u, u + 1} k) :
    Bicategory.Equivalence (tensor (tensor A B) C) (tensor A (tensor B C)) where
  hom := associatorHom A B C
  inv := associatorInv A B C
  unit := associatorUnit A B C
  counit := associatorCounit A B C
  left_triangle := by
    unfold associatorUnit associatorCounit
    exact LabelCoherent.leftZigzagIso_eq _ _
      (((Presentation.self A).tensor (.self B)).tensor (.self C))

/-- The left unitor: the linear functor sending `V ⊠ X` to `X` for the line `V`.

It is chosen by the universal property, hence unique up to a unique isomorphism compatible with
`leftUnitorLineIso`. -/
def leftUnitorHom (A : SemisimpleLinearCategory.{u, u, u + 1} k) : tensor (vect k) A ⟶ A :=
  (exists_projectionExtension A).choose

/-- The left unitor on the line and an object, naturally in the object. -/
def leftUnitorLineIso (A : SemisimpleLinearCategory.{u, u, u + 1} k) :
    ((Presentation.line k).tensor (.self A)).functor ⋙ (leftUnitorHom A).functor ≅
      CategoryTheory.Prod.snd UnitLabel.{u} A.carrier :=
  (exists_projectionExtension A).choose_spec.some

/-- The left unitor is labelled by forgetting the label of the line. -/
instance Labelled.leftUnitorHom (P : Presentation A) :
    Labelled (SemisimpleLinearCategory.leftUnitorHom A) ((Presentation.line k).tensor P) P where
  map := CategoryTheory.Prod.snd UnitLabel.{u} P.Label
  iso := Functor.isoWhiskerLeft ((𝟭 UnitLabel.{u}).prod P.functor) (leftUnitorLineIso A)

/-- The right unitor: the linear functor sending `X` to `X ⊠ V` for the line `V`.

It goes from `A` to the product with the unit, as in the definition of symmetric monoidal
bicategories used here. -/
def rightUnitorHom (A : SemisimpleLinearCategory.{u, u, u + 1} k) : A ⟶ tensor A (vect k) where
  functor := (boxTimes A (vect k)).flip.obj (vectLine k)
  additive := ((linear_uncurry_boxTimes A (vect k)).2 (vectLine k)).1
  linear := ((linear_uncurry_boxTimes A (vect k)).2 (vectLine k)).2

/-- The right unitor is labelled by adding the label of the line. -/
instance Labelled.rightUnitorHom (P : Presentation A) :
    Labelled (SemisimpleLinearCategory.rightUnitorHom A) P (P.tensor (Presentation.line k)) where
  map := Functor.prod' (𝟭 P.Label) ((Functor.const P.Label).obj UnitLabel.mk)
  iso := NatIso.ofComponents (fun _ => Iso.refl _) fun {x y} f => by
    change ((boxTimes A (vect k)).map (P.functor.map f)).app (vectLine k) ≫ 𝟙 _ = 𝟙 _ ≫
      (((boxTimes A (vect k)).map (P.functor.map f)).app (vectLine k) ≫
        ((boxTimes A (vect k)).obj (P.functor.obj y)).map (𝟙 (vectLine k)))
    simp

/-- The unit of the left unitor, the identity on the line and an object up to the defining
isomorphisms. -/
def leftUnitorUnit (A : SemisimpleLinearCategory.{u, u, u + 1} k) :
    𝟙 (tensor (vect k) A) ≅ leftUnitorHom A ≫ rightUnitorHom A ≫ braiding A (vect k) :=
  coherentIso _ _ ((Presentation.line k).tensor (.self A)) (id rfl)

/-- The counit of the left unitor, the identity on objects up to the defining isomorphisms. -/
def leftUnitorCounit (A : SemisimpleLinearCategory.{u, u, u + 1} k) :
    (rightUnitorHom A ≫ braiding A (vect k)) ≫ leftUnitorHom A ≅ 𝟙 A :=
  coherentIso _ _ (Presentation.self A) (id rfl)

/-- The left unitor as an adjoint equivalence: it sends `V ⊠ X` to `X` for the line `V`.


-/
def leftUnitorEquivalence (A : SemisimpleLinearCategory.{u, u, u + 1} k) :
    Bicategory.Equivalence (tensor (vect k) A) A where
  hom := leftUnitorHom A
  inv := rightUnitorHom A ≫ braiding A (vect k)
  unit := leftUnitorUnit A
  counit := leftUnitorCounit A
  left_triangle := by
    unfold leftUnitorUnit leftUnitorCounit
    exact LabelCoherent.leftZigzagIso_eq _ _ ((Presentation.line k).tensor (.self A))

/-- The unit of the right unitor, the identity on objects up to the defining isomorphisms. -/
def rightUnitorUnit (A : SemisimpleLinearCategory.{u, u, u + 1} k) :
    𝟙 A ≅ rightUnitorHom A ≫ braiding A (vect k) ≫ leftUnitorHom A :=
  coherentIso _ _ (Presentation.self A) (id rfl)

/-- The counit of the right unitor, the identity on an object and the line up to the defining
isomorphisms. -/
def rightUnitorCounit (A : SemisimpleLinearCategory.{u, u, u + 1} k) :
    (braiding A (vect k) ≫ leftUnitorHom A) ≫ rightUnitorHom A ≅ 𝟙 (tensor A (vect k)) :=
  coherentIso _ _ ((Presentation.self A).tensor (Presentation.line k)) (id rfl)

/-- The right unitor as an adjoint equivalence: it sends `X` to `X ⊠ V` for the line `V`. Its
inverse is the unitor in the other direction, `A ⊠ Vect → A`.


-/
def rightUnitorEquivalence (A : SemisimpleLinearCategory.{u, u, u + 1} k) :
    Bicategory.Equivalence A (tensor A (vect k)) where
  hom := rightUnitorHom A
  inv := braiding A (vect k) ≫ leftUnitorHom A
  unit := rightUnitorUnit A
  counit := rightUnitorCounit A
  left_triangle := by
    unfold rightUnitorUnit rightUnitorCounit
    exact LabelCoherent.leftZigzagIso_eq _ _ (Presentation.self A)

end Canon.SemisimpleLinearCategory
