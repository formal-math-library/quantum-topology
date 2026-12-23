import Canon.Other.Proofs.Category.SemisimpleLinearCategory.Structure
import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Data

/-!
# The coherence cells of the tensor product of semisimple linear categories

All coherence cells are the natural isomorphisms that are identities on the objects
`X ⊠ Y`, up to the defining isomorphisms of tensor products of functors.
-/

universe u

noncomputable section

namespace Canon.SemisimpleLinearCategory

open CategoryTheory Bicategory

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A A' B B' C C' : SemisimpleLinearCategory.{u, u, u + 1} k}

/-- The naturality cell of the associator. -/
def associatorNatIso (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') :
    BicatSquare (associatorHom A B C) (associatorHom A' B' C')
      (SemisimpleLinearCategory.tensorHom (SemisimpleLinearCategory.tensorHom f g) h)
      (SemisimpleLinearCategory.tensorHom f (SemisimpleLinearCategory.tensorHom g h)) :=
  letI := Labelled.self f
  letI := Labelled.self g
  letI := Labelled.self h
  coherentIso _ _ (((Presentation.self A).tensor (.self B)).tensor (.self C)) (id rfl)

/-- The naturality cell of the left unitor. -/
def leftUnitorNatIso (f : A ⟶ A') :
    BicatSquare (leftUnitorHom A) (leftUnitorHom A') (tensorHom (𝟙 (vect k)) f) f :=
  letI := Labelled.self f
  coherentIso _ _ ((Presentation.line k).tensor (.self A)) (id rfl)

/-- The naturality cell of the right unitor. -/
def rightUnitorNatIso (f : A ⟶ A') :
    BicatSquare (rightUnitorHom A) (rightUnitorHom A') f (tensorHom f (𝟙 (vect k))) :=
  letI := Labelled.self f
  coherentIso _ _ (Presentation.self A) (id rfl)

/-- The naturality cell of the braiding. -/
def braidingNatIso (f : A ⟶ A') (g : B ⟶ B') :
    BicatSquare (braiding A B) (braiding A' B') (tensorHom f g) (tensorHom g f) :=
  letI := Labelled.self f
  letI := Labelled.self g
  coherentIso _ _ ((Presentation.self A).tensor (.self B)) (id rfl)

/-- The pentagonator. -/
def pentagonatorIso (A B C D : SemisimpleLinearCategory.{u, u, u + 1} k) :
    tensorHom (associatorHom A B C) (𝟙 D) ≫ associatorHom A (tensor B C) D ≫
        tensorHom (𝟙 A) (associatorHom B C D) ≅
      associatorHom (tensor A B) C D ≫ associatorHom A B (tensor C D) :=
  coherentIso _ _ ((((Presentation.self A).tensor (.self B)).tensor (.self C)).tensor (.self D))
      (id rfl)

/-- The middle unit cell. -/
def middleUnitIso (A B : SemisimpleLinearCategory.{u, u, u + 1} k) :
    tensorHom (rightUnitorHom A) (𝟙 B) ≫ associatorHom A (vect k) B ≫
        tensorHom (𝟙 A) (leftUnitorHom B) ≅
      𝟙 (tensor A B) :=
  coherentIso _ _ ((Presentation.self A).tensor (.self B)) (id rfl)

/-- The left unit cell. -/
def leftUnitIso (A B : SemisimpleLinearCategory.{u, u, u + 1} k) :
    tensorHom (leftUnitorHom A) (𝟙 B) ≅ associatorHom (vect k) A B ≫ leftUnitorHom (tensor A B) :=
  coherentIso _ _ (((Presentation.line k).tensor (.self A)).tensor (.self B)) (id rfl)

/-- The right unit cell. -/
def rightUnitIso (A B : SemisimpleLinearCategory.{u, u, u + 1} k) :
    tensorHom (𝟙 A) (rightUnitorHom B) ≅ rightUnitorHom (tensor A B) ≫ associatorHom A B (vect k) :=
  coherentIso _ _ ((Presentation.self A).tensor (.self B)) (id rfl)

/-- The first hexagonator. -/
def hexagonatorForwardIso (A B C : SemisimpleLinearCategory.{u, u, u + 1} k) :
    associatorHom A B C ≫ braiding A (tensor B C) ≫ associatorHom B C A ≅
      tensorHom (braiding A B) (𝟙 C) ≫ associatorHom B A C ≫ tensorHom (𝟙 B) (braiding A C) :=
  coherentIso _ _ (((Presentation.self A).tensor (.self B)).tensor (.self C)) (id rfl)

/-- The second hexagonator. -/
def hexagonatorReverseIso (A B C : SemisimpleLinearCategory.{u, u, u + 1} k) :
    associatorInv A B C ≫ braiding (tensor A B) C ≫ associatorInv C A B ≅
      tensorHom (𝟙 A) (braiding B C) ≫ associatorInv A C B ≫ tensorHom (braiding A C) (𝟙 B) :=
  coherentIso _ _ ((Presentation.self A).tensor ((Presentation.self B).tensor (.self C))) (id rfl)

/-- The syllepsis. -/
def syllepsisIso (A B : SemisimpleLinearCategory.{u, u, u + 1} k) :
    𝟙 (tensor A B) ≅ braiding A B ≫ braiding B A :=
  coherentIso _ _ ((Presentation.self A).tensor (.self B)) (id rfl)

/-- The tensor product, associator, unitors and braiding of finite semisimple linear categories,
with their coherence cells: the data of the symmetric monoidal structure. Its laws are those of
`symmetricMonoidalBicategory`.


-/
instance symmetricMonoidalBicategoryData :
    SymmetricMonoidalBicategoryData (SemisimpleLinearCategory.{u, u, u + 1} k) where
  unit := vect k
  tensor := tensorPseudofunctor k
  associator := associatorEquivalence
  associatorNat := associatorNatIso
  leftUnitor := leftUnitorEquivalence
  leftUnitorNat := leftUnitorNatIso
  rightUnitor := rightUnitorEquivalence
  rightUnitorNat := rightUnitorNatIso
  braiding := braiding
  braidingNat := braidingNatIso
  pentagonator := pentagonatorIso
  middleUnit := middleUnitIso
  leftUnit := leftUnitIso
  rightUnit := rightUnitIso
  hexagonatorForward := hexagonatorForwardIso
  hexagonatorReverse := hexagonatorReverseIso
  syllepsis := syllepsisIso

end Canon.SemisimpleLinearCategory
