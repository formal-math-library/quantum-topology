import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Cancel
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.FreeEvaluation
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Generators.Modification
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Generators.Transformation

/-!
# Components between evaluations of a presented symmetric monoidal bicategory

As evaluation respects tensor products and units strictly, 1-morphisms between the values of two
models at the generating objects extend to components at all words by tensor products alone.
-/

universe w v u u'

namespace Canon

open CategoryTheory Bicategory

/-- The square completing identity squares to the pasting of a square with an identity square is
that square. -/
theorem BicatSquare.solveLeft_id {B : Type u'} [Bicategory.{w, v} B] {a a' b b' : B} {u : a ⟶ b}
    {v : a' ⟶ b'} {f : a ⟶ a'} {g : b ⟶ b'} (s : BicatSquare u v f g) :
    BicatSquare.solveLeft (WeakInverse.ofEquivalence (Bicategory.Equivalence.id a))
      (BicatSquare.id f)
      (BicatSquare.changeEnds (BicatSquare.id u) (BicatSquare.id v)
        (BicatSquare.paste s (BicatSquare.id g))) = s := by
  ext
  refine whiskerLeft_injective_of_iso (Bicategory.Equivalence.id a).counit ?_
  refine (WeakInverse.whiskerLeft_whiskerLeftPreimage _ _).trans ?_
  change ((α_ (𝟙 a) f v).inv ≫ ((BicatSquare.id f).inv ▷ v) ≫ (α_ f (𝟙 a') v).hom ≫
    (f ◁ (BicatSquare.id v).inv ≫ (BicatSquare.paste s (BicatSquare.id g)).hom ≫
      (BicatSquare.id u).hom ▷ g) ≫ (α_ (𝟙 a) u g).hom) = 𝟙 a ◁ s.hom
  dsimp [BicatSquare.paste, BicatSquare.id, whiskerLeftIso, whiskerRightIso]
  bicategory

/-- A square compatible with another along changes of the ends is that square with changed
ends. -/
theorem BicatSquare.changeEnds_symm_of_isCompatible {B : Type u'} [Bicategory.{w, v} B]
    {a a' b b' : B} {u u' : a ⟶ b} {v v' : a' ⟶ b'} {f : a ⟶ a'} {g : b ⟶ b'}
    {s : BicatSquare u v f g} {t : BicatSquare u' v' f g} {P : u ≅ u'} {Q : v ≅ v'}
    (h : BicatSquare.IsCompatible s t P Q) : BicatSquare.changeEnds P.symm Q.symm t = s := by
  ext
  simp only [BicatSquare.IsCompatible] at h
  simp [reassoc_of% h]

/-- A square compatible with another along changes of the ends gives it by changing the ends. -/
theorem BicatSquare.changeEnds_of_isCompatible {B : Type u'} [Bicategory.{w, v} B]
    {a a' b b' : B} {u u' : a ⟶ b} {v v' : a' ⟶ b'} {f : a ⟶ a'} {g : b ⟶ b'}
    {s : BicatSquare u v f g} {t : BicatSquare u' v' f g} {P : u ≅ u'} {Q : v ≅ v'}
    (h : BicatSquare.IsCompatible s t P Q) : BicatSquare.changeEnds P Q s = t := by
  ext
  simp only [BicatSquare.IsCompatible] at h
  simp [← h]

/-- A square pasting to the given one completes it. -/
theorem BicatSquare.solveLeft_eq_of_paste_eq {B : Type u'} [Bicategory.{w, v} B]
    {a a' b b' c c' : B} {u : a ⟶ b} {v : a' ⟶ b'} {f : a ⟶ a'} {g : b ⟶ b'} {u₀ : b ⟶ a}
    {u' : b ⟶ c} {v' : b' ⟶ c'} {h : c ⟶ c'} (i : WeakInverse u u₀) (s : BicatSquare u v f g)
    {R : BicatSquare (u ≫ u') (v ≫ v') f h} {X : BicatSquare u' v' g h}
    (hX : BicatSquare.paste s X = R) : BicatSquare.solveLeft i s R = X := by
  subst hX
  ext
  refine whiskerLeft_injective_of_iso i.counit ?_
  simp [WeakInverse.whiskerLeft_whiskerLeftPreimage]

namespace SymmetricMonoidalPresentation.Free

open CategoryTheory Bicategory SymmetricMonoidalComputad SymmetricMonoidalBicategoryData

variable {P : SymmetricMonoidalPresentation.{u}} {C : Type u'} [Bicategory.{w, v} C]
  [SymmetricMonoidalBicategory C] {I J : P.Model C}

/-- The tensor products of given 1-morphisms, along a word. -/
@[reducible]
def wordTensor (φ : ∀ x : P.Obj, I.obj x ⟶ J.obj x) :
    ∀ w : Word P.Obj, I.evalObj w ⟶ J.evalObj w
  | .unit => 𝟙 _
  | .of x => φ x
  | .tensor a b => tensorHom (wordTensor φ a) (wordTensor φ b)

/-- The components between two evaluations given by tensor products of given 1-morphisms. -/
abbrev evalComponents (φ : ∀ x : P.Obj, I.obj x ⟶ J.obj x) :
    Components (evalHomomorphism I).toSymmetricMonoidalHomomorphismData
      (evalHomomorphism J).toSymmetricMonoidalHomomorphismData where
  app a := wordTensor φ a.word
  tensorCell a b := BicatSquare.id (tensorHom (wordTensor φ a.word) (wordTensor φ b.word))
  unitCell := λ_ _

namespace Components

variable (φ : ∀ x : P.Obj, I.obj x ⟶ J.obj x)

/-- Between evaluations the square at a composite is the pasting. -/
theorem evalComponents_compSquare {a b c : P.Free} {f : a ⟶ b} {g : b ⟶ c}
    (s : (evalComponents φ).SquareAt f) (t : (evalComponents φ).SquareAt g) :
    (evalComponents φ).compSquare s t = BicatSquare.paste s t := by
  ext
  simp
  erw [id_whiskerRight, Category.comp_id]

/-- Between evaluations the square at an identity is the identity square. -/
theorem evalComponents_idSquare (a : P.Free) :
    (evalComponents φ).idSquare a = BicatSquare.id (wordTensor φ a.word) := by
  ext
  simp
  erw [id_whiskerRight, Category.comp_id]

/-- Between evaluations the square at a tensor product is the tensor product of the squares. -/
theorem evalComponents_tensorSquare {a a' b b' : P.Free} {f : a ⟶ a'} {g : b ⟶ b'}
    (s : (evalComponents φ).SquareAt f) (t : (evalComponents φ).SquareAt g) :
    (evalComponents φ).tensorSquare s t = BicatSquare.tensor s t :=
  BicatSquare.solveLeft_id (BicatSquare.tensor s t)

/-- Between evaluations the square at a right unitor is that of the structure. -/
theorem evalComponents_rightUnitorSquare (a : P.Free) :
    (evalComponents φ).rightUnitorSquare a = rightUnitorNat (wordTensor φ a.word) := by
  have e : (evalComponents φ).unitSquare =
      BicatSquare.id (𝟙 (SymmetricMonoidalBicategoryData.unit : C)) := by
    ext; simp [Components.unitSquare]; exact Iso.hom_inv_id _
  rw [Components.rightUnitorSquare, e]
  exact BicatSquare.changeEnds_symm_of_isCompatible
    (SymmetricMonoidalHomomorphism.idRightUnitCell_natural (wordTensor φ a.word))

/-- Between evaluations the square at a left unitor is that of the structure. -/
theorem evalComponents_leftUnitorSquare (a : P.Free) :
    (evalComponents φ).leftUnitorSquare a = leftUnitorNat (wordTensor φ a.word) := by
  have e : (evalComponents φ).unitSquare =
      BicatSquare.id (𝟙 (SymmetricMonoidalBicategoryData.unit : C)) := by
    ext; simp [Components.unitSquare]; exact Iso.hom_inv_id _
  rw [Components.leftUnitorSquare, e]
  refine BicatSquare.solveLeft_eq_of_paste_eq _ _
    (BicatSquare.solveLeft_eq_of_paste_eq _ _ ?_).symm
  exact (BicatSquare.changeEnds_symm_of_isCompatible
    (SymmetricMonoidalHomomorphism.idLeftUnitCell_natural (wordTensor φ a.word))).symm

/-- Between evaluations the square at an associator is that of the structure. -/
theorem evalComponents_associatorSquare (a b c : P.Free) :
    (evalComponents φ).associatorSquare a b c =
      associatorNat (wordTensor φ a.word) (wordTensor φ b.word) (wordTensor φ c.word) := by
  rw [Components.associatorSquare]
  refine BicatSquare.solveLeft_eq_of_paste_eq _ _
    (BicatSquare.solveLeft_eq_of_paste_eq _ _ ?_).symm
  exact (BicatSquare.changeEnds_of_isCompatible
    (SymmetricMonoidalHomomorphism.idAssociativityCell_natural (wordTensor φ a.word)
      (wordTensor φ b.word) (wordTensor φ c.word))).symm

/-- Between evaluations the square at a braiding is that of the structure. -/
theorem evalComponents_braidingSquare (a b : P.Free) :
    (evalComponents φ).braidingSquare a b =
      braidingNat (wordTensor φ a.word) (wordTensor φ b.word) := by
  rw [Components.braidingSquare]
  refine BicatSquare.solveLeft_eq_of_paste_eq _ _ ?_
  have h := (SymmetricMonoidalHomomorphism.idData C).braidingCell_natural (wordTensor φ a.word)
    (wordTensor φ b.word)
  rw [SymmetricMonoidalHomomorphism.mapPseudofunctor_id] at h
  exact (BicatSquare.changeEnds_symm_of_isCompatible h).symm

/-- Between evaluations the square at an inverse associator is the mate of that of the
associator. -/
theorem evalComponents_inverseSquare_associator (a b c : P.Free) :
    (evalComponents φ).inverseSquare (WeakInverse.ofEquivalence (associator a b c))
        ((evalComponents φ).associatorSquare a b c) =
      (associatorNat (wordTensor φ a.word) (wordTensor φ b.word) (wordTensor φ c.word)).mate := by
  rw [evalComponents_associatorSquare]
  refine BicatSquare.solveLeft_eq_of_paste_eq _ _ ?_
  refine (BicatSquare.changeEnds_symm_of_isCompatible
    (BicatSquare.isCompatible_paste_mate _)).symm.trans ?_
  ext
  dsimp [WeakInverse.map]
  simp
  erw [Bicategory.whiskerLeft_id, Category.id_comp, id_whiskerRight, Category.id_comp]
  rfl

section Sentence

variable (σ : ∀ {x y : Word P.Obj} (f : P.Hom x y), (evalComponents φ).SquareAt (ofHom f))

/-- The square at the identity sentence of a word. -/
theorem sentenceSquare_id (x : Word P.Obj) :
    (evalComponents φ).sentenceSquare σ (Sentence.id x : Sentence P.Hom x x) =
      BicatSquare.id (wordTensor φ x) :=
  evalComponents_idSquare φ ⟨x⟩

/-- The square at a composite sentence. -/
theorem sentenceSquare_comp {x y z : Word P.Obj} (g : Sentence P.Hom x y)
    (g' : Sentence P.Hom y z) :
    (evalComponents φ).sentenceSquare σ (g.comp g') =
      BicatSquare.paste ((evalComponents φ).sentenceSquare σ g)
        ((evalComponents φ).sentenceSquare σ g') :=
  evalComponents_compSquare φ _ _

/-- The square at a tensor product of sentences. -/
theorem sentenceSquare_tensor {x y x' y' : Word P.Obj} (g : Sentence P.Hom x y)
    (g' : Sentence P.Hom x' y') :
    (evalComponents φ).sentenceSquare σ (g.tensor g') =
      BicatSquare.tensor ((evalComponents φ).sentenceSquare σ g)
        ((evalComponents φ).sentenceSquare σ g') :=
  evalComponents_tensorSquare φ _ _

/-- The square at a left unitor sentence. -/
theorem sentenceSquare_leftUnitor (x : Word P.Obj) :
    (evalComponents φ).sentenceSquare σ (Sentence.leftUnitor x : Sentence P.Hom _ x) =
      leftUnitorNat (wordTensor φ x) :=
  evalComponents_leftUnitorSquare φ ⟨x⟩

/-- The square at a right unitor sentence. -/
theorem sentenceSquare_rightUnitor (x : Word P.Obj) :
    (evalComponents φ).sentenceSquare σ (Sentence.rightUnitor x : Sentence P.Hom x _) =
      rightUnitorNat (wordTensor φ x) :=
  evalComponents_rightUnitorSquare φ ⟨x⟩

/-- The square at an inverse associator sentence. -/
theorem sentenceSquare_assocInv (x y z : Word P.Obj) :
    (evalComponents φ).sentenceSquare σ (Sentence.assocInv x y z : Sentence P.Hom _ _) =
      (associatorNat (wordTensor φ x) (wordTensor φ y) (wordTensor φ z)).mate :=
  evalComponents_inverseSquare_associator φ ⟨x⟩ ⟨y⟩ ⟨z⟩

/-- The square at a braiding sentence. -/
theorem sentenceSquare_braiding (x y : Word P.Obj) :
    (evalComponents φ).sentenceSquare σ (Sentence.braiding x y : Sentence P.Hom _ _) =
      braidingNat (wordTensor φ x) (wordTensor φ y) :=
  evalComponents_braidingSquare φ ⟨x⟩ ⟨y⟩

end Sentence

end Components

end SymmetricMonoidalPresentation.Free

end Canon
