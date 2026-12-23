import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ElbowMoves
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ElbowSlide

/-!
# Zigzags at the head of a nested product

Cusps straighten the zigzags of a pair at the head, whatever follows it. An inserted pair followed
by a removed one, on either letter, is the zigzag composite tensored with what follows; the cusp
then makes it an identity.

## Main definitions

* `zigzagFstHead`, `zigzagSndHead`: the two zigzags at the head as tensor products.
* `cuspFstHead`, `cuspSndHead`: the two zigzags at the head straightened by cusps.
* `ElbowIsos.ofCusps`: the isomorphisms of the moves with elbows, from two cusps.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategoryData M]

/-- An inserted pair whose letters are exchanged is the inserted pair of the turned 1-morphism. -/
def coevHeadTurn {a b : M} (c : unit ⟶ tensorObj a b) (z : M) :
    coevHead c z ≫ swapHead a b z ≅ coevHead (c ≫ braiding a b) z :=
  Iso.refl (coevHead c z ≫ swapHead a b z) ≪⊗≫
    whiskerLeftIso ((leftUnitor z).inv ≫ tensorHom c (𝟙 z))
      (whiskerRightIso (associator a b z).unit.symm
        (tensorHom (braiding a b) (𝟙 z) ≫ (associator b a z).hom)) ≪⊗≫
    whiskerLeftIso (leftUnitor z).inv
      (whiskerRightIso (compTensorRight c (braiding a b) z) (associator b a z).hom) ≪⊗≫
    Iso.refl (coevHead (c ≫ braiding a b) z)

/-- The zigzag at the head on the first letter of an evaluation is the zigzag tensored with what
follows. -/
def zigzagFstHead {a b : M} (e : tensorObj a b ⟶ unit) (c : unit ⟶ tensorObj b a) (z : M) :
    tensorHom (𝟙 a) (coevHead c z) ≫ evHead e (tensorObj a z) ≅
      tensorHom (zigzagFst e c) (𝟙 z) :=
  whiskerRightIso ((comp₃TensorLeft a (leftUnitor z).inv (tensorHom c (𝟙 z))
      (associator b a z).hom).symm ≪≫
      whiskerRightIso (tensorLeftUnitorInv a z) _) (evHead e (tensorObj a z)) ≪⊗≫
    whiskerLeftIso (tensorHom (rightUnitor a).hom (𝟙 z))
      (whiskerRightIso (associatorNatSecond a c z).symm
        (tensorHom (𝟙 a) (associator b a z).hom ≫ evHead e (tensorObj a z))) ≪⊗≫
    whiskerLeftIso (tensorHom (rightUnitor a).hom (𝟙 z) ≫ tensorHom (tensorHom (𝟙 a) c) (𝟙 z) ≫
        (associator a (tensorObj b a) z).hom)
      (whiskerRightIso (pentagonatorMixed a b a z).symm
        (tensorHom e (𝟙 (tensorObj a z)) ≫ (leftUnitor (tensorObj a z)).hom)) ≪⊗≫
    whiskerLeftIso (tensorHom (rightUnitor a).hom (𝟙 z) ≫ tensorHom (tensorHom (𝟙 a) c) (𝟙 z))
      (whiskerRightIso (associator a (tensorObj b a) z).unit.symm
        (tensorHom (associator a b a).inv (𝟙 z) ≫ (associator (tensorObj a b) a z).hom ≫
          tensorHom e (𝟙 (tensorObj a z)) ≫ (leftUnitor (tensorObj a z)).hom)) ≪⊗≫
    whiskerLeftIso (tensorHom (rightUnitor a).hom (𝟙 z) ≫ tensorHom (tensorHom (𝟙 a) c) (𝟙 z) ≫
        tensorHom (associator a b a).inv (𝟙 z))
      (whiskerRightIso (associatorNatFirst e a z).symm (leftUnitor (tensorObj a z)).hom ≪⊗≫
        whiskerLeftIso (tensorHom (tensorHom e (𝟙 a)) (𝟙 z)) (leftUnit a z).symm) ≪⊗≫
    comp₅TensorRight (rightUnitor a).hom (tensorHom (𝟙 a) c) (associator a b a).inv
      (tensorHom e (𝟙 a)) (leftUnitor a).hom z

/-- The zigzag at the head on the second letter of an evaluation is the zigzag tensored with what
follows. -/
def zigzagSndHead {a b : M} (e : tensorObj a b ⟶ unit) (c : unit ⟶ tensorObj b a) (z : M) :
    coevHead c (tensorObj b z) ≫ tensorHom (𝟙 b) (evHead e z) ≅
      tensorHom (zigzagSnd e c) (𝟙 z) :=
  Iso.symm <|
    (comp₅TensorRight (leftUnitor b).inv (tensorHom c (𝟙 b)) (associator b a b).hom
        (tensorHom (𝟙 b) e) (rightUnitor b).inv z).symm ≪≫
      whiskerRightIso (leftUnitorInvTensor b z) _ ≪⊗≫
    whiskerLeftIso (leftUnitor (tensorObj b z)).inv
      (whiskerRightIso (associatorInvNatFirst c b z).symm
        (tensorHom (associator b a b).hom (𝟙 z) ≫ tensorHom (tensorHom (𝟙 b) e) (𝟙 z) ≫
          tensorHom (rightUnitor b).inv (𝟙 z))) ≪⊗≫
    whiskerLeftIso ((leftUnitor (tensorObj b z)).inv ≫ tensorHom c (𝟙 (tensorObj b z)) ≫
        (associator (tensorObj b a) b z).inv ≫ tensorHom (associator b a b).hom (𝟙 z))
      (whiskerLeftIso (tensorHom (tensorHom (𝟙 b) e) (𝟙 z)) (rightUnitorInvTensor b z) ≪⊗≫
        whiskerRightIso (associatorNatSecond b e z) (tensorHom (𝟙 b) (leftUnitor z).hom)) ≪⊗≫
    whiskerLeftIso ((leftUnitor (tensorObj b z)).inv ≫ tensorHom c (𝟙 (tensorObj b z)) ≫
        (associator (tensorObj b a) b z).inv ≫ tensorHom (associator b a b).hom (𝟙 z) ≫
          (associator b (tensorObj a b) z).hom)
      (whiskerRightIso (WeakInverse.tensorLeft b (.ofEquivalence (associator a b z))).unit
        (tensorHom (𝟙 b) (tensorHom e (𝟙 z)) ≫ tensorHom (𝟙 b) (leftUnitor z).hom)) ≪⊗≫
    whiskerLeftIso ((leftUnitor (tensorObj b z)).inv ≫ tensorHom c (𝟙 (tensorObj b z)))
      (whiskerRightIso (pentagonatorSplit b a b z).symm
        (tensorHom (𝟙 b) (associator a b z).inv ≫ tensorHom (𝟙 b) (tensorHom e (𝟙 z)) ≫
          tensorHom (𝟙 b) (leftUnitor z).hom)) ≪⊗≫
    whiskerLeftIso (coevHead c (tensorObj b z))
      (comp₃TensorLeft b (associator a b z).inv (tensorHom e (𝟙 z)) (leftUnitor z).hom)

variable {a b : M} {e : tensorObj a b ⟶ unit} {c : unit ⟶ tensorObj a b}

/-- A cusp straightens the zigzag at the head on the first letter of the pair. -/
def cuspFstHead (φ : zigzagFst e (c ≫ braiding a b) ≅ 𝟙 a) (z : M) :
    tensorHom (𝟙 a) (coevHead c z) ≫ tensorHom (𝟙 a) (swapHead a b z) ≫
        evHead e (tensorObj a z) ≅
      𝟙 (tensorObj a z) :=
  (α_ _ _ _).symm ≪≫
    whiskerRightIso (compTensorLeft a (coevHead c z) (swapHead a b z) ≪≫
      tensorIso (Iso.refl _) (coevHeadTurn c z)) (evHead e (tensorObj a z)) ≪≫
    zigzagFstHead e (c ≫ braiding a b) z ≪≫ tensorIso φ (Iso.refl _) ≪≫ tensorId a z

/-- A cusp straightens the zigzag at the head on the second letter of the pair. -/
def cuspSndHead (φ : zigzagSnd e (c ≫ braiding a b) ≅ 𝟙 b) (z : M) :
    coevHead c (tensorObj b z) ≫ swapHead a b (tensorObj b z) ≫
        tensorHom (𝟙 b) (evHead e z) ≅
      𝟙 (tensorObj b z) :=
  (α_ _ _ _).symm ≪≫
    whiskerRightIso (coevHeadTurn c (tensorObj b z)) (tensorHom (𝟙 b) (evHead e z)) ≪≫
    zigzagSndHead e (c ≫ braiding a b) z ≪≫ tensorIso φ (Iso.refl _) ≪≫ tensorId b z

/-- The isomorphisms of the moves with elbows, from a cusp on either letter. -/
def ElbowIsos.ofCusps {O : Type o} {obj : O → M} {a b : O}
    {e : tensorObj (obj a) (obj b) ⟶ unit} {c : unit ⟶ tensorObj (obj a) (obj b)}
    (φ : SymmetricMonoidalBicategoryData.zigzagFst e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj a))
    (ψ : SymmetricMonoidalBicategoryData.zigzagSnd e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj b)) :
    ElbowIsos obj a b e c where
  slideEv x L := evHeadSlide e (obj x) (nest obj L)
  slideCoev x L := coevHeadSlide c (obj x) (nest obj L)
  zigzagFst L := cuspFstHead φ (nest obj L)
  zigzagSnd L := cuspSndHead ψ (nest obj L)

end Canon.SymmetricMonoidalBicategoryData
