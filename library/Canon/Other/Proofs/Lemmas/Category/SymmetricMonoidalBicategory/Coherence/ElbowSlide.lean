import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.BlockExchange
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ElbowExchange

/-!
# A factor slides past an elbow

Exchanging a factor with both factors of a pair and removing the pair is removing the pair in
front of that factor's position; the same holds for an inserted pair. Both cells come from the
exchange with the product of the pair, the naturality of exchanges and the exchange with the unit.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategoryData M]

/-- The braiding with the unit after the right unitor is the inverse of the left unitor. -/
def rightUnitorBraiding (x : M) :
    (rightUnitor x).hom ≫ braiding x unit ≅ (leftUnitor x).inv :=
  (ρ_ _).symm ≪≫ whiskerLeftIso _ (leftUnitor x).unit ≪⊗≫
    whiskerRightIso (braidingUnitIso x) (leftUnitor x).inv ≪⊗≫ Iso.refl _

/-- The exchange with a unit inserted in front of `z` is the insertion of a unit in front of the
product. -/
def leftUnitorInvSwapHead (x z : M) :
    tensorHom (𝟙 x) (leftUnitor z).inv ≫ swapHead x unit z ≅
      (leftUnitor (tensorObj x z)).inv :=
  whiskerRightIso (tensorLeftUnitorInv x z) _ ≪⊗≫
    whiskerLeftIso (tensorHom (rightUnitor x).hom (𝟙 z))
      (whiskerRightIso (associator x unit z).unit.symm
        (tensorHom (braiding x unit) (𝟙 z) ≫ (associator unit x z).hom)) ≪⊗≫
    whiskerRightIso (compTensorRight (rightUnitor x).hom (braiding x unit) z ≪≫
      tensorIso (rightUnitorBraiding x) (Iso.refl _) ≪≫
      WeakInverse.isoInv ((WeakInverse.ofEquivalence (leftUnitor x)).tensorRight z)
        ((WeakInverse.ofEquivalence (associator unit x z)).comp (.ofEquivalence (leftUnitor _)))
        (leftUnit x z)) (associator unit x z).hom ≪⊗≫
    whiskerLeftIso (leftUnitor (tensorObj x z)).inv (associator unit x z).counit ≪⊗≫ Iso.refl _

/-- The exchange with the unit followed by the left unitor is the left unitor of the second
factor. -/
def swapHeadLeftUnitor (x z : M) :
    swapHead x unit z ≫ (leftUnitor (tensorObj x z)).hom ≅
      tensorHom (𝟙 x) (leftUnitor z).hom :=
  (λ_ _).symm ≪≫
    whiskerRightIso (WeakInverse.tensorLeft x (.ofEquivalence (leftUnitor z))).unit _ ≪⊗≫
    whiskerLeftIso (tensorHom (𝟙 x) (leftUnitor z).hom)
      (whiskerRightIso (leftUnitorInvSwapHead x z) (leftUnitor (tensorObj x z)).hom) ≪⊗≫
    whiskerLeftIso (tensorHom (𝟙 x) (leftUnitor z).hom) (leftUnitor (tensorObj x z)).counit ≪⊗≫
    Iso.refl _

variable {a b : M}

/-- A factor slides past a pair that is inserted. -/
def coevHeadSlide (c : unit ⟶ tensorObj a b) (x z : M) :
    tensorHom (𝟙 x) (coevHead c z) ≫ swapHead x a (tensorObj b z) ≫
        tensorHom (𝟙 a) (swapHead x b z) ≅
      coevHead c (tensorObj x z) :=
  whiskerLeftIso _ (blockExchange x a b z) ≪≫
    whiskerRightIso (comp₃TensorLeft x (leftUnitor z).inv (tensorHom c (𝟙 z))
      (associator a b z).hom).symm _ ≪⊗≫
    whiskerLeftIso (tensorHom (𝟙 x) (leftUnitor z).inv ≫ tensorHom (𝟙 x) (tensorHom c (𝟙 z)))
      (whiskerRightIso (WeakInverse.tensorLeft x (.ofEquivalence (associator a b z))).unit.symm
        (swapHead x (tensorObj a b) z ≫ (associator a b (tensorObj x z)).hom)) ≪⊗≫
    whiskerLeftIso (tensorHom (𝟙 x) (leftUnitor z).inv)
      (whiskerRightIso
        (swapHeadNat (𝟙 x) c (𝟙 z) ≪≫
          whiskerLeftIso _ (tensorIso (Iso.refl c) (tensorId x z)))
        (associator a b (tensorObj x z)).hom) ≪⊗≫
    whiskerRightIso (leftUnitorInvSwapHead x z)
      (tensorHom c (𝟙 (tensorObj x z)) ≫ (associator a b (tensorObj x z)).hom) ≪⊗≫ Iso.refl _

/-- A factor slides past a pair that is removed. -/
def evHeadSlide (e : tensorObj a b ⟶ unit) (x z : M) :
    swapHead x a (tensorObj b z) ≫ tensorHom (𝟙 a) (swapHead x b z) ≫
        evHead e (tensorObj x z) ≅
      tensorHom (𝟙 x) (evHead e z) :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (blockExchange x a b z) _ ≪⊗≫
    whiskerLeftIso (tensorHom (𝟙 x) (associator a b z).inv ≫ swapHead x (tensorObj a b) z)
      (whiskerRightIso (associator a b (tensorObj x z)).unit.symm
        (tensorHom e (𝟙 (tensorObj x z)) ≫ (leftUnitor (tensorObj x z)).hom)) ≪⊗≫
    whiskerLeftIso (tensorHom (𝟙 x) (associator a b z).inv)
      (whiskerRightIso
        (whiskerLeftIso _ (tensorIso (Iso.refl e) (tensorId x z).symm) ≪≫
          (swapHeadNat (𝟙 x) e (𝟙 z)).symm)
        (leftUnitor (tensorObj x z)).hom) ≪⊗≫
    whiskerLeftIso (tensorHom (𝟙 x) (associator a b z).inv ≫ tensorHom (𝟙 x) (tensorHom e (𝟙 z)))
      (swapHeadLeftUnitor x z) ≪⊗≫
    comp₃TensorLeft x (associator a b z).inv (tensorHom e (𝟙 z)) (leftUnitor z).hom

end Canon.SymmetricMonoidalBicategoryData
