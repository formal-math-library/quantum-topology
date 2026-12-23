import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.EvaluationInverse.Lift
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.EvaluationPostcomposition
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.TransformationCopy

/-!
# Lifting transformations along evaluation in a model

When evaluation in a model is a biequivalence, a transformation between evaluated homomorphisms
whose components are isomorphic to values of sentences is, up to isomorphism, the evaluation of
one with these sentences as components.

## Main definitions

* `SymmetricMonoidalPresentation.Free.liftTransformation`: the lifted transformation.
-/

namespace Canon

open CategoryTheory Bicategory CategoryTheory.Prod

universe u t v w t' v' w' t₀ v₀ w₀

namespace SymmetricMonoidalPresentation.Free

open SymmetricMonoidalComputad SymmetricMonoidalBicategoryData

variable {P : SymmetricMonoidalPresentation.{u}} {M : Type t} [Bicategory.{w, v} M]
  [SymmetricMonoidalBicategory M] {I : P.Model M}
  (hI : IsBiequivalence (evalPseudofunctor I))

section Lift

variable {B : Type t₀} [Bicategory.{w₀, v₀} B] [SymmetricMonoidalBicategory B]
  {H K : SymmetricMonoidalHomomorphism B P.Free}
  (θ : SymmetricMonoidalTransformation (evaluate I H) (evaluate I K))
  (k : ∀ a, H.obj a ⟶ K.obj a) (β : ∀ a, θ.app a ≅ I.evalHom (k a))

/-- The lift of an invertible 2-morphism between values of sentences. -/
noncomputable def preimageCell {x y : P.Free} {f g : x ⟶ y} (z : I.evalHom f ≅ I.evalHom g) :
    f ≅ g :=
  haveI := hI.isEquivalence_mapFunctor x y
  ((evalPseudofunctor I).mapFunctor x y).preimageIso z

/-- The value of the lift is the given 2-morphism. -/
theorem evalCell_preimageCell_hom {x y : P.Free} {f g : x ⟶ y}
    (z : I.evalHom f ≅ I.evalHom g) : evalCell I (preimageCell hI z).hom = z.hom :=
  haveI := hI.isEquivalence_mapFunctor x y
  ((evalPseudofunctor I).mapFunctor x y).map_preimage z.hom

/-- The value of the inverse of the lift is the inverse of the given 2-morphism. -/
theorem evalCell_preimageCell_inv {x y : P.Free} {f g : x ⟶ y}
    (z : I.evalHom f ≅ I.evalHom g) : evalCell I (preimageCell hI z).inv = z.inv :=
  haveI := hI.isEquivalence_mapFunctor x y
  ((evalPseudofunctor I).mapFunctor x y).map_preimage z.inv

/-- The lifted naturality square. -/
noncomputable def liftNaturality {a b : B} (f : a ⟶ b) :
    H.map f ≫ k b ≅ k a ≫ K.map f :=
  preimageCell hI (f := H.map f ≫ k b) (g := k a ≫ K.map f) ((θ.copy β).naturality f)

/-- The lifted cell `Π`. -/
noncomputable def liftTensorCell (a b : B) :
    tensorHom (k a) (k b) ≫ (K.tensorComparison a b).hom ≅
      (H.tensorComparison a b).hom ≫ k (tensorObj a b) :=
  preimageCell hI (f := tensorHom (k a) (k b) ≫ (K.tensorComparison a b).hom)
    (g := (H.tensorComparison a b).hom ≫ k (tensorObj a b)) ((θ.copy β).tensorCell a b)

/-- The lifted cell `M`. -/
noncomputable def liftTransformationUnitCell :
    H.unitComparison.hom ≫ k unit ≅ K.unitComparison.hom :=
  preimageCell hI (f := H.unitComparison.hom ≫ k unit) (g := K.unitComparison.hom)
    (θ.copy β).unitCell

/-- The value of the lifted naturality square. -/
theorem evalCell_liftNaturality_hom {a b : B} (f : a ⟶ b) :
    evalCell I (liftNaturality hI θ k β f).hom = ((θ.copy β).naturality f).hom :=
  evalCell_preimageCell_hom hI _

/-- The value of the inverse of the lifted naturality square. -/
theorem evalCell_liftNaturality_inv {a b : B} (f : a ⟶ b) :
    evalCell I (liftNaturality hI θ k β f).inv = ((θ.copy β).naturality f).inv :=
  evalCell_preimageCell_inv hI _

/-- The value of the lifted cell `Π`. -/
theorem evalCell_liftTensorCell_hom (a b : B) :
    evalCell I (liftTensorCell hI θ k β a b).hom = ((θ.copy β).tensorCell a b).hom :=
  evalCell_preimageCell_hom hI _

/-- The value of the inverse of the lifted cell `M`. -/
theorem evalCell_liftTransformationUnitCell_inv :
    evalCell I (liftTransformationUnitCell hI θ k β).inv = (θ.copy β).unitCell.inv :=
  evalCell_preimageCell_inv hI _

set_option maxHeartbeats 4000000 in
/-- A transformation of evaluated homomorphisms with components isomorphic to values of sentences
comes from a transformation with these sentences as components. -/
noncomputable def liftTransformation : SymmetricMonoidalTransformation H K where
  app := k
  naturality f := liftNaturality hI θ k β f
  tensorCell a b := liftTensorCell hI θ k β a b
  unitCell := liftTransformationUnitCell hI θ k β
  naturality_naturality η := evalCell_injective hI (by
    simp only [evalCell_comp, evalCell_whiskerLeft, evalCell_whiskerRight,
      evalCell_liftNaturality_hom]
    exact (θ.copy β).naturality_naturality η)
  naturality_id a := evalCell_injective hI (by
    simp only [evalCell_comp, evalCell_whiskerLeft, evalCell_whiskerRight,
      evalCell_liftNaturality_hom]
    exact (θ.copy β).naturality_id a)
  naturality_comp f g := evalCell_injective hI (by
    simp only [evalCell_comp, evalCell_whiskerLeft, evalCell_whiskerRight,
      evalCell_liftNaturality_hom]
    exact (θ.copy β).naturality_comp f g)
  tensorCell_natural f g := evalCell_injective hI (by
    simp only [evalCell_comp, evalCell_whiskerLeft, evalCell_whiskerRight,
      evalCell_tensorIso_hom, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv,
      whiskerLeftIso_hom, whiskerRightIso_hom, evalCell_liftNaturality_hom,
      evalCell_liftTensorCell_hom]
    exact (θ.copy β).tensorCell_natural f g)
  mbta1 a b c := evalCell_injective hI (by
    simp only [evalCell_comp, evalCell_whiskerLeft, evalCell_whiskerRight,
      evalCell_tensorIso_hom, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv,
      whiskerLeftIso_hom, whiskerRightIso_hom, evalCell_liftNaturality_inv,
      evalCell_liftTensorCell_hom]
    exact (θ.copy β).mbta1 a b c)
  mbta2 a := evalCell_injective hI (by
    simp only [evalCell_comp, evalCell_whiskerLeft, evalCell_whiskerRight,
      evalCell_tensorIso_hom, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv,
      whiskerLeftIso_hom, whiskerRightIso_hom, evalCell_liftNaturality_inv,
      evalCell_liftTensorCell_hom, evalCell_liftTransformationUnitCell_inv]
    exact (θ.copy β).mbta2 a)
  mbta3 a := evalCell_injective hI (by
    simp only [evalCell_comp, evalCell_whiskerLeft, evalCell_whiskerRight,
      evalCell_tensorIso_hom, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv,
      whiskerLeftIso_hom, whiskerRightIso_hom, evalCell_liftNaturality_inv,
      evalCell_liftTensorCell_hom, evalCell_liftTransformationUnitCell_inv]
    exact (θ.copy β).mbta3 a)
  bta1 a b := evalCell_injective hI (by
    simp only [evalCell_comp, evalCell_whiskerLeft, evalCell_whiskerRight,
      Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      evalCell_liftNaturality_inv, evalCell_liftTensorCell_hom]
    exact (θ.copy β).bta1 a b)

end Lift

end SymmetricMonoidalPresentation.Free

end Canon
