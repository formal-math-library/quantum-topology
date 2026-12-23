import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Spencer.OperatorExtension

/-!
# Extensions of operators along étale homomorphisms

Differential operators extend uniquely along a formally étale homomorphism of algebras.

## Main definition

* `DerivedGeometry.extendAlong`: the extension.
-/

noncomputable section

open SatakeTheory.CoarseFunctor.Spencer

universe u

namespace DerivedGeometry

variable {k A B : Type u} [CommRing k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
  (f : A →ₐ[k] B) (hf : f.toRingHom.FormallyEtale)

/-- **The extension of operators** along a formally étale homomorphism. -/
def extendAlong : differentialOperators k A →ₐ[k] differentialOperators k B :=
  letI := f.toRingHom.toAlgebra
  haveI : IsScalarTower k A B := .of_algebraMap_eq fun c => (f.commutes c).symm
  haveI : Algebra.FormallyEtale A B := hf
  { extendOperator k A B with
    commutes' := fun a => extendOperator_eq fun r => (map_smul f a r).symm }

theorem extendAlong_apply (P : differentialOperators k A) (a : A) :
    (extendAlong f hf P).1 (f a) = f (P.1 a) :=
  letI := f.toRingHom.toAlgebra
  haveI : IsScalarTower k A B := .of_algebraMap_eq fun c => (f.commutes c).symm
  haveI : Algebra.FormallyEtale A B := hf
  extendOperator_algebraMap P a

variable {f} in
/-- The extension is determined by its values on the image. -/
theorem extendAlong_eq {P : differentialOperators k A} {Q : differentialOperators k B}
    (h : ∀ a, Q.1 (f a) = f (P.1 a)) : extendAlong f hf P = Q :=
  letI := f.toRingHom.toAlgebra
  haveI : IsScalarTower k A B := .of_algebraMap_eq fun c => (f.commutes c).symm
  haveI : Algebra.FormallyEtale A B := hf
  extendOperator_eq h

@[simp]
theorem extendAlong_mulOperator (a : A) :
    extendAlong f hf (mulOperator a) = mulOperator (f a) :=
  extendAlong_eq hf fun r => (map_mul f a r).symm

end DerivedGeometry

end
