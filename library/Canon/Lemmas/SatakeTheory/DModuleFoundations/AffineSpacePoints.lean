import Canon.ClassicalLanglands.DModule.OperatorSettings
import Canon.Lemmas.SatakeTheory.DModuleFoundations.AffineSpaceCoordinates

/-!
# The rational points of affine space

A homomorphism of algebras gives a map of spectra over the base, on functions the homomorphism
itself. Evaluation at a vector gives a rational point of affine space.
-/

universe u

noncomputable section

namespace ClassicalLanglands

open AlgebraicGeometry CategoryTheory DerivedGeometry DifferentialOperatorSheafTests

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k]

section

variable {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] (φ : A →ₐ[k] B)

/-- The map of spectra of a homomorphism of algebras. -/
def specMapOver : specOver k B ⟶ specOver k A :=
  Over.homMk (Spec.map (CommRingCat.ofHom φ.toRingHom)) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun ψ => Spec.map (CommRingCat.ofHom ψ)) (RingHom.ext φ.commutes))

theorem pullbackSections_specMapOver (a : A) :
    pullbackSections (specMapOver φ) le_top (functionsOnSpec k A a) =
      functionsOnSpec k B (φ a) :=
  (ConcreteCategory.congr_hom (Scheme.Hom.app_eq_appLE _).symm _).trans
    (ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ.toRingHom)) a).symm

end

/-- The rational point of affine space with given coordinates. -/
def affineSpacePoint {n : ℕ} (x : Fin n → k) : specOver k k ⟶ affineSpaceOver k n :=
  specMapOver (MvPolynomial.aeval x)

/-- The value of a polynomial at a rational point. -/
theorem pullbackSections_affineSpacePoint {n : ℕ} (x : Fin n → k) (p : MvPolynomial (Fin n) k) :
    pullbackSections (affineSpacePoint x) le_top (functionsOnSpec k _ p) =
      functionsOnSpec k k (MvPolynomial.eval x p) :=
  (pullbackSections_specMapOver _ p).trans
    (congrArg (functionsOnSpec k k) (congrFun (MvPolynomial.aeval_eq_eval x) p))

end ClassicalLanglands
