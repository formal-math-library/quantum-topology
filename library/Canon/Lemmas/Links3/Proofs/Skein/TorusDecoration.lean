import Canon.Lemmas.SkeinStructure.TorusSkein.Collinear

/-!
# Decoration of a curve on the torus as a homomorphism

The homomorphism of skein algebras by which an element of the skein of the annulus decorates a curve
on the torus (`SkeinStructure.decorateAlgHom`) is, as a map, the official decoration.
-/

open Matrix

namespace Published3.Links.TorusDecoration

/-- The homomorphism of algebras given by the decoration of a curve on the torus is the official
decoration map. -/
theorem decorateAlgHom_agreement {R : Type*} [CommRing R] (a z δ : R)
    (γ : SpecialLinearGroup (Fin 2) ℤ)
    (x : Homfly.FramedSkeinAlgebra Skein.annulusOrientation a z δ) :
    SkeinStructure.decorateAlgHom a z δ γ x = Homfly.TorusAlgebra.decorate a z δ γ x :=
  rfl

end Published3.Links.TorusDecoration
