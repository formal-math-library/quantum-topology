import Canon.Lemmas.Port.Notions.CharacterVariety.Representation

/-!
# The universal property of the representation algebra

Homomorphisms out of the representation algebra correspond to representations, and conjugation
acts on it as a monoid.
-/

open Matrix
open scoped MatrixGroups

namespace Port.CharacterVariety

universe u v

variable {G : Type u} [Group G] {R : Type v} [CommRing R] [Algebra ℂ R]

theorem representationRing_algHom_ext {f f' : representationRing G →ₐ[ℂ] R}
    (h : ∀ g i j, f (universalMatrix G g i j) = f' (universalMatrix G g i j)) : f = f' :=
  Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun x => h x.1 x.2.1 x.2.2)

/-- Homomorphisms out of the representation algebra correspond to representations: one composes
the universal representation with the homomorphism. -/
noncomputable def representationEquiv :
    (representationRing G →ₐ[ℂ] R) ≃ (G →* SL(2, R)) where
  toFun f := (Matrix.SpecialLinearGroup.map (f : representationRing G →+* R)).comp
    (universalRepresentation G)
  invFun := evalRepresentation
  left_inv f := representationRing_algHom_ext fun g i j =>
      evalRepresentation_universalMatrix _ g i j
  right_inv ρ := by
    ext g i j
    exact evalRepresentation_universalMatrix ρ g i j

theorem map_universalRepresentation_injective {f f' : representationRing G →ₐ[ℂ] R}
    (h : ∀ g, Matrix.SpecialLinearGroup.map (f : representationRing G →+* R)
        (universalRepresentation G g) =
      Matrix.SpecialLinearGroup.map (f' : representationRing G →+* R)
        (universalRepresentation G g)) : f = f' :=
  representationEquiv.injective (MonoidHom.ext h)

theorem map_comp_apply {S T : Type*} [CommRing S] [Algebra ℂ S] [CommRing T] [Algebra ℂ T]
    (f : S →ₐ[ℂ] R) (f' : T →ₐ[ℂ] S) (A : SL(2, T)) :
    Matrix.SpecialLinearGroup.map (f.comp f' : T →+* R) A =
      Matrix.SpecialLinearGroup.map (f : S →+* R)
        (Matrix.SpecialLinearGroup.map (f' : T →+* S) A) :=
  rfl

end Port.CharacterVariety
