import Canon.Other.Proofs.CharacterVariety.Representation

/-!
# The universal property of the representation algebra

Homomorphisms out of the representation algebra correspond to representations, and conjugation
acts on it as a monoid.
-/

open Matrix
open scoped MatrixGroups

namespace Canon.CharacterVariety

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

theorem map_algebraMap {S : Type*} [CommRing S] [Algebra ℂ S] (f : S →ₐ[ℂ] R) (A : SL(2, ℂ)) :
    Matrix.SpecialLinearGroup.map (f : S →+* R)
      (Matrix.SpecialLinearGroup.map (algebraMap ℂ S) A) =
      Matrix.SpecialLinearGroup.map (algebraMap ℂ R) A := by
  ext i j
  exact f.commutes _

theorem map_comp_apply {S T : Type*} [CommRing S] [Algebra ℂ S] [CommRing T] [Algebra ℂ T]
    (f : S →ₐ[ℂ] R) (f' : T →ₐ[ℂ] S) (A : SL(2, T)) :
    Matrix.SpecialLinearGroup.map (f.comp f' : T →+* R) A =
      Matrix.SpecialLinearGroup.map (f : S →+* R)
        (Matrix.SpecialLinearGroup.map (f' : T →+* S) A) :=
  rfl

variable (G)

theorem map_conjugationAction (A : SL(2, ℂ)) (g : G) :
    Matrix.SpecialLinearGroup.map (conjugationAction G A : _ →+* representationRing G)
        (universalRepresentation G g) =
      Matrix.SpecialLinearGroup.map (algebraMap ℂ (representationRing G)) A *
        universalRepresentation G g *
          (Matrix.SpecialLinearGroup.map (algebraMap ℂ (representationRing G)) A)⁻¹ :=
  map_evalRepresentation _ g

theorem evalRepresentation_conjugationAction (A : SL(2, ℂ)) (σ : G →* SL(2, R)) :
    (evalRepresentation σ).comp (conjugationAction G A) =
      evalRepresentation ((MulAut.conj
        (Matrix.SpecialLinearGroup.map (algebraMap ℂ R) A)).toMonoidHom.comp σ) := by
  refine map_universalRepresentation_injective fun g => ?_
  rw [map_evalRepresentation, map_comp_apply, map_conjugationAction, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  simp only [map_mul, map_inv, map_algebraMap, map_evalRepresentation]

theorem conjugationAction_one :
    conjugationAction G 1 = AlgHom.id ℂ (representationRing G) :=
  map_universalRepresentation_injective fun g => by
    rw [map_conjugationAction, map_one, one_mul, inv_one, mul_one]
    rfl

theorem conjugationAction_mul (A B : SL(2, ℂ)) :
    conjugationAction G (A * B) = (conjugationAction G B).comp (conjugationAction G A) := by
  refine map_universalRepresentation_injective fun g => ?_
  rw [map_comp_apply, map_conjugationAction, map_conjugationAction]
  simp only [map_mul, map_inv, map_algebraMap, map_conjugationAction, mul_inv_rev, mul_assoc]

end Canon.CharacterVariety
