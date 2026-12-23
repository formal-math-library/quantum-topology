import Canon.Other.Proofs.FiniteType.Jacobi.MapColour
import Canon.Other.Proofs.Lemmas.FiniteType.Jacobi.Invariance

/-!
# Changing the colours of the legs

A map of colours induces a linear map between spaces of open diagrams, for instance the inclusion
of the space of diagrams with one colour in the space with two.

## Main definitions

* `Canon.FiniteType.OpenJacobiSpace.mapColour`: the induced linear map.
-/

namespace Canon.FiniteType

open JacobiDiagram

variable (R : Type*) [CommRing R] {C C' : Type*}

/-- The linear map of spaces of open diagrams that gives each leg of colour `c` the colour `g c`.
For `g` constant `x` it is the inclusion of `B(x)` in a space of diagrams with more colours.

-/
noncomputable def OpenJacobiSpace.mapColour (g : C → C') :
    OpenJacobiSpace R C →ₗ[R] OpenJacobiSpace R C' :=
  JacobiModule.lift
    (fun D ↦ (JacobiModule.mk (D.1.mapColour g) D.2 : OpenJacobiSpace R C')) fun r hr ↦
    linearCombination_relation_eq_zero isStablePredicate_hasNoClosedComponent
      (fun D ↦ (JacobiModule.mk (D.1.mapColour g) D.2 : OpenJacobiSpace R C'))
      (fun _ _ e ↦ JacobiModule.mk_eq_of_iso _ _ (e.mapColour g))
      (by
        rintro ⟨D, hD⟩ ⟨_, hD'⟩ w rfl
        exact JacobiModule.mk_add_mk_flipVertex (D := D.mapColour g) w hD hD')
      (by
        rintro ⟨D, hD⟩ ⟨_, h₁⟩ ⟨_, h₂⟩ u i w j huw he rfl rfl
        exact JacobiModule.mk_add_mk_ihxCycle (D := D.mapColour g) huw he hD h₁ h₂) r hr

@[simp]
theorem OpenJacobiSpace.mapColour_mk (g : C → C') (D : JacobiDiagram (Skeleton.circles 0) C)
    (h : D.HasNoClosedComponent) :
    OpenJacobiSpace.mapColour R g (JacobiModule.mk D h) =
      (JacobiModule.mk (D.mapColour g) h : OpenJacobiSpace R C') :=
  JacobiModule.lift_mk _ _ D h

end Canon.FiniteType
