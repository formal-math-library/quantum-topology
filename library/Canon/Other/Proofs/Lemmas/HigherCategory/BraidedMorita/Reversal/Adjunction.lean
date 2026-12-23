import Canon.Other.Proofs.HigherCategory.BraidedMorita.BimoduleAdjunction
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BraidedFusion.OppositeMultifusion
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Reversal.Zigzag

/-!
# Adjunctions of centred bimodules under reversal

A left adjoint of the reversed bimodule gives, reversed, a right adjoint of the bimodule. So
statements about one kind of adjoint for every centred bimodule give the other kind.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Proposition 5.19.
-/

open CategoryTheory Limits MonoidalCategory

namespace Canon

universe w v u

attribute [local instance] monoidalOppositePreadditive monoidalOppositeLinear
  monoidalOppositeMonoidalPreadditive monoidalOppositeMonoidalLinear

variable {k : Type w} [CommRing k] {A B : BraidedTensorCat.{w, v, u} k} {C D : CentralAlgebra A B}
  {M : CenteredBimodule C D} {N : CenteredBimodule C.mop D.mop}

/-- An adjunction with the reversed bimodule on the right gives one with the bimodule on the
left. -/
noncomputable def CenteredBimoduleAdjunction.unmop (h : CenteredBimoduleAdjunction N M.mop) :
    CenteredBimoduleAdjunction M N.unmop :=
  haveI : ∀ X : C.carrierᴹᵒᵖ, PreservesFiniteColimits (tensorLeft X) :=
    C.toTensorCat.mop.preservesFiniteColimits_tensorLeft
  haveI : ∀ X : C.carrierᴹᵒᵖ, PreservesFiniteColimits (tensorRight X) :=
    C.toTensorCat.mop.preservesFiniteColimits_tensorRight
  haveI : ∀ X : D.carrierᴹᵒᵖ, PreservesFiniteColimits (tensorLeft X) :=
    D.toTensorCat.mop.preservesFiniteColimits_tensorLeft
  haveI : ∀ X : D.carrierᴹᵒᵖ, PreservesFiniteColimits (tensorRight X) :=
    D.toTensorCat.mop.preservesFiniteColimits_tensorRight
  { unitTarget := h.unitTarget.unmop
    counitSource := h.counitSource.unmop
    unitBalanced := BimoduleBalancedFunctor.flip (C := C.carrier) (D := D.carrier) (E := C.carrier)
      (M := M.carrier) (N := N.unmop.carrier) (P := h.unitTarget.unmop.carrier) h.unitBalanced
    unitBalanced_universal := BalancedFunctor.IsBalancedDeligneKellyProduct.flip
      (D := D.carrier) (M := M.carrier) (N := N.unmop.carrier) h.unitBalanced_universal
    unitBalanced_left := BimoduleBalancedFunctor.CarriesCentering.flip
      (η := M.centeredLeft) (η' := N.unmop.centeredLeft) (θ := h.unitTarget.unmop.centeredLeft)
      h.unitBalanced_right
    unitBalanced_right := BimoduleBalancedFunctor.CarriesCentering.flip
      (η := M.centeredRight) (η' := N.unmop.centeredRight)
      (θ := h.unitTarget.unmop.centeredRight) h.unitBalanced_left
    counitBalanced := BimoduleBalancedFunctor.flip (C := D.carrier) (D := C.carrier)
      (E := D.carrier) (M := N.unmop.carrier) (N := M.carrier)
      (P := h.counitSource.unmop.carrier) h.counitBalanced
    counitBalanced_universal := BalancedFunctor.IsBalancedDeligneKellyProduct.flip
      (D := C.carrier) (M := N.unmop.carrier) (N := M.carrier) h.counitBalanced_universal
    counitBalanced_left := BimoduleBalancedFunctor.CarriesCentering.flip
      (η := N.unmop.centeredLeft) (η' := M.centeredLeft)
      (θ := h.counitSource.unmop.centeredLeft) h.counitBalanced_right
    counitBalanced_right := BimoduleBalancedFunctor.CarriesCentering.flip
      (η := N.unmop.centeredRight) (η' := M.centeredRight)
      (θ := h.counitSource.unmop.centeredRight) h.counitBalanced_left
    unit := CenteredBimodule.Hom.ofOppositeUnit (P := h.unitTarget.unmop) h.unit
    counit := CenteredBimodule.Hom.ofOppositeCounit (P := h.counitSource.unmop) h.counit
    left_triangle := by
      obtain ⟨z, hz⟩ := h.right_triangle
      exact ⟨BimoduleZigzagRightData.flip (C := C.carrier) (D := D.carrier) (M := M.carrier)
        (N := N.unmop.carrier) (P := h.unitTarget.unmop.carrier)
        (Q := h.counitSource.unmop.carrier) z,
        hz.cocontinuousLinear_right, hz.cocontinuousLinear_left⟩
    right_triangle := by
      obtain ⟨z, hz⟩ := h.left_triangle
      exact ⟨BimoduleZigzagLeftData.flip (C := C.carrier) (D := D.carrier) (M := M.carrier)
        (N := N.unmop.carrier) (P := h.unitTarget.unmop.carrier)
        (Q := h.counitSource.unmop.carrier) z,
        hz.cocontinuousLinear_right, hz.cocontinuousLinear_left⟩ }

/-- A functor out of the identity of the opposite stays compact-preserving under reversal. -/
theorem CenteredBimodule.Hom.isCompactPreserving_ofOppositeUnit {P : CenteredBimodule C C}
    (G : Hom C.mop.identityBimodule P.mop) (hG : IsCompactPreserving G.functor.toFunctor) :
    IsCompactPreserving (ofOppositeUnit G).functor.toFunctor := fun X hX ↦
  hG (MonoidalOpposite.mop X) <| by
    have : Fact (Cardinal.aleph0.{v}).IsRegular := Cardinal.fact_isRegular_aleph0
    have : IsCardinalPresentable (C := C.carrier) X Cardinal.aleph0.{v} := hX
    exact isCardinalPresentable_of_equivalence (C := C.carrier) X Cardinal.aleph0.{v}
      (MonoidalOpposite.mopEquiv C.carrier)

/-- A functor into the identity of the opposite stays compact-preserving under reversal. -/
theorem CenteredBimodule.Hom.isCompactPreserving_ofOppositeCounit {P : CenteredBimodule C C}
    (G : Hom P.mop C.mop.identityBimodule) (hG : IsCompactPreserving G.functor.toFunctor) :
    IsCompactPreserving (ofOppositeCounit G).functor.toFunctor := fun X hX ↦ by
  have : Fact (Cardinal.aleph0.{v}).IsRegular := Cardinal.fact_isRegular_aleph0
  have : IsCardinalPresentable (C := C.carrierᴹᵒᵖ) (G.functor.toFunctor.obj X)
      Cardinal.aleph0.{v} := hG X hX
  exact isCardinalPresentable_of_equivalence (C := C.carrierᴹᵒᵖ) (G.functor.toFunctor.obj X)
      Cardinal.aleph0.{v}
    (MonoidalOpposite.mopEquiv C.carrier).symm

end Canon
