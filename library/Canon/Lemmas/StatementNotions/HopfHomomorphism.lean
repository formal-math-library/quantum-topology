/-
Homomorphisms of affine group schemes: comodules, inversion and conjugation.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Basic
import Canon.RingTheory.HopfAlgebra.PointDerivation

/-!
# Homomorphisms of affine group schemes

A homomorphism `Spec H' → Spec H` of affine group schemes is a homomorphism `φ : H → H'` of
bialgebras.  A representation of `Spec H` is one of `Spec H'` along it, and on the `k`-points it
commutes with inversion and with conjugation.

## Main definitions

* `StatementNotions.corestrict φ P`: a comodule along a homomorphism of coalgebras.

## Main results

* `StatementNotions.pointInv_comp`: inversion.
* `StatementNotions.apply_pointConjugation`: conjugation.
-/

noncomputable section

open TensorProduct HopfAlgebra

namespace StatementNotions

section Comodule

variable {k C D M : Type*} [CommSemiring k] [AddCommMonoid C] [Module k C] [Coalgebra k C]
  [AddCommMonoid D] [Module k D] [Coalgebra k D] [AddCommMonoid M] [Module k M]

/-- A comodule over `C` as one over `D`, along a homomorphism of coalgebras. -/
def corestrict (φ : C →ₗc[k] D) (P : RightComodule k C M) : RightComodule k D M where
  coact := φ.toLinearMap.lTensor M ∘ₗ P.coact
  coassoc := by
    have key : ∀ z : M ⊗[k] C, TensorProduct.assoc k M D D
        ((φ.toLinearMap.lTensor M ∘ₗ P.coact).rTensor D (φ.toLinearMap.lTensor M z)) =
          (TensorProduct.map φ.toLinearMap φ.toLinearMap).lTensor M
            (TensorProduct.assoc k M C C (P.coact.rTensor C z)) := fun z ↦ by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [map_add, hu, hv]
      | tmul b f =>
        simp only [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, LinearMap.comp_apply]
        induction P.coact b using TensorProduct.induction_on with
        | zero => simp
        | add u v hu hv => simp only [map_add, TensorProduct.add_tmul, hu, hv]
        | tmul c h => simp
    refine LinearMap.ext fun m ↦ (key (P.coact m)).trans ?_
    rw [show TensorProduct.assoc k M C C (P.coact.rTensor C (P.coact m)) =
      (Coalgebra.comul (R := k) (A := C)).lTensor M (P.coact m) from
        LinearMap.congr_fun P.coassoc m]
    simp only [LinearMap.comp_apply, ← LinearMap.lTensor_comp_apply]
    rw [φ.map_comp_comul]
  coact_counit := by
    refine Eq.trans ?_ P.coact_counit
    rw [← LinearMap.comp_assoc (P.coact), ← LinearMap.lTensor_comp, φ.counit_comp]

/-- A form acts through the homomorphism as its pullback does. -/
theorem formAction_corestrict (φ : C →ₗc[k] D) (P : RightComodule k C M) (ψ : D →ₗ[k] k) :
    (corestrict φ P).formAction ψ = P.formAction (ψ ∘ₗ φ.toLinearMap) :=
  LinearMap.ext fun m ↦ by
    simp only [RightComodule.formAction_apply, LinearMap.lTensor_comp_apply]
    rfl

end Comodule

variable {k : Type*} [CommRing k] {H H' : Type*} [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H']

/-- A homomorphism of affine group schemes commutes with inversion. -/
theorem pointInv_comp (φ : H →ₐc[k] H') (g : H' →ₐ[k] k) :
    pointInv (g.comp (φ : H →ₐ[k] H')) = (pointInv g).comp (φ : H →ₐ[k] H') := by
  refine WithConv.toConv_injective (eq_inv_of_mul_eq_one_right ?_).symm
  refine WithConv.ofConv_injective ((AlgHom.convMul_comp_bialgHom_distrib _ _ φ).symm.trans ?_)
  refine (congrArg (fun u : WithConv (H' →ₐ[k] k) ↦ u.ofConv.comp (φ : H →ₐ[k] H'))
    (mul_inv_cancel (WithConv.toConv g))).trans ?_
  exact AlgHom.ext fun f ↦ congrArg (algebraMap k k) (CoalgHomClass.counit_comp_apply φ f)

/-- A homomorphism of affine group schemes intertwines conjugations: the conjugate of a pulled
back function by a point is the pullback of its conjugate by the image of the point. -/
theorem apply_pointConjugation (φ : H →ₐc[k] H') (g : H' →ₐ[k] k) (f : H) :
    φ (pointConjugation (g.comp (φ : H →ₐ[k] H')) f) = pointConjugation g (φ f) := by
  have key : ∀ (h : H' →ₐ[k] k) (f : H), φ (leftShift (h.comp (φ : H →ₐ[k] H')) f) =
      leftShift h (φ f) ∧ φ (rightShift (h.comp (φ : H →ₐ[k] H')) f) = rightShift h (φ f) := by
    intro h f
    simp only [leftShift, rightShift, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply,
      AlgEquiv.coe_toAlgHom, ← CoalgHomClass.map_comp_comul_apply φ f]
    induction Coalgebra.comul (R := k) f using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add]; exact ⟨by rw [hx.1, hy.1], by rw [hx.2, hy.2]⟩
    | tmul a b => simp
  rw [pointConjugation, pointConjugation, AlgHom.comp_apply, AlgHom.comp_apply, (key g _).1,
    pointInv_comp, (key (pointInv g) f).2]

end StatementNotions
