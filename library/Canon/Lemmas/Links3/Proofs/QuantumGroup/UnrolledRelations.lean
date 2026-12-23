import Canon.Bridge.Proofs.CGP.State.SphereAdaptor.Colours
import Canon.Bridge.Proofs.CGP.WeightModuleTensor
import Canon.Lemmas.Links3.Proofs.QuantumGroup.UnrolledHopf

/-!
# The relations of the unrolled quantum group, and its periodicity functor

`Canon.UnrolledQuantumGroup.Rel r` states the defining relations of the restricted unrolled quantum
group of `sl(2)` for five elements of any complex algebra. The official
`QuantumSl2.RestrictedRel ℂ q r`, at `q = exp (π i / r)`, states them for the letters of a free
algebra. The first relations are the images of the official ones under the map of the free algebra
that sends the letters to the five elements; at the letters themselves the two are equal.

The periodicity functor `k ↦ σ^k` takes the values of the official modules
`QuantumGroup.UnrolledSl2.sigmaModule r k`.

## Main results

* `Published3.Links.UnrolledRelations.rel_iff`, `rel_generators`: the relations agree.
* `Published3.Links.UnrolledRelations.nonempty_periodicity_iso`: the functors agree.
-/

noncomputable section

open QuantumSl2 CategoryTheory
open FreeAlgebra (ι)

namespace Published3.Links.UnrolledRelations

/-- The map of the free algebra on the letters `E`, `F`, `K`, `K⁻¹`, `H` that sends the letters to
given elements of a complex algebra. -/
def letters {A : Type*} [Ring A] [Algebra ℂ A] (e f h κ κ' : A) : FreeAlgebra ℂ GeneratorH →ₐ[ℂ] A :=
  FreeAlgebra.lift ℂ fun
    | .E => e
    | .F => f
    | .K => κ
    | .Kinv => κ'
    | .H => h

/-- **The relations.** For five elements of a complex algebra, `a = b` is one of the relations
`Canon.UnrolledQuantumGroup.Rel r` exactly when it is the image of one of the official relations at
`q = exp (π i / r)`. -/
theorem rel_iff (r : ℕ) {A : Type*} [Ring A] [Algebra ℂ A] (e f h κ κ' a b : A) :
    Canon.UnrolledQuantumGroup.Rel r e f h κ κ' a b ↔
      ∃ x y, RestrictedRel ℂ (qRootUnit r) r x y ∧
        letters e f h κ κ' x = a ∧ letters e f h κ κ' y = b := by
  constructor
  · intro H
    cases H
    case K_mul_Kinv => exact ⟨_, _, .kKinv, by simp [letters], by simp⟩
    case Kinv_mul_K => exact ⟨_, _, .kinvK, by simp [letters], by simp⟩
    case H_mul_K => exact ⟨_, _, .hK, by simp [letters], by simp [letters]⟩
    case H_mul_Kinv => exact ⟨_, _, .hKinv, by simp [letters], by simp [letters]⟩
    case H_E => exact ⟨_, _, .hE, by simp [letters], by simp [letters]⟩
    case H_F => exact ⟨_, _, .hF, by simp [letters], by simp [letters]⟩
    case K_E =>
      exact ⟨_, _, .kE, by simp [letters], by rw [map_smul, qRootUnit_sq]; simp [letters]⟩
    case K_F =>
      exact ⟨_, _, .kF, by simp [letters], by rw [map_smul, qRootUnit_inv_sq]; simp [letters]⟩
    case E_F =>
      exact ⟨_, _, .eF, by simp [letters], by rw [map_smul, qRootUnit_sub_inv]; simp [letters]⟩
    case E_pow => exact ⟨_, _, .ePow, by simp [letters], by simp⟩
    case F_pow => exact ⟨_, _, .fPow, by simp [letters], by simp⟩
  · rintro ⟨x, y, H, rfl, rfl⟩
    cases H <;> simp only [map_mul, map_sub, map_neg, map_smul, map_pow, map_one, map_zero, letters,
      FreeAlgebra.lift_ι_apply, qRootUnit_sq, qRootUnit_inv_sq, qRootUnit_sub_inv] <;> constructor

/-- At the letters of the free algebra the relations `Canon.UnrolledQuantumGroup.Rel r` are the
official ones. -/
theorem rel_generators (r : ℕ) :
    Canon.UnrolledQuantumGroup.Rel r (ι ℂ GeneratorH.E) (ι ℂ .F) (ι ℂ .H) (ι ℂ .K) (ι ℂ .Kinv) =
      RestrictedRel ℂ (qRootUnit r) r := by
  have h : letters (ι ℂ GeneratorH.E) (ι ℂ .F) (ι ℂ .H) (ι ℂ .K) (ι ℂ .Kinv) = AlgHom.id ℂ _ :=
    FreeAlgebra.hom_ext (funext fun x => by cases x <;> simp [letters])
  funext a b
  rw [rel_iff, h]
  simp

/-- **The periodicity functor.** It is the functor `k ↦ σ^k` with the official modules `σ^k`,
followed by the isomorphism between the official category of weight modules and the one of the
proof. -/
theorem nonempty_periodicity_iso (r : ℕ) [r.AtLeastTwo] :
    Nonempty (Discrete.functor (QuantumGroup.UnrolledSl2.sigmaModule r) ⋙
      CGP.Bridge.toOtherModule r ≅ Canon.UnrolledWeightModule.periodicity r) :=
  ⟨Discrete.natIso fun k => (CGP.Bridge.nonempty_toOtherObj_sigmaModule k.as).some⟩

end Published3.Links.UnrolledRelations
