import Canon.Lemmas.DerivedGeometry.SmoothDescent.NerveModules
import Canon.Lemmas.LanglandsTheory.RepresentationExistence.SheafClasses
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.FramedModules
import Canon.Lemmas.SatakeTheory.Existence.Representations.Proofs.FirstPower
import Canon.Lemmas.SatakeTheory.Unique.Proofs.RepresentationClass

/-!
# The sheaf of a representation at the torsors

A representation of an affine group gives a sheaf on the classifying stack. Its value at a torsor is
the module of sections of the bundle of the representation on the torsor, that is the equivariant
functions from the torsor to the representation.

## Main results

-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  DerivedGeometry.Frame DerivedGeometry.TrivialTorsors DerivedGeometry.ComoduleTuple HopfAlgebra
  LanglandsStatement
  LanglandsTheory SatakeTheory.RepValue
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open scoped TensorProduct

namespace SatakeTheory.CoarseFunctor

attribute [local instance] DivisionRing.toRatAlgebra

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]

omit [CharZero k] in
/-- Classes linear in a vector that are a basis for one basis of the vectors are so for each. -/
theorem bijective_sum_smul_of_basis {A N W : Type u} [CommRing A] [Algebra k A] [AddCommGroup N]
    [Module A N] [AddCommGroup W] [Module k W] {φ : W →+ N}
    (hφ : ∀ (a : k) v, φ (a • v) = algebraMap k A a • φ v) {d n : ℕ}
    (b : Module.Basis (Fin d) k W) (b' : Module.Basis (Fin n) k W)
    (h : Function.Bijective fun r : Fin d → A => ∑ i, r i • φ (b i)) :
    Function.Bijective fun r : Fin n → A => ∑ i, r i • φ (b' i) := by
  let T : A ⊗[k] W →+ N := scalarExtension (AlgHom.id k A) φ hφ
  have key : ∀ {m : ℕ} (c : Module.Basis (Fin m) k W),
      (fun r : Fin m → A => ∑ i, r i • φ (c i)) =
        T ∘ (Algebra.TensorProduct.basis A c).equivFun.symm := fun c => funext fun r => by
    simp only [Function.comp_apply, Module.Basis.equivFun_symm_apply, map_sum,
      Algebra.TensorProduct.basis_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rfl
  rw [key] at h ⊢
  exact ((Function.Bijective.of_comp_iff T (LinearEquiv.bijective _)).1 h).comp
    (LinearEquiv.bijective _)

end SatakeTheory.CoarseFunctor
