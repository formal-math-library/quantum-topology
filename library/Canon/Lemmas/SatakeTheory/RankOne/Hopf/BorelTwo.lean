import Canon.Lemmas.Hopf.GeometricPoints

/-!
# The group of upper triangular `2 × 2` matrices as an affine group scheme

The group `B` of the invertible upper triangular matrices `(a, b; 0, d)` is a connected
solvable affine group scheme that is not commutative. Its ring of functions is
`k[a, b, d, (a d)⁻¹]` with `Δ a = a ⊗ a`, `Δ b = a ⊗ b + b ⊗ d`, `Δ d = d ⊗ d`.
-/

open scoped TensorProduct LaurentPolynomial Polynomial commutatorElement
open WithConv

noncomputable section

namespace SatakeTheory.RankOne.BorelTwo

section Kernel

variable (k : Type*) [Field k] {A : Type*} [CommRing A] [HopfAlgebra k A]
  {B : Type*} [CommRing B] [Algebra k B]

/-- The kernel of an algebra map `f` out of a commutative Hopf algebra is a Hopf ideal as soon
as the comultiplication, the counit and the antipode pass through `f`. -/
theorem isHopfIdeal_ker (f : A →ₐ[k] B) (δ : B →ₐ[k] B ⊗[k] B)
    (hδ : (Algebra.TensorProduct.map f f).comp (Bialgebra.comulAlgHom k A) = δ.comp f)
    (ε : B →ₐ[k] k) (hε : ε.comp f = Bialgebra.counitAlgHom k A)
    (s : B →ₐ[k] B) (hs : f.comp (HopfAlgebra.antipodeAlgHom k A) = s.comp f) :
    (RingHom.ker f).IsHopfIdeal k := by
  set I : Submodule k A := (RingHom.ker f).restrictScalars k with hI
  have hle : I ≤ LinearMap.ker f.toLinearMap := fun x hx => hx
  have hinj : Function.Injective (I.liftQ f.toLinearMap hle) := by
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.ker_liftQ_eq_bot _ _ _ fun x hx => hx
  refine { counit_eq_zero := fun x hx => ?_, map_mkQ_comul_eq_zero := fun x hx => ?_,
           antipode_mem := fun x hx => ?_ }
  · have h1 := congrArg (fun g : A →ₐ[k] k => g x) hε
    have hx' : f x = 0 := hx
    change ε (f x) = Coalgebra.counit (R := k) x at h1
    rw [← h1, hx', map_zero]
  · apply TensorProduct.map_injective_of_flat_flat _ _ hinj hinj
    rw [map_zero, ← LinearMap.comp_apply, ← TensorProduct.map_comp, Submodule.liftQ_mkQ]
    have h1 := congrArg (fun g : A →ₐ[k] B ⊗[k] B => g x) hδ
    have hx' : f x = 0 := hx
    change Algebra.TensorProduct.map f f (Coalgebra.comul (R := k) x) = δ (f x) at h1
    rw [hx', map_zero] at h1
    exact h1
  · have h1 := congrArg (fun g : A →ₐ[k] B => g x) hs
    have hx' : f x = 0 := hx
    change f (HopfAlgebra.antipode k x) = s (f x) at h1
    rw [hx', map_zero] at h1
    exact h1

end Kernel

end SatakeTheory.RankOne.BorelTwo
