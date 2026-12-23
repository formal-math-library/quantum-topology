import Canon.ClassicalLanglands.AdjointRepresentation
import Canon.Lemmas.StatementNotions.AmpleGeneratorProduct.SpecialLinear
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.HopfAlgebra.TensorProduct

/-!
# A disconnected group with simple Lie algebra

The product of a group with simple Lie algebra and the group of square roots of one has the same Lie
algebra, but its functions are no domain.

## Main results

* `StatementNotions.isSimple_squareRootFunctions`
* `StatementNotions.not_isDomain_squareRootFunctions`
-/

universe u

open HopfAlgebra TensorProduct

namespace StatementNotions

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]

variable (k A) in
/-- The functions on the product with the group of square roots of one. -/
abbrev SquareRootFunctions : Type u := A ⊗[k] AddMonoidAlgebra k (ZMod 2)

/-- The product is of finite type. -/
theorem finiteType_squareRootFunctions [Algebra.FiniteType k A] :
    Algebra.FiniteType k (SquareRootFunctions k A) :=
  .trans (S := A) ‹_› (Algebra.FiniteType.baseChange A)

/-- Group-like functions on the group of square roots of one have square one. -/
theorem tmul_single_mul_self (n : ZMod 2) : (1 ⊗ₜ AddMonoidAlgebra.single n 1 :
    SquareRootFunctions k A) * 1 ⊗ₜ AddMonoidAlgebra.single n 1 = 1 := by
  have hn : n + n = 0 := CharTwo.add_self_eq_zero n
  rw [Algebra.TensorProduct.tmul_mul_tmul, AddMonoidAlgebra.single_mul_single, mul_one, mul_one, hn]
  rfl

/-- The Lie algebra of the product is that of the first factor. -/
theorem isSimple_squareRootFunctions [NeZero (2 : k)]
    (h : LieAlgebra.IsSimple k (PointDerivation k A)) :
    LieAlgebra.IsSimple k (PointDerivation k (SquareRootFunctions k A)) := by
  let i : A →ₐc[k] SquareRootFunctions k A :=
    (Bialgebra.TensorProduct.map (.id k A) (Bialgebra.unitBialgHom k _)).comp
      (Bialgebra.TensorProduct.rid k k A).symm
  let q : SquareRootFunctions k A →ₐc[k] A := (Bialgebra.TensorProduct.rid k k A : _ →ₐc[k] A).comp
    (Bialgebra.TensorProduct.map (.id k A) (Bialgebra.counitBialgHom k _))
  have hi (a : A) : i a = a ⊗ₜ 1 := by
    simp [i]
  have hq (a : A) : q (i a) = a := by
    rw [hi]
    simp [q]
  refine LieAlgebra.isSimple_of_lieEquiv (LieEquiv.ofBijective (PointDerivation.map i)
    ⟨(injective_iff_map_eq_zero _).2 fun D hD => PointDerivation.ext fun x => ?_,
      fun ξ => ⟨PointDerivation.map q ξ, PointDerivation.ext fun a =>
        congrArg (PointDerivation.toForm k A ξ) (hq a)⟩⟩) h
  have h₁ (a : A) : PointDerivation.toForm k _ D (a ⊗ₜ 1) = 0 := by
    rw [← hi, ← PointDerivation.toForm_map, hD]
    simp
  have h₂ (n : ZMod 2) :
      PointDerivation.toForm k _ D (1 ⊗ₜ[k] (AddMonoidAlgebra.single n 1)) = 0 := by
    have h := PointDerivation.toForm_mul D (1 ⊗ₜ[k] AddMonoidAlgebra.single n 1)
      (1 ⊗ₜ[k] AddMonoidAlgebra.single n 1)
    rw [tmul_single_mul_self, PointDerivation.toForm_one] at h
    simpa [← two_mul, two_ne_zero' k] using h
  have h₃ (f : AddMonoidAlgebra k (ZMod 2)) : PointDerivation.toForm k _ D (1 ⊗ₜ f) = 0 := by
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add f g hf hg => rw [tmul_add, map_add, hf, hg, add_zero]
    | single n c =>
      rw [show AddMonoidAlgebra.single n c = c • AddMonoidAlgebra.single n 1 by simp, tmul_smul,
        map_smul, h₂, smul_zero]
  rw [map_zero, LinearMap.zero_apply]
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy, add_zero]
  | tmul a f =>
    rw [show a ⊗ₜ[k] f = a ⊗ₜ[k] 1 * 1 ⊗ₜ[k] f by simp, PointDerivation.toForm_mul, h₁, h₃,
      mul_zero, zero_mul, add_zero]

/-- The functions on the product are no domain. -/
theorem not_isDomain_squareRootFunctions : ¬ IsDomain (SquareRootFunctions k A) := fun _ => by
  let g : AddMonoidAlgebra k (ZMod 2) := .single 1 1
  let q : SquareRootFunctions k A →ₗ[k] AddMonoidAlgebra k (ZMod 2) :=
    (TensorProduct.lid k _).toLinearMap ∘ₗ (Coalgebra.counit (R := k) (A := A)).rTensor _
  have hg := tmul_single_mul_self (k := k) (A := A) 1
  have h : g = 1 ∨ g = -1 := (mul_self_eq_one_iff.1 hg).imp
    (fun h => by simpa [q, Algebra.TensorProduct.one_def] using congrArg q h)
    fun h => by simpa [q, Algebra.TensorProduct.one_def] using congrArg q h
  rcases h with h | h <;>
    simpa [g, AddMonoidAlgebra.one_def] using congrArg (fun f => f.coeff 1) h

end StatementNotions
