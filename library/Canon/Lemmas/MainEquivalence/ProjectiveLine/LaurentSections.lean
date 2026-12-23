import Canon.Lemmas.MainEquivalence.ProjectiveLine.InverseImageSections
import Canon.Lemmas.MainEquivalence.ProjectiveLine.LaurentPair
import Canon.Lemmas.MainEquivalence.ProjectiveLine.PuncturedLine

/-!
# Sections over the product with a punctured line

A Laurent polynomial whose derivative is zero is constant, and each one is uniquely the sum of a
multiple of the inverse of the variable and of a derivative. The same holds for the sections of
inverse images of modules over the operators.

## Main results

* `SatakeTheory.CoarseFunctor.Spencer.smul_inverseImage_eq`: operators linear over the source.
* `DerivedGeometry.isPuncturedPullback_laurent`: inverse images to Laurent polynomials.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.SmoothCrystals
open scoped TensorProduct

namespace SatakeTheory.CoarseFunctor.Spencer

attribute [local instance] functionsModule

variable {k R S : Type u} [CommRing k] [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
  [Algebra R S] [IsScalarTower k R S] [∀ n, Module.Finite R (PrincipalParts k R n)]
  [∀ n, Module.Projective R (PrincipalParts k R n)] {M : ModuleCat.{u} (differentialOperators k R)}

/-- **An operator that is linear over the source** acts on the inverse image through functions. -/
theorem smul_inverseImage_eq {Q : differentialOperators k S} {δ : S →ₗ[R] S}
    (h : ∀ s, Q.1 s = δ s) (x : (inverseImage k R S).obj M) : Q • x = δ.rTensor M x := by
  change inducedAction M (mulOperator_smul M) Q x = _
  change S ⊗[R] M at x
  induction x with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul s m =>
    rw [inducedAction_tmul, LinearMap.rTensor_tmul,
      show postcompose k R S Q (s ⊗ₜ[R] oneOperator k R) = δ s ⊗ₜ[R] oneOperator k R from
        transfer_ext fun r => by
          rw [contract_postcompose, contractOn_tmul, contractOn_tmul]
          exact (h _).trans (δ.map_smul _ _)]
    exact congrArg (δ s ⊗ₜ[R] ·) (one_smul (differentialOperators k R) m)

/-- **Inverse images along an algebra with residues.** -/
theorem isPuncturedPullback_toInverseImage {d : differentialOperators k S} {s : S}
    {δ h : S →ₗ[R] S} {ε ρ : S →ₗ[R] R} (hd : ∀ b, d.1 b = δ b)
    (h₁ : ∀ b, h (δ b) + algebraMap R S (ε b) = b) (h₂ : ∀ b, ρ b • s + δ (h b) = b)
    (h₃ : ∀ b, ρ (δ b) = 0) (h₄ : ρ s = 1) :
    IsPuncturedPullback d (mulOperator s) (toInverseImage S M) := by
  let r (f : S →ₗ[R] R) : S ⊗[R] M →ₗ[R] M := (TensorProduct.lid R M).toLinearMap ∘ₗ f.rTensor M
  have e₁ (x : S ⊗[R] M) : h.rTensor M (δ.rTensor M x) + 1 ⊗ₜ r ε x = x := by
    induction x with
    | zero => simp
    | add x y hx hy =>
      conv_rhs => rw [← hx, ← hy]
      simp only [map_add, TensorProduct.tmul_add]
      abel
    | tmul b m =>
      conv_rhs => rw [← h₁ b]
      simp [r, TensorProduct.add_tmul, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  have e₂ (x : S ⊗[R] M) : s ⊗ₜ r ρ x + δ.rTensor M (h.rTensor M x) = x := by
    induction x with
    | zero => simp
    | add x y hx hy =>
      conv_rhs => rw [← hx, ← hy]
      simp only [map_add, TensorProduct.tmul_add]
      abel
    | tmul b m =>
      conv_rhs => rw [← h₂ b]
      simp [r, TensorProduct.add_tmul, TensorProduct.smul_tmul]
  have e₃ (x : S ⊗[R] M) : r ρ (δ.rTensor M x) = 0 := by
    induction x with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
    | tmul b m => simp [r, h₃]
  have e₄ (m : M) : r ρ (s ⊗ₜ m) = m := by simp [r, h₄]
  refine ⟨fun y hy => ⟨r ε y, ?_⟩, fun y => ⟨r ρ y, h.rTensor M y, ?_⟩, fun m z hm => ?_⟩
  · have h0 : δ.rTensor M y = 0 := (smul_inverseImage_eq hd y).symm.trans hy
    have h5 := e₁ y
    rwa [h0, map_zero, zero_add] at h5
  · exact (congrArg₂ (· + ·) (mulOperator_smul_toInverseImage s _)
      (smul_inverseImage_eq hd _)).trans (e₂ y)
  · rw [mulOperator_smul_toInverseImage, smul_inverseImage_eq hd] at hm
    exact (e₄ m).symm.trans ((congrArg (r ρ) hm).trans (e₃ z))

end SatakeTheory.CoarseFunctor.Spencer

namespace DerivedGeometry

open Polynomial LaurentPolynomial SatakeTheory.CoarseFunctor.Spencer

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] {f₀ f₁ : R[X] →ₐ[k] R[T;T⁻¹]}
  (h : IsLaurentPair f₀ f₁) (hf : ∀ p, f₀ p = toLaurent p)

include hf

/-- **The derivative of Laurent polynomials.** -/
theorem extendAlong_derivativeOperator_single (n : ℤ) (a : R) :
    (extendAlong f₀ h.formallyEtale (derivativeOperator k R)).1 (.single n a) =
      .single (n - 1) (n * a) := by
  let d := extendAlong f₀ h.formallyEtale (derivativeOperator k R)
  have hT (n : ℤ) (a : R) : d.1 (.single (n + 1) a) = T 1 * d.1 (.single n a) + .single n a := by
    have h1 := congrArg (extendAlong f₀ h.formallyEtale) (derivativeOperator_mul (k := k) (R := R))
    rw [map_mul, map_add, map_mul, map_one, extendAlong_mulOperator, hf, toLaurent_X] at h1
    have h2 : d.1 (T 1 * .single n a) = T 1 * d.1 (.single n a) + .single n a :=
      congrArg (fun P => P.1 (.single n a)) h1
    rwa [T, AddMonoidAlgebra.single_mul_single, one_mul, add_comm (1 : ℤ)] at h2
  change d.1 _ = _
  induction n using Int.induction_on with
  | zero =>
    have h1 := extendAlong_apply f₀ h.formallyEtale (derivativeOperator k R) (Polynomial.C a)
    rw [hf, toLaurent_C] at h1
    refine h1.trans ((congrArg f₀ derivative_C).trans ?_)
    rw [map_zero, Int.cast_zero, zero_mul, AddMonoidAlgebra.single_zero]
  | succ n ih =>
    rw [hT, ih, T, AddMonoidAlgebra.single_mul_single, one_mul, add_sub_cancel,
      add_sub_cancel_right, ← AddMonoidAlgebra.single_add, Int.cast_add, Int.cast_one, add_mul,
      one_mul]
  | pred n ih =>
    have h1 := hT (-n - 1) a
    rw [sub_add_cancel, ih] at h1
    refine (isUnit_T 1).mul_left_cancel (Eq.trans (eq_sub_of_add_eq h1.symm) ?_)
    rw [T, AddMonoidAlgebra.single_mul_single, one_mul, add_sub_cancel,
      ← AddMonoidAlgebra.single_sub, Int.cast_sub, Int.cast_one, sub_mul, one_mul]

/-- **Sections over the product with a punctured line** that are pulled back are the horizontal
ones, and their multiples by the inverse of the coordinate are a complement of the derivatives. -/
theorem isPuncturedPullback_laurent [CharZero k] [∀ n, Module.Finite R (PrincipalParts k R n)]
    [∀ n, Module.Projective R (PrincipalParts k R n)] [i : Algebra R R[T;T⁻¹]]
    [IsScalarTower k R R[T;T⁻¹]] (hi : ∀ r, algebraMap R R[T;T⁻¹] r = LaurentPolynomial.C r)
    (M : ModuleCat.{u} (differentialOperators k R)) :
    IsPuncturedPullback (extendAlong f₀ h.formallyEtale (derivativeOperator k R))
      (mulOperator (f₁ X)) (toInverseImage R[T;T⁻¹] M) := by
  obtain rfl : i = AddMonoidAlgebra.algebra := Algebra.algebra_ext _ _ hi
  have h1 : f₁ X = T (-1) := (isUnit_T 1).mul_left_cancel (by
    rw [← toLaurent_X, ← hf, h.apply_X, hf, toLaurent_X, ← T_add, add_neg_cancel, T_zero])
  rw [h1]
  let b := AddMonoidAlgebra.basis ℤ R
  have hb (n : ℤ) (a : R) : a • b n = (.single n a : R[T;T⁻¹]) := by
    change a • (.single n 1 : R[T;T⁻¹]) = _
    rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  let δ := b.constr R fun n => (.single (n - 1) n : R[T;T⁻¹])
  let η := b.constr R fun n => (.single (n + 1) (algebraMap k R (n + 1)⁻¹) : R[T;T⁻¹])
  have hδ (n : ℤ) (a : R) : δ (.single n a) = .single (n - 1) (n * a) := by
    rw [← hb, map_smul, b.constr_basis, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_comm]
  have hη (n : ℤ) (a : R) : η (.single n a) = .single (n + 1) (algebraMap k R (n + 1)⁻¹ * a) := by
    rw [← hb, map_smul, b.constr_basis, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_comm]
  refine isPuncturedPullback_toInverseImage (δ := δ) (h := η) (ε := b.coord 0) (ρ := b.coord (-1))
    (fun x => ?_) (LinearMap.congr_fun (b.ext fun n => ?_ :
      η ∘ₗ δ + Algebra.linearMap R R[T;T⁻¹] ∘ₗ b.coord 0 = LinearMap.id))
    (LinearMap.congr_fun (b.ext fun n => ?_ :
      (b.coord (-1)).smulRight (T (-1)) + δ ∘ₗ η = LinearMap.id))
    (LinearMap.congr_fun (b.ext fun n => ?_ : b.coord (-1) ∘ₗ δ = 0)) ?_
  · induction x using LaurentPolynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | C_mul_T n a => rw [← single_eq_C_mul_T, extendAlong_derivativeOperator_single h hf, hδ]
  · change η (δ (.single n 1)) + algebraMap R R[T;T⁻¹] (b.repr (b n) 0) = .single n 1
    rw [hδ, hη, b.repr_self, Finsupp.single_apply, sub_add_cancel]
    obtain rfl | hn := eq_or_ne n 0
    · rw [if_pos rfl, map_one, Int.cast_zero, zero_mul, mul_zero, AddMonoidAlgebra.single_zero,
        zero_add]
      rfl
    · rw [if_neg hn, map_zero, add_zero, Int.cast_sub, Int.cast_one, sub_add_cancel, mul_one,
        ← map_intCast (algebraMap k R), ← map_mul, inv_mul_cancel₀ (Int.cast_ne_zero.2 hn), map_one]
  · change b.repr (b n) (-1) • T (-1) + δ (η (.single n 1)) = .single n 1
    rw [hη, hδ, b.repr_self, Finsupp.single_apply, add_sub_cancel_right]
    obtain rfl | hn := eq_or_ne n (-1)
    · rw [if_pos rfl, one_smul, neg_add_cancel, Int.cast_zero, zero_mul,
        AddMonoidAlgebra.single_zero, add_zero]
      rfl
    · have hn' : (n + 1 : k) ≠ 0 := by exact_mod_cast fun h => hn (eq_neg_of_add_eq_zero_left h)
      rw [if_neg hn, zero_smul, zero_add, mul_one, ← map_intCast (algebraMap k R), ← map_mul,
        Int.cast_add, Int.cast_one, mul_inv_cancel₀ hn', map_one]
  · change (δ (.single n 1)).coeff (-1) = 0
    rw [hδ, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · rw [show n = 0 by lia, Int.cast_zero, zero_mul]
    · rfl
  · change b.repr (b (-1)) (-1) = 1
    rw [b.repr_self, Finsupp.single_eq_same]

end DerivedGeometry

end
