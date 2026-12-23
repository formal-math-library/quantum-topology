import Canon.Lemmas.MainEquivalence.ParabolicComodules.InnerParts
import Canon.Lemmas.MainEquivalence.ParabolicComodules.OpenCell
import Canon.MainEquivalence.HighestFunctions

/-!
# Highest parts of spaces of functions

Let `E` be a space of functions on `N \ G` whose highest part is the space `C` of functions on `M`,
divided by a function `d` that cuts out the open cell `N P`.  The weights of products of functions
in `E` under the two translations by the one-parameter group are ordered.

## Main results

* `MainEquivalence.IsHighestPart.le_of_hasWeight`: the right weight is at most the left weight.
-/

noncomputable section

universe u

open HopfAlgebra PositiveGradedBialgebra SatakeTheory.Parabolic
open LaurentPolynomial (T)
open scoped TensorProduct

namespace MainEquivalence

variable {k H Λ : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]
  {φ : H →ₐc[k] AddMonoidAlgebra k Λ} {l : Λ →+ ℤ}

section Weights

variable {R : Type u} [CommRing R] [Algebra k R]

/-- Left translations by the one-parameter group multiply functions of a left weight. -/
theorem HasLeftWeight.pointHom_mul {n : ℤ} {f : H} (hf : HasLeftWeight φ l n f)
    (x : Points k H (LaurentPolynomial R)) :
    pointHom (oneParameterPoint φ l R * x) f = T n * pointHom x f := by
  have h (z : H ⊗[k] H) : Algebra.TensorProduct.lift (pointHom (oneParameterPoint φ l R))
      (pointHom x) (fun _ _ => Commute.all _ _) z = Algebra.TensorProduct.lift (laurentMap k R)
        (pointHom x) (fun _ _ => Commute.all _ _)
          (((AddMonoidAlgebra.mapDomainBialgHom k l).comp φ : H →ₗ[k] _).rTensor H z) := by
    induction z with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b => simp [pointHom_oneParameterPoint]
  rw [PositiveGradedBialgebra.pointHom_mul, h, hf, Algebra.TensorProduct.lift_tmul,
    laurentMap_single]

/-- Right translations by the one-parameter group multiply functions of a right weight. -/
theorem HasRightWeight.pointHom_mul {n : ℤ} {f : H} (hf : HasRightWeight φ l n f)
    (x : Points k H (LaurentPolynomial R)) :
    pointHom (x * oneParameterPoint φ l R) f = pointHom x f * T n := by
  have h (z : H ⊗[k] H) : Algebra.TensorProduct.lift (pointHom x)
      (pointHom (oneParameterPoint φ l R)) (fun _ _ => Commute.all _ _) z =
        Algebra.TensorProduct.lift (pointHom x) (laurentMap k R) (fun _ _ => Commute.all _ _)
          (((AddMonoidAlgebra.mapDomainBialgHom k l).comp φ : H →ₗ[k] _).lTensor H z) := by
    induction z with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b => simp [pointHom_oneParameterPoint]
  rw [PositiveGradedBialgebra.pointHom_mul, h, hf, Algebra.TensorProduct.lift_tmul,
    laurentMap_single]

/-- The parts of a function with weights on both sides. -/
theorem innerPart_of_hasWeight {n i : ℤ} {f : H} (hn : HasLeftWeight φ l n f)
    (hi : HasRightWeight φ l i f) : innerPart φ l (n - i) f = f := by
  have h : pointHom (orbit (innerAction φ) l (universalPoint k H)) f =
      LaurentPolynomial.C f * T (n - i) := by
    let t := oneParameterPoint φ l H
    let g := pointsMap k H (IsScalarTower.toAlgHom k H (LaurentPolynomial H)) (universalPoint k H)
    have h := hi.pointHom_mul (t * g * t⁻¹)
    rw [inv_mul_cancel_right, hn.pointHom_mul] at h
    refine (LaurentPolynomial.isUnit_T i).mul_left_inj.1 (h.symm.trans ?_)
    rw [mul_assoc, ← LaurentPolynomial.T_add, sub_add_cancel, mul_comm]
    rfl
  change AddMonoidAlgebra.coeff (pointHom (orbit (innerAction φ) l (universalPoint k H)) f) _ = f
  rw [h, ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
    Finsupp.single_eq_same]

end Weights

variable {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]
  {π : H →ₐc[k] A} {ι : A →ₐc[k] B} {ρ : B →ₐc[k] A} {ζ : B →ₐc[k] AddMonoidAlgebra k ℤ} {d : H}
  {g : GroupLike k (ParabolicFunctions φ l)} {E : Submodule k H} {C : Submodule k B}

/-- Products of functions in a space with a highest part, on the open cell. -/
theorem IsHighestPart.cellHom_eq (h : IsHighestPart φ l π ι ρ d E C) {m : ℕ} {f : H}
    (hf : f ∈ E ^ m) : cellHom φ l f = 1 ⊗ₜ[k] Ideal.Quotient.mk _ f := by
  let S := AlgHom.equalizer (cellHom φ l) (Algebra.TensorProduct.includeRight.comp
    (Ideal.Quotient.mkₐ k (attractorIdeal (innerAction φ) l)))
  have hE : E ≤ S.toSubmodule := fun f hf => cellHom_of_forall fun hu => h.pointHom_mul hf hu
  have hS (m : ℕ) : E ^ m ≤ S.toSubmodule := by
    induction m with
    | zero => exact (pow_zero E).le.trans (Submodule.one_le.2 S.one_mem)
    | succ m ih =>
      rw [pow_succ]
      exact Submodule.mul_le.2 fun a ha b hb => S.mul_mem (ih ha) (hE hb)
  exact hS m hf

/-- The right weight of a function with a highest part is at most the left weight. -/
theorem IsHighestPart.le_of_hasWeight [IsDomain H] (hd : IsCellFunction φ l d g)
    (h : IsHighestPart φ l π ι ρ d E C) {m : ℕ} {f : H} (hf : f ∈ E ^ m) (h₀ : f ≠ 0) {n i : ℤ}
    (hn : HasLeftWeight φ l n f) (hi : HasRightWeight φ l i f) : i ≤ n := by
  by_contra hlt
  refine h₀ (hd.cellHom_injective ?_)
  rw [h.cellHom_eq hf, ← innerPart_of_hasWeight hn hi, mk_innerPart_eq_zero (by omega),
    TensorProduct.tmul_zero, map_zero]

/-- The restriction of a cell function to the attractor is a character. -/
theorem IsCellFunction.isGroupLikeElem (hd : IsCellFunction φ l d g)
    (hD : IsLeviDatum φ l π ι ρ ζ) : IsGroupLikeElem k (π d) := by
  have h := g.2.map (quotientHom (I := attractorIdeal (innerAction φ) l) π hD.ker_eq.ge)
  rw [← hd.mk_eq] at h
  exact h

end MainEquivalence
