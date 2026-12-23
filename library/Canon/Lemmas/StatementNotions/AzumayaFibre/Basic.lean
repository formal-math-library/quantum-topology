/-
The action of a Hopf algebra through an algebra map.
-/
import Canon.Hopf.Integral
import Canon.Lemmas.Hopf.Antipode

/-!
# Inner actions of a Hopf algebra

An algebra map `φ : H → B` from a Hopf algebra lets `H` act on `B` by
`h ▷ b = ∑ φ(h₁) b φ(S h₂)`, so that `φ(h) b = ∑ (h₁ ▷ b) φ(h₂)`.  The invariants of this action
are the elements that commute with the image of `φ`.

## Main definitions and results

* `StatementNotions.innerAct`: the action.
* `StatementNotions.innerAct_mul_apply`: it is an action.
* `StatementNotions.forall_innerAct_eq_iff`: the invariants.
-/

open Coalgebra TensorProduct WithConv

noncomputable section

namespace StatementNotions

variable {k H B : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] [Ring B] [Algebra k B]

/-- The action of a Hopf algebra on an algebra through an algebra map,
`h ▷ b = ∑ φ(h₁) b φ(S h₂)`. -/
def innerAct (φ : H →ₐ[k] B) : H →ₗ[k] Module.End k B :=
  TensorProduct.lift ((LinearMap.mul k (Module.End k B)).compl₁₂
    ((Algebra.lmul k B).toLinearMap ∘ₗ φ.toLinearMap)
    ((LinearMap.mul k B).flip ∘ₗ φ.toLinearMap ∘ₗ HopfAlgebra.antipode k)) ∘ₗ comul

variable (φ : H →ₐ[k] B)

/-- The action in terms of a coproduct. -/
theorem innerAct_apply {h : H} {ι : Type*} {s : Finset ι} {x y : ι → H}
    (hh : ∑ i ∈ s, x i ⊗ₜ[k] y i = comul h) (b : B) :
    innerAct φ h b = ∑ i ∈ s, φ (x i) * b * φ (HopfAlgebra.antipode k (y i)) := by
  simp [innerAct, ← hh, mul_assoc]

/-- The unit acts trivially. -/
theorem innerAct_one (b : B) : innerAct φ 1 b = b := by
  simp [innerAct, Algebra.TensorProduct.one_def]

/-- The action of a product. -/
theorem innerAct_mul_apply (h h' : H) (b : B) :
    innerAct φ (h * h') b = innerAct φ h (innerAct φ h' b) := by
  simp only [innerAct, LinearMap.comp_apply, Bialgebra.comul_mul]
  generalize comul (R := k) h = x
  generalize comul (R := k) h' = y
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [add_mul, map_add, LinearMap.add_apply, hx, hx']
  | tmul x₁ x₂ =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [mul_add, map_add, LinearMap.add_apply, hy, hy']
    | tmul y₁ y₂ => simp [mul_assoc, HopfAlgebra.antipode_mul_antidistrib]

/-- The values of `φ` pass an element through the action. -/
theorem map_mul_eq_sum (h : H) (b : B) :
    φ h * b = ∑ i ∈ (ℛ k h).index, innerAct φ ((ℛ k h).left i) b * φ ((ℛ k h).right i) := by
  have e : toConv ((innerAct φ).flip b) = toConv (LinearMap.mulRight k b ∘ₗ φ.toLinearMap) *
      toConv (φ.toLinearMap ∘ₗ HopfAlgebra.antipode k) := by
    ext x
    simp [innerAct_apply φ (ℛ k x).eq, (ℛ k x).convMul_apply]
  have h1 : toConv (LinearMap.mulRight k b ∘ₗ φ.toLinearMap) =
      toConv ((innerAct φ).flip b) * toConv φ.toLinearMap := by
    rw [e, mul_assoc, Hopf.toConv_comp_antipode_mul, mul_one]
  exact (congrArg (fun f : WithConv (H →ₗ[k] B) => f h) h1).trans
    ((ℛ k h).convMul_apply _ _)

/-- Elements that commute with the values of `φ` are constants on the right. -/
theorem innerAct_mul_of_commute {c : B} (hc : ∀ h, Commute (φ h) c) (h : H) (b : B) :
    innerAct φ h (b * c) = innerAct φ h b * c := by
  rw [innerAct_apply φ (ℛ k h).eq, innerAct_apply φ (ℛ k h).eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc _ _ c, (hc _).eq]
  simp only [mul_assoc]

/-- **The invariants** are the elements that commute with the values of `φ`. -/
theorem forall_innerAct_eq_iff {b : B} :
    (∀ h, innerAct φ h b = counit (R := k) h • b) ↔ ∀ h, Commute (φ h) b := by
  refine ⟨fun hb h => ?_, fun hb h => ?_⟩
  · rw [Commute, SemiconjBy, map_mul_eq_sum φ h]
    simp only [hb, smul_mul_assoc, ← mul_smul_comm, ← Finset.mul_sum, ← map_smul, ← map_sum,
      sum_counit_smul]
  · have h1 := innerAct_mul_of_commute φ hb h 1
    rw [one_mul] at h1
    rw [h1, innerAct_apply φ (ℛ k h).eq]
    simp only [mul_one, ← map_mul, ← map_sum, HopfAlgebra.sum_mul_antipode_eq_smul, map_smul,
      map_one, smul_mul_assoc, one_mul]

/-- An integral has invariant values. -/
theorem commute_innerAct {t : H} (ht : Hopf.IsLeftIntegral k t) (b : B) (h : H) :
    Commute (φ h) (innerAct φ t b) := by
  refine (forall_innerAct_eq_iff φ).1 (fun h => ?_) h
  rw [← innerAct_mul_apply, ht h, map_smul, LinearMap.smul_apply]

end StatementNotions

end
