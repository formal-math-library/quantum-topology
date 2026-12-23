import Canon.Bridge.Proofs.QuantumGroup.Halves
import Canon.Lemmas.QuantumGroup.LusztigTwisted
import Canon.Lemmas.QuantumGroup.VermaRelations
import Canon.Other.Proofs.QuantumGroup.NegativeHalf.Coproduct

/-!
# The form and the comultiplication of the two versions of Lusztig's algebra `f`

Lusztig's algebra `f` of a Cartan datum is `Canon.NegativeHalf`, presented by the quantum Serre
relations, or `QuantumGroup.LusztigAlgebraB`, the quotient of the free algebra by the radical of the
bilinear form.  By the theorem of Gabber and Kac there is an isomorphism
`QuantumGroup.LusztigAlgebraB.ofOther` that sends `θ_i` to `θ_i`.  It respects the bilinear forms,
the comultiplications and the twisted products on the tensor squares.

## Main results

* `bijective_toOther`: the Cartan data are the same.
* `form_eq`: the bilinear forms agree.
* `comul_ofOther`: the comultiplications `r` agree.
* `tensorOfOther_twistedMul`: the twisted products on `f ⊗ f` agree.
-/

noncomputable section

open QuantumGroup QuantumGroup.LusztigAlgebraB
open scoped TensorProduct

namespace Published3.Links.LusztigBialgebra

variable {I : Type*}

/-- The Cartan data of the two versions are the same. -/
theorem bijective_toOther :
    Function.Bijective (CartanDatum.toOther : CartanDatum I → Canon.CartanDatum I) := by
  refine ⟨?_, fun D => ⟨⟨D.a, D.d, D.a_self, fun _ _ h => D.a_nonpos h, D.d_pos,
    D.symmetrizable⟩, rfl⟩⟩
  rintro ⟨a, d, _, _, _, _⟩ ⟨a', d', _, _, _, _⟩ h
  obtain rfl : a = a' := congrArg Canon.CartanDatum.a h
  obtain rfl : d = d' := congrArg Canon.CartanDatum.d h
  rfl

variable (C : CartanDatum I)

/-- The automorphisms that multiply a weight space by a power of `q` agree. -/
theorem ofOther_twist (i : I) (x : Canon.NegativeHalf C.toOther) :
    ofOther C (Canon.NegativeHalf.twist i x) = twist C i (ofOther C x) := by
  have h : (ofOther C : Canon.NegativeHalf C.toOther →ₐ[RatFunc ℚ] LusztigAlgebraB C).comp
      (Canon.NegativeHalf.twist i) = (twist C i).comp (ofOther C) := by
    refine Canon.NegativeHalf.algHom_ext fun j => ?_
    change ofOther C (Canon.NegativeHalf.twist i (Canon.NegativeHalf.theta j)) =
      twist C i (ofOther C (Canon.NegativeHalf.theta j))
    rw [Canon.NegativeHalf.twist_theta, map_smul, ofOther_theta, twist_theta,
      Units.val_zpow_eq_zpow_val]
    rfl
  exact AlgHom.congr_fun h x

/-- The skew derivations `e'_i` agree. -/
theorem ofOther_skewDerivation (i : I) (x : Canon.NegativeHalf C.toOther) :
    ofOther C (Canon.NegativeHalf.skewDerivation i x) = der C i (ofOther C x) := by
  classical
  induction x using Canon.NegativeHalf.induction with
  | algebraMap r => simp [Algebra.algebraMap_eq_smul_one]
  | theta j =>
    rw [Canon.NegativeHalf.skewDerivation_theta, ofOther_theta, der_theta]
    split_ifs <;> simp
  | mul a b ha hb =>
    rw [Canon.NegativeHalf.skewDerivation_mul, map_add, map_mul, map_mul, ha, hb, ofOther_twist,
      map_mul, der_mul]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- A property of the elements of `f` holds for all of them if it holds for `1` and is preserved by
sums, scalar multiples and left multiplication by the generators. -/
theorem induction_theta_mul {D : Canon.CartanDatum I} {P : Canon.NegativeHalf D → Prop}
    (one : P 1) (add : ∀ x y, P x → P y → P (x + y)) (smul : ∀ (c : RatFunc ℚ) x, P x → P (c • x))
    (theta_mul : ∀ i x, P x → P (Canon.NegativeHalf.theta i * x)) (x : Canon.NegativeHalf D) :
    P x := by
  suffices h : ∀ y, P y → P (x * y) by simpa using h 1 one
  induction x using Canon.NegativeHalf.induction with
  | algebraMap r => exact fun y hy => by simpa [← Algebra.smul_def] using smul r y hy
  | theta i => exact theta_mul i
  | mul a b ha hb => exact fun y hy => by rw [mul_assoc]; exact ha _ (hb _ hy)
  | add a b ha hb => exact fun y hy => by rw [add_mul]; exact add _ _ (ha y hy) (hb y hy)

/-- **The bilinear forms agree**: the isomorphism of the two versions of `f` carries Lusztig's form
on one to that on the other. -/
theorem form_eq (x y : Canon.NegativeHalf C.toOther) :
    Canon.NegativeHalf.form C.toOther x y = form C (ofOther C x) (ofOther C y) := by
  induction x using induction_theta_mul generalizing y with
  | one =>
    have h : Canon.NegativeHalf.augmentation C.toOther = (counit C).comp
        (ofOther C : Canon.NegativeHalf C.toOther →ₐ[RatFunc ℚ] LusztigAlgebraB C) :=
      Canon.NegativeHalf.algHom_ext fun i => by simp [counit_theta]
    rw [Canon.NegativeHalf.form_one_left, h, map_one, ← counit_apply]
    rfl
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | smul c a ha => simp only [map_smul, LinearMap.smul_apply, ha]
  | theta_mul i a ha =>
    rw [Canon.NegativeHalf.form_theta_mul, ha, map_mul, ofOther_theta, form_theta_mul,
      ofOther_skewDerivation, Canon.NegativeHalf.formWeight, Units.val_pow_eq_pow_val]
    rfl

/-- The isomorphism of the tensor squares of the two versions of `f`. -/
def tensorOfOther : Canon.NegativeHalf C.toOther ⊗[RatFunc ℚ] Canon.NegativeHalf C.toOther
    ≃ₗ[RatFunc ℚ] LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C :=
  TensorProduct.congr (ofOther C).toLinearEquiv (ofOther C).toLinearEquiv

/-- The value of the isomorphism of the tensor squares on a pure tensor. -/
@[simp]
theorem tensorOfOther_tmul (x y : Canon.NegativeHalf C.toOther) :
    tensorOfOther C (x ⊗ₜ y) = ofOther C x ⊗ₜ ofOther C y :=
  rfl

/-- Left multiplication by `1 ⊗ θ_i` for the twisted products. -/
theorem tensorOfOther_rightGenerator (i : I)
    (t : Canon.NegativeHalf C.toOther ⊗[RatFunc ℚ] Canon.NegativeHalf C.toOther) :
    tensorOfOther C (Canon.NegativeHalf.rightGenerator i t) =
      tensorThetaRight C i (tensorOfOther C t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [tensorThetaRight, ofOther_twist]
  | add s t hs ht => simp only [map_add, hs, ht]

/-- Left multiplication by `x ⊗ 1` for the twisted products. -/
theorem tensorOfOther_leftFactor (x : Canon.NegativeHalf C.toOther)
    (t : Canon.NegativeHalf C.toOther ⊗[RatFunc ℚ] Canon.NegativeHalf C.toOther) :
    tensorOfOther C (Canon.NegativeHalf.leftFactor C.toOther x t) =
      TensorProduct.map (LinearMap.mulLeft (RatFunc ℚ) (ofOther C x)) LinearMap.id
        (tensorOfOther C t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add s t hs ht => simp only [map_add, hs, ht]

/-- **The comultiplications agree**: the isomorphism of the two versions of `f` carries the
comultiplication `r` of one to that of the other. -/
theorem comul_ofOther (x : Canon.NegativeHalf C.toOther) :
    comul C (ofOther C x) = tensorOfOther C (Canon.NegativeHalf.coproduct C.toOther x) := by
  induction x using induction_theta_mul with
  | one => simp [comul_one]
  | add a b ha hb => simp only [map_add, ha, hb]
  | smul c a ha => simp only [map_smul, ha]
  | theta_mul i a ha =>
    rw [map_mul, ofOther_theta, comul_theta_mul_eq, ha,
      Canon.NegativeHalf.coproduct_apply (_ * _), map_mul (Canon.NegativeHalf.coproductAction _),
      Module.End.mul_apply, ← Canon.NegativeHalf.coproduct_apply,
      Canon.NegativeHalf.coproductAction_theta, LinearMap.add_apply, LinearMap.add_apply, map_add,
      tensorOfOther_rightGenerator, tensorOfOther_leftFactor, ofOther_theta]
    rfl

section TwistedProduct

section General

variable {R : Type*} [CommRing R] (q : Rˣ) {Γ : Type*} [DecidableEq Γ] [AddCommMonoid Γ]
  (b : Γ →+ Γ →+ ℤ) {B : Type*} [Ring B] [Algebra R B] (ℬ : Γ → Submodule R B) [GradedAlgebra ℬ]

/-- In a twisted tensor square, left multiplication by `x ⊗ 1` acts on the first factor. -/
theorem mul_tmul_one (x : B) (t : B ⊗[R] B) : TwistedBialgebra.mul q b ℬ (x ⊗ₜ 1) t =
    TensorProduct.map (LinearMap.mulLeft R x) LinearMap.id t := by
  induction t using TwistedBialgebra.induction_of_mem ℬ with
  | h0 => simp only [map_zero]
  | hadd s t hs ht => simp only [map_add, hs, ht]
  | hmem μ ν y z hy hz =>
    rw [TwistedBialgebra.mul_tmul_of_mem q b ℬ x z SetLike.GradedOne.one_mem hy]
    simp

/-- In a twisted tensor square, right multiplication by `1 ⊗ z` acts on the second factor. -/
theorem mul_tmul_one_tmul (x y z : B) :
    TwistedBialgebra.mul q b ℬ (x ⊗ₜ y) (1 ⊗ₜ z) = x ⊗ₜ (y * z) := by
  induction y using DirectSum.Decomposition.inductionOn ℬ with
  | zero => simp only [TensorProduct.tmul_zero, map_zero, LinearMap.zero_apply, zero_mul]
  | add y y' hy hy' =>
    rw [TensorProduct.tmul_add, map_add, LinearMap.add_apply, hy, hy', add_mul,
      TensorProduct.tmul_add]
  | homogeneous y =>
    rw [TwistedBialgebra.mul_tmul_of_mem q b ℬ x z y.2 SetLike.GradedOne.one_mem]
    simp

end General

attribute [local instance] gradedAlgebra

variable [DecidableEq I]

/-- Left multiplication by `1 ⊗ θ_i` in the twisted tensor square of `f`. -/
theorem mul_one_tmul_theta (i : I) (t : LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C) :
    TwistedBialgebra.mul (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (weightPairing C)
      (weightSpace C) (1 ⊗ₜ theta C i) t = tensorThetaRight C i t := by
  induction t using TwistedBialgebra.induction_of_mem (weightSpace C) with
  | h0 => simp only [map_zero]
  | hadd s t hs ht => simp only [map_add, hs, ht]
  | hmem μ ν y z hy hz =>
    have h : weightPairing C (Finsupp.single i 1) μ = μ.sum fun j k => (k : ℤ) * C.pairing i j := by
      rw [weightPairing, Finsupp.liftAddHom_apply_single, multiplesHom_apply, one_smul,
        Finsupp.liftAddHom_apply]
      exact Finsupp.sum_congr fun j _ => by rw [multiplesHom_apply, nsmul_eq_mul]
    rw [TwistedBialgebra.mul_tmul_of_mem _ _ _ 1 z (theta_mem_weightSpace C i) hy, tensorThetaRight,
      TensorProduct.map_tmul, AlgHom.toLinearMap_apply, twist_of_mem_weightSpace C i hy, h, one_mul,
      Units.val_zpow_eq_zpow_val, Units.val_mk0, TensorProduct.smul_tmul', LinearMap.mulLeft_apply]

/-- Left multiplication by `1 ⊗ x` for the twisted products. -/
theorem tensorOfOther_rightFactor (x : Canon.NegativeHalf C.toOther)
    (t : Canon.NegativeHalf C.toOther ⊗[RatFunc ℚ] Canon.NegativeHalf C.toOther) :
    tensorOfOther C (Canon.NegativeHalf.rightFactor C.toOther x t) =
      TwistedBialgebra.mul (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (weightPairing C)
        (weightSpace C) (1 ⊗ₜ ofOther C x) (tensorOfOther C t) := by
  induction x using induction_theta_mul generalizing t with
  | one => rw [map_one, map_one, TwistedBialgebra.one_mul, Module.End.one_apply]
  | add a b ha hb =>
    rw [map_add, LinearMap.add_apply, map_add, ha, hb, map_add, TensorProduct.tmul_add, map_add,
      LinearMap.add_apply]
  | smul c a ha =>
    rw [map_smul, LinearMap.smul_apply, map_smul, ha, map_smul, TensorProduct.tmul_smul, map_smul,
      LinearMap.smul_apply]
  | theta_mul i a ha =>
    rw [map_mul, Module.End.mul_apply, Canon.NegativeHalf.rightFactor_theta,
      tensorOfOther_rightGenerator, ha, ← mul_one_tmul_theta, ← TwistedBialgebra.mul_assoc,
      mul_tmul_one_tmul, map_mul, ofOther_theta]

/-- **The twisted products agree**: the isomorphism of the tensor squares of the two versions of `f`
carries the twisted product `Canon.NegativeHalf.twistedMul` to the twisted product
`TwistedBialgebra.mul` for the variable `q`, the pairing of `ℕ[I]` and the weight spaces. -/
theorem tensorOfOther_twistedMul
    (s t : Canon.NegativeHalf C.toOther ⊗[RatFunc ℚ] Canon.NegativeHalf C.toOther) :
    tensorOfOther C (Canon.NegativeHalf.twistedMul C.toOther s t) =
      TwistedBialgebra.mul (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (weightPairing C)
        (weightSpace C) (tensorOfOther C s) (tensorOfOther C t) := by
  induction s using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add s s' hs hs' => simp only [map_add, LinearMap.add_apply, hs, hs']
  | tmul a b =>
    rw [Canon.NegativeHalf.twistedMul_tmul_left, Module.End.mul_apply, tensorOfOther_leftFactor,
      tensorOfOther_rightFactor, ← mul_tmul_one (Units.mk0 (RatFunc.X : RatFunc ℚ)
        RatFunc.X_ne_zero) (weightPairing C) (weightSpace C), ← TwistedBialgebra.mul_assoc,
      mul_tmul_one_tmul, one_mul, tensorOfOther_tmul]

end TwistedProduct

end Published3.Links.LusztigBialgebra
