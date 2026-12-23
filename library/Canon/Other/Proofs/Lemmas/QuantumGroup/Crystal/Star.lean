import Canon.Other.Proofs.Lemmas.QuantumGroup.IntegralFormWords
import Canon.Other.Proofs.Lemmas.QuantumGroup.NegativeHalf.Nondegenerate

/-!
# The anti-automorphism of `f` that fixes the generators

The anti-automorphism `rev` of `f` with `rev θ_i = θ_i`. It preserves the weights and the integral
form, commutes with the bar involution and is an isometry of Lusztig's form.

## Main definitions

* `Canon.NegativeHalf.rev`: the anti-automorphism.

## Main statements

* `Canon.NegativeHalf.rev_mem_integralForm`, `Canon.NegativeHalf.bar_rev`,
  `Canon.NegativeHalf.form_rev_rev`.
-/

noncomputable section

open MulOpposite

namespace Canon

variable {I : Type*} {D : CartanDatum I}

namespace RootDatum.TriangularModel.Pos

variable {k : Type*} [Field k] {q : kˣ}

/-- The anti-automorphism of the half is an isometry of the pairing. -/
lemma pairing_rev_rev (x y : Pos D q) :
    pairing D q (rev D q x) (rev D q y) = pairing D q x y := by
  suffices key : ∀ a w : Pos D q, (∀ y, pairing D q (rev D q w) (rev D q y) = pairing D q w y) →
      ∀ y, pairing D q (rev D q (a * w)) (rev D q y) = pairing D q (a * w) y by
    simpa using key x 1 (fun y => by simp [pairing_one_left]) y
  intro a
  induction a using induction with
  | algebraMap r => intro w hw y; simp [← Algebra.smul_def, hw]
  | theta i =>
    intro w hw y
    rw [rev_mul, rev_theta, pairing_mul_theta, pairing_theta_mul, rightDeriv,
      LinearMap.comp_apply, LinearMap.comp_apply, rev_rev, hw]
  | mul c d hc hd =>
    intro w hw
    rw [mul_assoc]
    exact hc _ (hd _ hw)
  | add c d hc hd =>
    intro w hw y
    rw [add_mul, map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hc _ hw,
      hd _ hw]

end RootDatum.TriangularModel.Pos

namespace NegativeHalf

open RootDatum.TriangularModel (Pos)

variable (D) in
/-- The homomorphism to the opposite algebra that fixes every generator. -/
def revHom : NegativeHalf D →ₐ[RatFunc ℚ] (NegativeHalf D)ᵐᵒᵖ :=
  lift (fun i => op (theta i)) fun i j h => by
    rw [D.quantumSerre_op, quantumSerre_theta h, smul_zero, op_zero]

variable (D) in
/-- The anti-automorphism of `f` that fixes every generator. -/
def rev : NegativeHalf D →ₗ[RatFunc ℚ] NegativeHalf D :=
  (opLinearEquiv (RatFunc ℚ)).symm.toLinearMap ∘ₗ (revHom D).toLinearMap

@[simp] lemma rev_theta (i : I) : rev D (theta i) = theta i := by simp [rev, revHom]

@[simp] lemma rev_one : rev D (1 : NegativeHalf D) = 1 := by simp [rev]

@[simp] lemma rev_mul (x y : NegativeHalf D) : rev D (x * y) = rev D y * rev D x := by simp [rev]

@[simp] lemma rev_algebraMap (r : RatFunc ℚ) : rev D (algebraMap _ _ r) = algebraMap _ _ r := by
  simp [rev]

@[simp] lemma rev_rev (x : NegativeHalf D) : rev D (rev D x) = x := by
  induction x using induction with
  | algebraMap r => simp
  | theta i => simp
  | mul a b ha hb => simp [ha, hb]
  | add a b ha hb => simp [ha, hb]

lemma rev_injective : Function.Injective (rev D) :=
  Function.LeftInverse.injective (g := rev D) rev_rev

lemma rev_pow_theta (i : I) (n : ℕ) : rev D (theta i ^ n) = theta i ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, rev_mul, rev_theta, ih, ← pow_succ', pow_succ]

@[simp] lemma rev_dividedPower (i : I) (n : ℕ) :
    rev D (dividedPower i n) = dividedPower i n := by
  rw [dividedPower, map_smul, rev_pow_theta]

lemma rev_prod_theta (w : List I) :
    rev D (w.map theta).prod = (w.reverse.map theta).prod := by
  induction w with
  | nil => simp
  | cons i w ih => simp [ih]

/-- The anti-automorphism preserves the weight spaces. -/
lemma rev_mem_weightSpace {ν : I →₀ ℕ} {x : NegativeHalf D} (hx : x ∈ weightSpace ν) :
    rev D x ∈ weightSpace ν := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl, rfl⟩ := hx
    rw [rev_prod_theta]
    exact Submodule.subset_span ⟨w.reverse, by simp [wordWeight, List.map_reverse], rfl⟩
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha

/-- The anti-automorphism commutes with the bar involution. -/
lemma bar_rev (x : NegativeHalf D) : bar (rev D x) = rev D (bar x) := by
  induction x using induction with
  | algebraMap r => simp
  | theta i => simp
  | mul a b ha hb => simp [ha, hb]
  | add a b ha hb => simp [ha, hb]

/-- The anti-automorphism preserves the integral form. -/
lemma rev_mem_integralForm {x : NegativeHalf D} (hx : x ∈ integralForm D) :
    rev D x ∈ integralForm D := by
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨p, rfl⟩ := hy
    rw [rev_dividedPower]
    exact dividedPower_mem_integralForm p.1 p.2
  | algebraMap c =>
    rw [algebraMap_laurent, rev_algebraMap, ← algebraMap_laurent]
    exact Subalgebra.algebraMap_mem _ c
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul a b _ _ ha hb => rw [rev_mul]; exact mul_mem hb ha

lemma toPos_rev (c : I → RatFunc ℚ) (x : NegativeHalf D) :
    toPos D c (rev D x) = Pos.rev D qVar⁻¹ (toPos D c x) := by
  induction x using induction with
  | algebraMap r => simp
  | theta i => simp
  | mul a b ha hb => simp [ha, hb]
  | add a b ha hb => simp [ha, hb]

/-- The anti-automorphism is an isometry of Lusztig's form. -/
theorem form_rev_rev (x y : NegativeHalf D) : form D (rev D x) (rev D y) = form D x y := by
  rw [form_eq_pairing, form_eq_pairing, toPos_rev, toPos_rev, Pos.pairing_rev_rev]

lemma form_rev_left (x y : NegativeHalf D) : form D (rev D x) y = form D x (rev D y) := by
  rw [← form_rev_rev x (rev D y), rev_rev]

end NegativeHalf

end Canon

end
