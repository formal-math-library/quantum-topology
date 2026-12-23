import Canon.Other.Proofs.Lemmas.Algebra.ExpAdjoint
import Canon.Other.Proofs.Lemmas.QuantumGroup.QBinomial
import Canon.Other.Proofs.QuantumGroup.FormalQuantumGroup
import Mathlib.Algebra.RingQuot

/-!
# The classical limit of the quantum group over formal power series

The constant terms in `ℏ` of the relators of `U_ℏ` present the enveloping algebra of the
Kac–Moody Lie algebra: `[H, H] = 0`, `[H_i, E_j] = a_ij E_j`, `[H_i, F_j] = -a_ij F_j`,
`[E_i, F_j] = δ_ij H_i` and the Serre relations `(ad x_i)^(1 - a_ij) x_j = 0`.

## Main definitions

* `Canon.FormalQuantumGroup.Classical`: the algebra, with generators `H`, `E`, `F`.
* `Canon.FormalQuantumGroup.Classical.lift`: its universal property.
-/

noncomputable section

open Finset

namespace Canon

open ExpAdjoint

/-- At parameter one the Gaussian binomials are the binomial coefficients. -/
lemma qBinom_unit_one {R : Type*} [CommRing R] :
    ∀ n s : ℕ, qBinom (1 : Rˣ) n s = (n.choose s : R)
  | _, 0 => by simp
  | 0, _ + 1 => by simp [qBinom]
  | n + 1, s + 1 => by
    rw [qBinom, qBinom_unit_one n (s + 1), qBinom_unit_one n s, Nat.choose_succ_succ]
    simp [add_comm]

/-- At parameter one the quantum factorials are the factorials. -/
lemma qFactorial_unit_one {R : Type*} [CommRing R] (n : ℕ) :
    qFactorial (1 : Rˣ) n = (n.factorial : R) := by
  rw [qFactorial, ← prod_range_add_one_eq_factorial, Nat.cast_prod]
  refine prod_congr rfl fun j _ => ?_
  rw [qInt, if_pos (Int.natCast_nonneg _), Int.natAbs_natCast, qNat]
  simp

namespace ExpAdjoint

/-- The powers of `ad x` are the alternating binomial sums. -/
lemma adjoint_pow_apply {k A : Type*} [CommRing k] [Ring A] [Algebra k A] (x y : A) (n : ℕ) :
    (adjoint k x ^ n) y = ∑ s ∈ range (n + 1),
      ((-1 : k) ^ s * (n.choose s : k)) • (x ^ (n - s) * y * x ^ s) := by
  have hc : Commute (-LinearMap.mulRight k x) (LinearMap.mulLeft k x) :=
    (LinearMap.commute_mulLeft_right x x).symm.neg_left
  rw [adjoint, sub_eq_neg_add, hc.add_pow, LinearMap.sum_apply]
  refine sum_congr rfl fun s _ => ?_
  have e : (-LinearMap.mulRight k x) ^ s = (-1 : k) ^ s • LinearMap.mulRight k x ^ s := by
    rw [← smul_pow, neg_one_smul]
  rw [e, LinearMap.pow_mulLeft, LinearMap.pow_mulRight, ← Nat.cast_commute (n.choose s),
    ← nsmul_eq_mul, LinearMap.smul_apply, Module.End.mul_apply, LinearMap.smul_apply,
    ← Nat.cast_smul_eq_nsmul k, smul_smul, mul_comm]
  simp

/-- An algebra map commutes with powers of `ad`. -/
lemma map_adjoint_pow {k A B : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
    (φ : A →ₐ[k] B) (x y : A) : ∀ n : ℕ,
    φ ((adjoint k x ^ n) y) = (adjoint k (φ x) ^ n) (φ y)
  | 0 => rfl
  | n + 1 => by
    simp only [pow_succ', Module.End.mul_apply, adjoint_apply, map_sub, map_mul,
      map_adjoint_pow φ x y n]

end ExpAdjoint

namespace FormalQuantumGroup

variable {I : Type*} (a : I → I → ℤ) (k : Type*) [CommRing k]

/-- The constant terms in `ℏ` of the defining relations: pairs (left side, right side). -/
inductive ClassicalRel : Free I k → Free I k → Prop
  | H_H (i j : I) : ClassicalRel (freeH i * freeH j) (freeH j * freeH i)
  | H_E (i j : I) : ClassicalRel (freeH i * freeE j - freeE j * freeH i) ((a i j : k) • freeE j)
  | H_F (i j : I) : ClassicalRel (freeH i * freeF j - freeF j * freeH i) (-(a i j : k) • freeF j)
  | E_F_self (i : I) : ClassicalRel (freeE i * freeF i - freeF i * freeE i) (freeH i)
  | E_F_ne (i j : I) (h : i ≠ j) : ClassicalRel (freeE i * freeF j) (freeF j * freeE i)
  | serre_E (i j : I) (h : i ≠ j) :
      ClassicalRel ((adjoint k (freeE i) ^ (1 - a i j).toNat) (freeE j)) 0
  | serre_F (i j : I) (h : i ≠ j) :
      ClassicalRel ((adjoint k (freeF i) ^ (1 - a i j).toNat) (freeF j)) 0

/-- The classical limit of the quantum group over formal power series. -/
def Classical : Type _ := RingQuot (ClassicalRel a k)

namespace Classical

instance : Ring (Classical a k) := inferInstanceAs (Ring (RingQuot (ClassicalRel a k)))

instance : Algebra k (Classical a k) :=
  inferInstanceAs (Algebra k (RingQuot (ClassicalRel a k)))

/-- The quotient map from the free algebra. -/
def mk : Free I k →ₐ[k] Classical a k := RingQuot.mkAlgHom k (ClassicalRel a k)

variable {a k}

variable (a k) in
/-- The quotient map is onto. -/
lemma mk_surjective : Function.Surjective (mk a k) := RingQuot.mkAlgHom_surjective k _

/-- Both sides of a relation have the same image. -/
lemma mk_rel {x y : Free I k} (h : ClassicalRel a k x y) : mk a k x = mk a k y :=
  RingQuot.mkAlgHom_rel k h

variable (a k) in
/-- The generator `H_i`. -/
def H (i : I) : Classical a k := mk a k (freeH i)

variable (a k) in
/-- The generator `E_i`. -/
def E (i : I) : Classical a k := mk a k (freeE i)

variable (a k) in
/-- The generator `F_i`. -/
def F (i : I) : Classical a k := mk a k (freeF i)

/-- The image of the symbol `H_i`. -/
@[simp] lemma mk_freeH (i : I) : mk a k (freeH i) = H a k i := rfl

/-- The image of the symbol `E_i`. -/
@[simp] lemma mk_freeE (i : I) : mk a k (freeE i) = E a k i := rfl

/-- The image of the symbol `F_i`. -/
@[simp] lemma mk_freeF (i : I) : mk a k (freeF i) = F a k i := rfl

/-- The `H_i` commute. -/
lemma H_mul_H (i j : I) : H a k i * H a k j = H a k j * H a k i := by
  simpa using mk_rel (ClassicalRel.H_H (a := a) (k := k) i j)

/-- `[H_i, E_j] = a_ij E_j`. -/
lemma ad_H_E (i j : I) : adjoint k (H a k i) (E a k j) = (a i j : k) • E a k j := by
  simpa using mk_rel (ClassicalRel.H_E (a := a) (k := k) i j)

/-- `[H_i, F_j] = -a_ij F_j`. -/
lemma ad_H_F (i j : I) : adjoint k (H a k i) (F a k j) = -(a i j : k) • F a k j := by
  simpa using mk_rel (ClassicalRel.H_F (a := a) (k := k) i j)

/-- `[E_i, F_i] = H_i`. -/
lemma ad_E_F_self (i : I) : adjoint k (E a k i) (F a k i) = H a k i := by
  simpa using mk_rel (ClassicalRel.E_F_self (a := a) (k := k) i)

/-- `[E_i, F_j] = 0` for distinct `i`, `j`. -/
lemma ad_E_F_ne {i j : I} (h : i ≠ j) : adjoint k (E a k i) (F a k j) = 0 := by
  simpa [sub_eq_zero] using mk_rel (ClassicalRel.E_F_ne (a := a) (k := k) i j h)

/-- The Serre relation of the `E`. -/
lemma serre_E {i j : I} (h : i ≠ j) :
    (adjoint k (E a k i) ^ (1 - a i j).toNat) (E a k j) = 0 := by
  simpa [map_adjoint_pow] using mk_rel (ClassicalRel.serre_E (a := a) (k := k) i j h)

/-- The Serre relation of the `F`. -/
lemma serre_F {i j : I} (h : i ≠ j) :
    (adjoint k (F a k i) ^ (1 - a i j).toNat) (F a k j) = 0 := by
  simpa [map_adjoint_pow] using mk_rel (ClassicalRel.serre_F (a := a) (k := k) i j h)

variable {A : Type*} [Ring A] [Algebra k A]

/-- An algebra map out of the classical limit from one of the free algebra killing the
relations. -/
def lift (φ : Free I k →ₐ[k] A) (h : ∀ ⦃x y⦄, ClassicalRel a k x y → φ x = φ y) :
    Classical a k →ₐ[k] A := RingQuot.liftAlgHom k ⟨φ, h⟩

/-- The lifted map on classes. -/
@[simp] lemma lift_mk (φ : Free I k →ₐ[k] A) (h : ∀ ⦃x y⦄, ClassicalRel a k x y → φ x = φ y)
    (x : Free I k) : lift φ h (mk a k x) = φ x :=
  RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _

/-- Two algebra maps agreeing on the generators are equal. -/
@[ext] lemma algHom_ext {φ ψ : Classical a k →ₐ[k] A} (hH : ∀ i, φ (H a k i) = ψ (H a k i))
    (hE : ∀ i, φ (E a k i) = ψ (E a k i)) (hF : ∀ i, φ (F a k i) = ψ (F a k i)) : φ = ψ := by
  refine RingQuot.ringQuot_ext' k φ ψ (FreeAlgebra.hom_ext (funext fun x => ?_))
  rcases x with i | i | i
  exacts [hH i, hE i, hF i]

/-- A subalgebra containing the generators is everything. -/
lemma eq_top_of_generators (S : Subalgebra k (Classical a k)) (hH : ∀ i, H a k i ∈ S)
    (hE : ∀ i, E a k i ∈ S) (hF : ∀ i, F a k i ∈ S) : S = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨y, rfl⟩ := mk_surjective a k x
  induction y using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact S.algebraMap_mem r
  | grade1 g =>
    rcases g with i | i | i
    exacts [hH i, hE i, hF i]
  | mul x y hx hy => rw [map_mul]; exact S.mul_mem (hx trivial) (hy trivial)
  | add x y hx hy => rw [map_add]; exact S.add_mem (hx trivial) (hy trivial)

section ConstantTerm

variable [Algebra ℚ k] (d : I → kˣ)

/-- The constant term of `q_i` is one. -/
lemma constantCoeff_q (i : I) :
    Units.map ((PowerSeries.constantCoeff (R := k)) : PowerSeries k →* k) (q d i) = 1 := by
  ext
  simp [q, QuantumGroup.formalExp, ← PowerSeries.coeff_zero_eq_constantCoeff,
    PowerSeries.coeff_rescale]

/-- The constant term of `(K_i - K_i⁻¹) / (q_i - q_i⁻¹)` is `H_i`. -/
lemma constantCoeff_kRatio (i : I) (h : A) :
    PowerSeries.constantCoeff (kRatio d i h) = h := by
  have h2 : half d i + half d i = (d i : k) := by
    rw [half, ← add_mul, ← map_add]
    norm_num
  rw [kRatio, map_mul, scalarSeries, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.constantCoeff_invOfUnit]
  simp [divX, kSeries, expSeries, ← add_smul,
    ← Algebra.smul_def, smul_smul, h2]

/-- The constant term of the quantum Serre element is the classical one. -/
lemma constantCoeff_serre (x : I → A) (i j : I) :
    PowerSeries.constantCoeff (serre d a (fun l => PowerSeries.C (x l)) i j) =
      (adjoint k (x i) ^ (1 - a i j).toNat) (x j) := by
  rw [adjoint_pow_apply, serre, map_sum]
  refine sum_congr rfl fun s _ => ?_
  have e : PowerSeries.constantCoeff (qBinom (q d i) (1 - a i j).toNat s) =
      ((1 - a i j).toNat.choose s : k) := by
    rw [map_qBinom, constantCoeff_q, qBinom_unit_one]
  rw [map_mul, map_mul, map_mul, map_pow, map_pow, scalarSeries,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply (PowerSeries.map _ _),
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply (PowerSeries.map _ (qBinom _ _ _)),
    PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, e]
  simp [Algebra.smul_def]

/-- The constant term of every relator of `U_ℏ` vanishes in the classical limit. -/
lemma mk_constantCoeff_rel {r : PowerSeries (Free I k)} (h : Rel d a r) :
    mk a k (PowerSeries.constantCoeff r) = 0 := by
  cases h with
  | H_H i j => simpa [sub_eq_zero] using H_mul_H i j
  | H_E i j => simpa [sub_eq_zero] using ad_H_E i j
  | H_F i j =>
    have := ad_H_F (a := a) (k := k) i j
    simp only [adjoint_apply, neg_smul, eq_neg_iff_add_eq_zero] at this
    simpa using this
  | E_F i j =>
    by_cases h : i = j
    · subst h
      simpa [constantCoeff_kRatio, sub_eq_zero] using ad_E_F_self i
    · simpa [h] using ad_E_F_ne h
  | serre_E i j h => simpa [constantCoeff_serre, map_adjoint_pow] using serre_E h
  | serre_F i j h => simpa [constantCoeff_serre, map_adjoint_pow] using serre_F h

/-- Each classical relation is the constant term of a relator of `U_ℏ`. -/
lemma exists_rel_constantCoeff {x y : Free I k} (h : ClassicalRel a k x y) :
    ∃ r, Rel d a r ∧ PowerSeries.constantCoeff r = x - y := by
  cases h with
  | H_H i j => exact ⟨_, .H_H i j, by simp⟩
  | H_E i j => exact ⟨_, .H_E i j, by simp⟩
  | H_F i j => exact ⟨_, .H_F i j, by simp⟩
  | E_F_self i => exact ⟨_, .E_F i i, by simp [constantCoeff_kRatio]⟩
  | E_F_ne i j h => exact ⟨_, .E_F i j, by simp [h]⟩
  | serre_E i j h => exact ⟨_, .serre_E i j h, by simp [constantCoeff_serre]⟩
  | serre_F i j h => exact ⟨_, .serre_F i j h, by simp [constantCoeff_serre]⟩

end ConstantTerm

end Classical

end FormalQuantumGroup

end Canon

end
