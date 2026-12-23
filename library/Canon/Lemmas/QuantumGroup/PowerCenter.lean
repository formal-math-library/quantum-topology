/-
Elements of a quantum group that commute with everything: powers of generators at a root of
unity.
-/
import Canon.Lemmas.QuantumGroup.GenericParameter
import Canon.Lemmas.QuantumGroup.Presentation
import Canon.Lemmas.QuantumGroup.Sl2Commutation
import Canon.Lemmas.QuantumGroup.Sl2WeylParts
import Canon.Lemmas.QuantumGroup.SmallModules
import Mathlib.Algebra.Field.GeomSum

/-!
# Powers of the generators that commute with the quantum group

* `Uq.mul_comm_of_generators`: an element that commutes with the generators `E i`, `F i`, `K μ`
  commutes with every element.
* `Uq.K_mul_comm_of_pairing`: `K μ` commutes with every element when `q ^ ⟨μ, α_i⟩ = 1` for
  all `i`.
* `Uq.E_mul_F_pow_comm`, `Uq.F_mul_E_pow_comm`: when `(q_i ^ 2) ^ l = 1` and `q_i ^ 2 ≠ 1`, the
  power `F_i ^ l` commutes with `E_i` and the power `E_i ^ l` commutes with `F_i`.
* `Uq.K_root_mul_E_ne`, `Uq.K_root_mul_F_ne`: in rank one with `q_i ^ 2 ≠ 1` the element `K_α`
  commutes neither with `E` nor with `F`.
* `Uq.E_pow_ne_zero_of_generic`: in rank one, for `q` not a root of unity, no power of `E`
  vanishes.
* `unitTwo`: the unit `2` of the field with seven elements, a root of unity of order `3`.
-/

namespace QuantumGroup

namespace Uq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ]
variable {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I} {R : LatticeDatum C Λ}

/-- An element that commutes with the generators `E i`, `F i` and `K μ` commutes with every
element of `U_q(𝔤)`. -/
theorem mul_comm_of_generators {z : Uq k q R} (hE : ∀ i, z * E k q R i = E k q R i * z)
    (hF : ∀ i, z * F k q R i = F k q R i * z) (hK : ∀ μ, z * K k q R μ = K k q R μ * z)
    (x : Uq k q R) : z * x = x * z := by
  induction x using induction_on with
  | algebraMap r => exact (Algebra.commutes r z).symm
  | E i => exact hE i
  | F i => exact hF i
  | K μ => exact hK μ
  | add x y hx hy => rw [mul_add, add_mul, hx, hy]
  | mul x y hx hy => rw [← mul_assoc, hx, mul_assoc, hy, mul_assoc]

/-- `K_μ E_i ^ n = (q ^ ⟨μ, α_i⟩) ^ n E_i ^ n K_μ`. -/
theorem K_mul_E_pow (μ : Λ) (i : I) (n : ℕ) :
    K k q R μ * E k q R i ^ n =
      ((q ^ R.pairing i μ : kˣ) : k) ^ n • (E k q R i ^ n * K k q R μ) :=
  mul_pow_of_mul_eq_smul (K_mul_E μ i) n

/-- `K_μ F_i ^ n = (q ^ (-⟨μ, α_i⟩)) ^ n F_i ^ n K_μ`. -/
theorem K_mul_F_pow (μ : Λ) (i : I) (n : ℕ) :
    K k q R μ * F k q R i ^ n =
      ((q ^ (-R.pairing i μ) : kˣ) : k) ^ n • (F k q R i ^ n * K k q R μ) :=
  mul_pow_of_mul_eq_smul (K_mul_F μ i) n

/-- `K μ` commutes with every element of `U_q(𝔤)` when `q ^ ⟨μ, α_i⟩ = 1` for all `i`. -/
theorem K_mul_comm_of_pairing {μ : Λ} (h : ∀ i, q ^ R.pairing i μ = 1) (x : Uq k q R) :
    K k q R μ * x = x * K k q R μ := by
  refine mul_comm_of_generators (fun i => ?_) (fun i => ?_) (fun ν => K_comm μ ν) x
  · rw [K_mul_E, h i, Units.val_one, one_smul]
  · rw [K_mul_F, zpow_neg, h i, inv_one, Units.val_one, one_smul]

/-- `q ^ (d * 2) = (q ^ d) ^ 2` for a unit `q`, the exponent `d * 2` an integer. -/
theorem zpow_natCast_mul_two (q : kˣ) (d : ℕ) : q ^ ((d : ℤ) * 2) = (q ^ d) ^ 2 := by
  rw [zpow_mul, zpow_natCast, zpow_ofNat]

/-- A geometric sum `1 + p + ⋯ + p ^ (l - 1)` vanishes when `p ^ l = 1` and `p ≠ 1`. -/
theorem geom_sum_eq_zero_of_pow_eq_one {p : k} {l : ℕ} (hl : p ^ l = 1) (hp : p ≠ 1) :
    ∑ j ∈ Finset.range l, p ^ j = 0 := by
  rw [geom_sum_eq hp, hl, sub_self, zero_div]

/-- When `(q_i ^ 2) ^ l = 1` and `q_i ^ 2 ≠ 1`, the power `F_i ^ l` commutes with `E_i`. -/
theorem E_mul_F_pow_comm (i : I) {l : ℕ} (hl : ((q ^ C.d i) ^ 2) ^ l = 1)
    (h2 : (q ^ C.d i) ^ 2 ≠ 1) :
    E k q R i * F k q R i ^ l = F k q R i ^ l * E k q R i := by
  rcases l with _ | n
  · simp
  have hp : ∀ s : ℤ, R.pairing i (R.root i) = s → s = (C.d i : ℤ) * 2 := by
    rintro s rfl
    rw [R.pairing_root, C.cartan_diag]
  have hroot := hp _ rfl
  have hef : E k q R i * F k q R i = F k q R i * E k q R i +
      (((q ^ C.d i : kˣ) : k) - ((q ^ C.d i)⁻¹ : kˣ))⁻¹ •
        (K k q R (R.root i) - K k q R (-R.root i)) := by
    rw [← E_mul_F_sub i]
    abel
  have h := mul_pow_succ_of_commutator hef (K_mul_F (R.root i) i) (K_mul_F (-R.root i) i) n
  have e1 : ((q ^ (-R.pairing i (R.root i)) : kˣ) : k) = (((q ^ C.d i) ^ 2)⁻¹ : kˣ) := by
    rw [hroot, zpow_neg, zpow_natCast_mul_two]
  have e2 : ((q ^ (-R.pairing i (-R.root i)) : kˣ) : k) = (((q ^ C.d i) ^ 2 : kˣ) : k) := by
    rw [map_neg, neg_neg, hroot, zpow_natCast_mul_two]
  have s1 : ∑ j ∈ Finset.range (n + 1), ((((q ^ C.d i) ^ 2)⁻¹ : kˣ) : k) ^ j = 0 := by
    refine geom_sum_eq_zero_of_pow_eq_one ?_ ?_
    · rw [← Units.val_pow_eq_pow_val, inv_pow, hl, inv_one, Units.val_one]
    · intro h1
      exact h2 (inv_eq_one.mp (Units.ext h1))
  have s2 : ∑ j ∈ Finset.range (n + 1), (((q ^ C.d i) ^ 2 : kˣ) : k) ^ j = 0 := by
    refine geom_sum_eq_zero_of_pow_eq_one ?_ ?_
    · rw [← Units.val_pow_eq_pow_val, hl, Units.val_one]
    · intro h1
      exact h2 (Units.ext h1)
  rw [e1, e2, s1, s2, zero_smul, zero_smul, sub_self, mul_zero, smul_zero, add_zero] at h
  exact h

/-- When `(q_i ^ 2) ^ l = 1` and `q_i ^ 2 ≠ 1`, the power `E_i ^ l` commutes with `F_i`. -/
theorem F_mul_E_pow_comm (i : I) {l : ℕ} (hl : ((q ^ C.d i) ^ 2) ^ l = 1)
    (h2 : (q ^ C.d i) ^ 2 ≠ 1) :
    F k q R i * E k q R i ^ l = E k q R i ^ l * F k q R i := by
  rcases l with _ | n
  · simp
  have hp : ∀ s : ℤ, R.pairing i (R.root i) = s → s = (C.d i : ℤ) * 2 := by
    rintro s rfl
    rw [R.pairing_root, C.cartan_diag]
  have hroot := hp _ rfl
  have hef : F k q R i * E k q R i = E k q R i * F k q R i +
      (((q ^ C.d i : kˣ) : k) - ((q ^ C.d i)⁻¹ : kˣ))⁻¹ •
        (K k q R (-R.root i) - K k q R (R.root i)) := by
    rw [← neg_sub (K k q R (R.root i)), smul_neg, ← E_mul_F_sub i]
    abel
  have h := mul_pow_succ_of_commutator hef (K_mul_E (-R.root i) i) (K_mul_E (R.root i) i) n
  have e1 : ((q ^ R.pairing i (-R.root i) : kˣ) : k) = (((q ^ C.d i) ^ 2)⁻¹ : kˣ) := by
    rw [map_neg, hroot, zpow_neg, zpow_natCast_mul_two]
  have e2 : ((q ^ R.pairing i (R.root i) : kˣ) : k) = (((q ^ C.d i) ^ 2 : kˣ) : k) := by
    rw [hroot, zpow_natCast_mul_two]
  have s1 : ∑ j ∈ Finset.range (n + 1), ((((q ^ C.d i) ^ 2)⁻¹ : kˣ) : k) ^ j = 0 := by
    refine geom_sum_eq_zero_of_pow_eq_one ?_ ?_
    · rw [← Units.val_pow_eq_pow_val, inv_pow, hl, inv_one, Units.val_one]
    · intro h1
      exact h2 (inv_eq_one.mp (Units.ext h1))
  have s2 : ∑ j ∈ Finset.range (n + 1), (((q ^ C.d i) ^ 2 : kˣ) : k) ^ j = 0 := by
    refine geom_sum_eq_zero_of_pow_eq_one ?_ ?_
    · rw [← Units.val_pow_eq_pow_val, hl, Units.val_one]
    · intro h1
      exact h2 (Units.ext h1)
  rw [e1, e2, s1, s2, zero_smul, zero_smul, sub_self, mul_zero, smul_zero, add_zero] at h
  exact h

/-- If `x K_μ = 0` then `x = 0`. -/
theorem eq_zero_of_mul_K_eq_zero {x : Uq k q R} {μ : Λ} (h : x * K k q R μ = 0) : x = 0 := by
  have h1 := congrArg (· * K k q R (-μ)) h
  simpa [mul_assoc] using h1

section RankOne

variable [Unique I]

/-- In rank one with `q_i ^ 2 ≠ 1` the generator `E i` is not zero. -/
theorem E_ne_zero_of_unique (R : LatticeDatum C Λ) (hq2 : (q ^ C.d default) ^ 2 ≠ 1) (i : I) :
    E k q R i ≠ 0 := by
  intro h
  have h1 := Sl2Weyl.adjointRep_E_apply q R
    (Sl2Weyl.val_sub_val_inv_ne_zero_of_sq_ne_one _ hq2) i
  rw [h, map_zero] at h1
  exact zero_ne_one h1

/-- In rank one with `q_i ^ 2 ≠ 1` the generator `F i` is not zero. -/
theorem F_ne_zero_of_unique (R : LatticeDatum C Λ) (hq2 : (q ^ C.d default) ^ 2 ≠ 1) (i : I) :
    F k q R i ≠ 0 := by
  intro h
  have h1 := Sl2Weyl.adjointRep_F_apply q R
    (Sl2Weyl.val_sub_val_inv_ne_zero_of_sq_ne_one _ hq2) i
  rw [h, map_zero] at h1
  exact zero_ne_one h1

/-- In rank one with `q_i ^ 2 ≠ 1` the element `K_α` of the simple root does not commute with
`E`. -/
theorem K_root_mul_E_ne (R : LatticeDatum C Λ) (hq2 : (q ^ C.d default) ^ 2 ≠ 1) (i : I) :
    K k q R (R.root default) * E k q R i ≠ E k q R i * K k q R (R.root default) := by
  intro h
  rw [K_mul_E, Subsingleton.elim i default, R.pairing_root, C.cartan_diag,
    zpow_natCast_mul_two] at h
  have hc : (((q ^ C.d default) ^ 2 : kˣ) : k) - 1 ≠ 0 :=
    sub_ne_zero.mpr fun h1 => hq2 (Units.ext h1)
  have h0 : ((((q ^ C.d default) ^ 2 : kˣ) : k) - 1) •
      (E k q R default * K k q R (R.root default)) = 0 := by
    rw [sub_smul, one_smul, h, sub_self]
  exact E_ne_zero_of_unique R hq2 default
    (eq_zero_of_mul_K_eq_zero ((smul_eq_zero.mp h0).resolve_left hc))

/-- In rank one with `q_i ^ 2 ≠ 1` the element `K_α` of the simple root does not commute with
`F`. -/
theorem K_root_mul_F_ne (R : LatticeDatum C Λ) (hq2 : (q ^ C.d default) ^ 2 ≠ 1) (i : I) :
    K k q R (R.root default) * F k q R i ≠ F k q R i * K k q R (R.root default) := by
  intro h
  rw [K_mul_F, Subsingleton.elim i default, R.pairing_root, C.cartan_diag, zpow_neg,
    zpow_natCast_mul_two] at h
  have hc : ((((q ^ C.d default) ^ 2)⁻¹ : kˣ) : k) - 1 ≠ 0 :=
    sub_ne_zero.mpr fun h1 => hq2 (inv_eq_one.mp (Units.ext h1))
  have h0 : (((((q ^ C.d default) ^ 2)⁻¹ : kˣ) : k) - 1) •
      (F k q R default * K k q R (R.root default)) = 0 := by
    rw [sub_smul, one_smul, h, sub_self]
  exact F_ne_zero_of_unique R hq2 default
    (eq_zero_of_mul_K_eq_zero ((smul_eq_zero.mp h0).resolve_left hc))

/-- In rank one, with torus the root lattice and `q` not a root of unity, no power of `E`
vanishes: `E ^ l` acts on the Weyl module of dimension `l + 1` by a matrix with the entry
`[l]!`. -/
theorem E_pow_ne_zero_of_generic (C : CartanDatum I) (hq : ∀ n : ℤ, q ^ n = 1 → n = 0) (i : I)
    (l : ℕ) : E k q (RootDatum.rootLattice C) i ^ l ≠ 0 := by
  have hv : ∀ n : ℤ, (q ^ C.d default) ^ n = 1 → n = 0 :=
    pow_zpow_eq_one q hq (C.d_pos default).ne'
  intro h
  have h1 := Sl2Weyl.rep_E_pow q (RootDatum.rootLattice C) (Sl2Weyl.rootLatticeWeight C l) l
    (val_sub_val_inv_ne_zero _ hv) (Sl2Weyl.rootLatticeWeight_root C l) i l
  rw [h, map_zero] at h1
  have h2 := congrFun (congrFun h1 0) (Fin.last l)
  rw [Matrix.zero_apply, Matrix.smul_apply, Sl2Weyl.EDiv_self_apply, smul_eq_mul, mul_one] at h2
  exact qFactorial_ne_zero _ hv l h2.symm

end RankOne

end Uq

section FiniteField

attribute [local instance] fact_prime_seven

/-- The unit `2` of the field with `7` elements.  It is a root of unity of order `3`. -/
def unitTwo : (ZMod 7)ˣ :=
  Units.mk0 2 (by decide)

/-- In the field with `7` elements, `2 ^ 3 = 1`. -/
theorem unitTwo_pow_three : unitTwo ^ 3 = 1 := by
  decide

/-- In the field with `7` elements, `2 ^ 2 ≠ 1`. -/
theorem unitTwo_sq_ne_one : unitTwo ^ 2 ≠ 1 := by
  decide

end FiniteField

end QuantumGroup
