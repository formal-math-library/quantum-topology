import Canon.Other.Proofs.QuantumGroup.GeneralizedCartanMatrix
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# The action of one-parameter subgroups on Bott–Samelson coordinates

For a word `w` in the colours, a weight given by the integers `l i` and a colour `j`, left
multiplication by `exp (c e_j)` of `exp (y₁ f_{w 1}) ⋯ exp (yₙ f_{w n}) v` is the substitution
`y_k ↦ y_k * Z_k ^ (-a j (w k))`, with the further factor `Z_k / Z_{k+1}` for `w k = j`, times
`Z_{n+1} ^ l j`; here `Z_k = 1 + c S_k` and `S_k` is the sum of the coordinates of colour `j`
before the position `k`. Its coefficients in `c` are the operators `dividedE`.

## Main definitions

* `Canon.BottSamelson.expSubst`: the substitution, an algebra homomorphism to power series.
* `Canon.BottSamelson.expAct`: the substitution times the multiplier of the weight.
* `Canon.BottSamelson.dividedE`: the coefficients of `expAct`.
* `Canon.BottSamelson.pairing`: the value at a simple coroot of the weight of a monomial.
-/

noncomputable section

open Finset MvPolynomial

namespace Canon.BottSamelson

variable {I : Type*} (C : GeneralizedCartanMatrix I) {n : ℕ} (w : Fin n → I) (l : I → ℤ)

/-- The value at the coroot `h i` of the weight `λ - ∑ m k • α (w k)`, for `l i = λ (h i)`. -/
def pairing (i : I) (m : Fin n →₀ ℕ) : ℤ :=
  l i - ∑ k, (m k : ℤ) * C.a i (w k)

@[simp] lemma pairing_zero (i : I) : pairing C w l i 0 = l i := by simp [pairing]

lemma pairing_add (l' : I → ℤ) (i : I) (m m' : Fin n →₀ ℕ) :
    pairing C w (l + l') i (m + m') = pairing C w l i m + pairing C w l' i m' := by
  simp only [pairing, Pi.add_apply, Finsupp.add_apply, Nat.cast_add, add_mul, sum_add_distrib]
  ring

/-- The weight of a coordinate: the colour of its position. -/
def letterWeight (k : Fin n) : I →₀ ℕ := Finsupp.single (w k) 1

variable {R : Type*} [CommRing R] [DecidableEq I]

/-- The sum of the coordinates of colour `j` at positions less than `k`. -/
def precedingSum (j : I) (k : ℕ) : MvPolynomial (Fin n) R :=
  ∑ p ∈ univ.filter (fun p : Fin n => (p : ℕ) < k ∧ w p = j), X p

@[simp] lemma precedingSum_zero (j : I) : precedingSum (R := R) w j 0 = 0 := by
  simp [precedingSum]

lemma precedingSum_succ (j : I) (k : Fin n) :
    precedingSum (R := R) w j (k + 1) = precedingSum w j k + if w k = j then X k else 0 := by
  simp only [precedingSum, sum_filter]
  rw [← Fintype.sum_ite_eq' k
      (fun p => if w p = j then (X p : MvPolynomial (Fin n) R) else 0), ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  rcases lt_trichotomy (p : ℕ) (k : ℕ) with h | h | h
  · simp [h, Nat.lt_succ_of_lt h, Fin.ne_of_val_ne h.ne]
  · obtain rfl : p = k := Fin.ext h
    simp
  · simp [h.not_gt, Nat.not_lt.2 (Nat.succ_le_of_lt h), Fin.ne_of_val_ne h.ne']

lemma one_add_X_mul_C_mul_mk {A : Type*} [CommRing A] (S : A) :
    (1 + PowerSeries.X * PowerSeries.C S) * PowerSeries.mk (fun p => (-S) ^ p) = 1 := by
  ext (_ | p)
  · simp [add_mul, mul_assoc]
  · simp [add_mul, mul_assoc, pow_succ']

/-- The unit `1 + c S` of power series in `c`. -/
def pivot (j : I) (k : ℕ) : (PowerSeries (MvPolynomial (Fin n) R))ˣ where
  val := 1 + PowerSeries.X * PowerSeries.C (precedingSum w j k)
  inv := PowerSeries.mk fun p => (-precedingSum w j k) ^ p
  val_inv := one_add_X_mul_C_mul_mk _
  inv_val := (mul_comm _ _).trans (one_add_X_mul_C_mul_mk _)

/-- The factor by which `exp (c e_j)` rescales the coordinate `k`. -/
def scale (j : I) (k : Fin n) : (PowerSeries (MvPolynomial (Fin n) R))ˣ :=
  pivot w j k ^ (-C.a j (w k)) * if w k = j then pivot w j k * (pivot w j (k + 1))⁻¹ else 1

/-- The substitution of `exp (c e_j)` in the coordinates. -/
def expSubst (j : I) : MvPolynomial (Fin n) R →ₐ[R] PowerSeries (MvPolynomial (Fin n) R) :=
  aeval fun k => PowerSeries.C (X k) *
    (scale (R := R) C w j k : PowerSeries (MvPolynomial (Fin n) R))

/-- The action of `exp (c e_j)` in the weight with values `l` on the coroots. -/
def expAct (j : I) : MvPolynomial (Fin n) R →ₗ[R] PowerSeries (MvPolynomial (Fin n) R) :=
  (LinearMap.mulLeft R
    ((pivot w j n ^ l j : (PowerSeries (MvPolynomial (Fin n) R))ˣ) :
      PowerSeries (MvPolynomial (Fin n) R))).comp (expSubst C w j).toLinearMap

lemma expAct_apply (j : I) (P : MvPolynomial (Fin n) R) :
    expAct C w l j P = ↑(pivot (R := R) w j n ^ l j) * expSubst C w j P := rfl

/-- The divided power `e_j ^ (p)` on the coordinates: the coefficient of `c ^ p` in `expAct`. -/
def dividedE (j : I) (p : ℕ) : Module.End R (MvPolynomial (Fin n) R) :=
  ((PowerSeries.coeff p).restrictScalars R).comp (expAct C w l j)

lemma dividedE_apply (j : I) (p : ℕ) (P : MvPolynomial (Fin n) R) :
    dividedE C w l j p P = PowerSeries.coeff p (expAct C w l j P) := rfl

lemma constantCoeff_pivot (j : I) (k : ℕ) :
    PowerSeries.constantCoeff (↑(pivot (R := R) w j k) : PowerSeries (MvPolynomial (Fin n) R)) = 1
    := by
  simp [pivot]

lemma map_constantCoeff_pivot (j : I) (k : ℕ) :
    Units.map (PowerSeries.constantCoeff (R := MvPolynomial (Fin n) R)).toMonoidHom
      (pivot (R := R) w j k) = 1 :=
  Units.ext (constantCoeff_pivot w j k)

lemma constantCoeff_zpow_pivot (j : I) (k : ℕ) (z : ℤ) :
    PowerSeries.constantCoeff
      (↑(pivot (R := R) w j k ^ z) : PowerSeries (MvPolynomial (Fin n) R)) = 1 := by
  have h : Units.map (PowerSeries.constantCoeff (R := MvPolynomial (Fin n) R)).toMonoidHom
      (pivot (R := R) w j k ^ z) = 1 := by
    rw [map_zpow, map_constantCoeff_pivot, one_zpow]
  exact congrArg Units.val h

lemma constantCoeff_scale (j : I) (k : Fin n) :
    PowerSeries.constantCoeff
      (↑(scale (R := R) C w j k) : PowerSeries (MvPolynomial (Fin n) R)) = 1 := by
  have h : Units.map (PowerSeries.constantCoeff (R := MvPolynomial (Fin n) R)).toMonoidHom
      (scale (R := R) C w j k) = 1 := by
    unfold scale
    split_ifs <;> simp only [map_mul, map_zpow, map_inv, map_constantCoeff_pivot,
      one_zpow, inv_one, mul_one]
  exact congrArg Units.val h

lemma constantCoeff_expSubst (j : I) (P : MvPolynomial (Fin n) R) :
    PowerSeries.constantCoeff (expSubst C w j P) = P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [expSubst, PowerSeries.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp =>
    rw [map_mul, map_mul, hp]
    simp [expSubst, constantCoeff_scale]

@[simp] lemma dividedE_zero (j : I) : dividedE (R := R) C w l j 0 = 1 := by
  refine LinearMap.ext fun P => ?_
  simp only [dividedE_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply, expAct_apply,
    map_mul, constantCoeff_zpow_pivot, constantCoeff_expSubst, one_mul, Module.End.one_apply]

section map

variable {S : Type*} [CommRing S] (φ : R →+* S)

lemma map_precedingSum (j : I) (k : ℕ) :
    MvPolynomial.map φ (precedingSum (R := R) w j k) = precedingSum w j k := by
  simp [precedingSum]

lemma map_pivot (j : I) (k : ℕ) :
    Units.map (PowerSeries.map (MvPolynomial.map φ)).toMonoidHom (pivot (R := R) w j k) =
      pivot w j k :=
  Units.ext (by simp [pivot, map_precedingSum])

lemma map_scale (j : I) (k : Fin n) :
    Units.map (PowerSeries.map (MvPolynomial.map φ)).toMonoidHom (scale (R := R) C w j k) =
      scale C w j k := by
  unfold scale
  split_ifs <;> simp only [map_mul, map_one, map_zpow, map_inv, map_pivot]

lemma map_expSubst (j : I) (P : MvPolynomial (Fin n) R) :
    PowerSeries.map (MvPolynomial.map φ) (expSubst C w j P) =
      expSubst C w j (MvPolynomial.map φ P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [expSubst, PowerSeries.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp =>
    rw [map_mul, map_mul, hp, map_mul (MvPolynomial.map φ), map_mul, MvPolynomial.map_X]
    congr 1
    simpa [expSubst] using congrArg (fun u : (PowerSeries (MvPolynomial (Fin n) S))ˣ =>
      PowerSeries.C (X k) * (u : PowerSeries (MvPolynomial (Fin n) S))) (map_scale C w φ j k)

lemma map_expAct (j : I) (P : MvPolynomial (Fin n) R) :
    PowerSeries.map (MvPolynomial.map φ) (expAct C w l j P) =
      expAct C w l j (MvPolynomial.map φ P) := by
  rw [expAct_apply, expAct_apply, map_mul, map_expSubst]
  congr 1
  have h : Units.map (PowerSeries.map (MvPolynomial.map φ)).toMonoidHom
      (pivot (R := R) w j n ^ l j) = pivot w j n ^ l j := by rw [map_zpow, map_pivot]
  exact congrArg Units.val h

lemma map_dividedE (j : I) (p : ℕ) (P : MvPolynomial (Fin n) R) :
    MvPolynomial.map φ (dividedE C w l j p P) = dividedE C w l j p (MvPolynomial.map φ P) := by
  rw [dividedE_apply, dividedE_apply, ← map_expAct, PowerSeries.coeff_map]

end map

section homogeneous

/-- A power series in `c` whose coefficient of `c ^ p` has weight `ν + p α_j`. -/
def IsShiftHomogeneous (j : I) (ν : I →₀ ℕ) (f : PowerSeries (MvPolynomial (Fin n) R)) : Prop :=
  ∀ p, IsWeightedHomogeneous (letterWeight w) (PowerSeries.coeff p f) (ν + p • Finsupp.single j 1)

variable {w}

omit [DecidableEq I] in
lemma IsShiftHomogeneous.mul {j : I} {ν ν' : I →₀ ℕ}
    {f g : PowerSeries (MvPolynomial (Fin n) R)} (hf : IsShiftHomogeneous w j ν f)
    (hg : IsShiftHomogeneous w j ν' g) : IsShiftHomogeneous w j (ν + ν') (f * g) := by
  intro p
  rw [PowerSeries.coeff_mul]
  refine IsWeightedHomogeneous.sum _ _ _ fun ab hab => ?_
  rw [← mem_antidiagonal.1 hab, add_smul, add_add_add_comm]
  exact (hf ab.1).mul (hg ab.2)

omit [DecidableEq I] in
lemma isShiftHomogeneous_C {j : I} {ν : I →₀ ℕ} {P : MvPolynomial (Fin n) R}
    (h : IsWeightedHomogeneous (letterWeight w) P ν) :
    IsShiftHomogeneous w j ν (PowerSeries.C P) := by
  intro p
  rcases p with _ | p
  · simpa using h
  · simpa using isWeightedHomogeneous_zero R (letterWeight w) _

variable (w)

lemma isWeightedHomogeneous_precedingSum (j : I) (k : ℕ) :
    IsWeightedHomogeneous (letterWeight w) (precedingSum (R := R) w j k)
      (Finsupp.single j 1) := by
  refine IsWeightedHomogeneous.sum _ _ _ fun p hp => ?_
  rw [← (mem_filter.1 hp).2.2]
  exact isWeightedHomogeneous_X R (letterWeight w) p

/-- The units both of which, with their inverses, are homogeneous of weight zero. -/
def shiftHomogeneousUnits (j : I) : Subgroup (PowerSeries (MvPolynomial (Fin n) R))ˣ where
  carrier := {u | IsShiftHomogeneous w j 0 (u : PowerSeries (MvPolynomial (Fin n) R)) ∧
    IsShiftHomogeneous w j 0 (↑u⁻¹ : PowerSeries (MvPolynomial (Fin n) R))}
  one_mem' := by
    have h : IsShiftHomogeneous w j 0 (1 : PowerSeries (MvPolynomial (Fin n) R)) := by
      simpa using isShiftHomogeneous_C (j := j) (isWeightedHomogeneous_one R (letterWeight w))
    exact ⟨by simpa using h, by simpa using h⟩
  mul_mem' {u v} hu hv := by
    constructor
    · simpa using hu.1.mul hv.1
    · simpa [mul_comm] using hv.2.mul hu.2
  inv_mem' {u} hu := ⟨hu.2, by simpa using hu.1⟩

lemma pivot_mem (j : I) (k : ℕ) : pivot (R := R) w j k ∈ shiftHomogeneousUnits w j := by
  have hS := isWeightedHomogeneous_precedingSum (R := R) w j k
  constructor
  · rintro (_ | _ | p)
    · simpa [pivot] using isWeightedHomogeneous_one R (letterWeight w)
    · simpa [pivot] using hS
    · simpa [pivot, PowerSeries.coeff_X] using isWeightedHomogeneous_zero R (letterWeight w) _
  · intro p
    have h : IsWeightedHomogeneous (letterWeight w) (-precedingSum (R := R) w j k)
        (Finsupp.single j 1) := by
      rw [← mem_weightedHomogeneousSubmodule] at hS ⊢
      exact Submodule.neg_mem _ hS
    simpa [pivot, zero_add] using h.pow p

variable {w}

lemma IsShiftHomogeneous.expSubst {j : I} {ν : I →₀ ℕ} {P : MvPolynomial (Fin n) R}
    (hP : IsWeightedHomogeneous (letterWeight w) P ν) :
    IsShiftHomogeneous w j ν (BottSamelson.expSubst C w j P) := by
  have hmon : ∀ (m : Fin n →₀ ℕ) (r : R),
      IsShiftHomogeneous w j (Finsupp.weight (letterWeight w) m)
        (BottSamelson.expSubst C w j (monomial m r)) := by
    intro m r
    induction m using Finsupp.induction generalizing r with
    | zero =>
      simpa [BottSamelson.expSubst, PowerSeries.algebraMap_apply] using
        isShiftHomogeneous_C (j := j) (isWeightedHomogeneous_C (letterWeight w) r)
    | single_add k e m hkm he ih =>
      clear hkm he
      rw [monomial_single_add, map_add, map_mul, map_pow]
      refine IsShiftHomogeneous.mul ?_ (ih r)
      rw [Finsupp.weight_single]
      have hk : IsShiftHomogeneous w j (letterWeight w k)
          (BottSamelson.expSubst C w j (X k : MvPolynomial (Fin n) R)) := by
        have hs : scale (R := R) C w j k ∈ shiftHomogeneousUnits w j := by
          unfold scale
          refine mul_mem (zpow_mem (pivot_mem w j k) _) ?_
          split_ifs
          · exact mul_mem (pivot_mem w j k) (inv_mem (pivot_mem w j _))
          · exact one_mem _
        simpa [BottSamelson.expSubst] using
          (isShiftHomogeneous_C (j := j) (isWeightedHomogeneous_X R (letterWeight w) k)).mul hs.1
      induction e with
      | zero =>
        simpa using isShiftHomogeneous_C (j := j) (isWeightedHomogeneous_one R (letterWeight w))
      | succ e ihe => simpa [pow_succ, succ_nsmul] using ihe.mul hk
  intro p
  rw [P.as_sum, map_sum, map_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun m hm => ?_
  have := hmon m (coeff m P) p
  rwa [hP (mem_support_iff.1 hm)] at this

/-- The divided power `e_j ^ (p)` raises weights by `p α_j`. -/
lemma isWeightedHomogeneous_dividedE {j : I} {p : ℕ} {ν : I →₀ ℕ}
    {P : MvPolynomial (Fin n) R} (hP : IsWeightedHomogeneous (letterWeight w) P ν) :
    IsWeightedHomogeneous (letterWeight w) (dividedE C w l j p P) (ν + p • Finsupp.single j 1) := by
  have h := ((zpow_mem (pivot_mem (R := R) w j n) (l j)).1.mul
    (IsShiftHomogeneous.expSubst C (j := j) hP)) p
  rwa [zero_add] at h

end homogeneous

end Canon.BottSamelson

end
