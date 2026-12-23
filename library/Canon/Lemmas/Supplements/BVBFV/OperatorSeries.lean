/-
Power series in an operator on functions with series as values.
-/
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Power series in an operator

Let `H` be a space of functions with values in `A⟦X⟧` that has the sums `∑ Xⁱ Fᵢ` of its sequences,
and let `M` be a linear operator on `H`.  Every series `f` gives an operator
`f (X M) = ∑ fᵢ Xⁱ Mⁱ`, and products of series give compositions.  So `1 + X M` lies on the
one-parameter group `(1 + X M) ^ t`, whose generator is `log (1 + X M)`.

## Main definitions

* `Supplements.orderSum`: the sum `∑ Xⁱ Fᵢ`.
* `Supplements.operatorSeries`: the operator `f (X M)`.

## Main results

* `Supplements.operatorSeries_mul`: **products give compositions.**

This file contains lemmas and auxiliary definitions only.
-/

open Finset

noncomputable section

namespace Supplements

variable {α β A : Type*} [CommRing A]

/-- The sum `∑ Xⁱ xᵢ` of a sequence of series. -/
def seqSum : (ℕ → PowerSeries A) →ₗ[PowerSeries A] PowerSeries A where
  toFun x := PowerSeries.mk fun k => ∑ p ∈ antidiagonal k, PowerSeries.coeff p.2 (x p.1)
  map_add' x y := PowerSeries.ext fun k => by simp [sum_add_distrib]
  map_smul' z x := PowerSeries.ext fun k => by
    simp only [PowerSeries.coeff_mk, Pi.smul_apply, smul_eq_mul, PowerSeries.coeff_mul, mul_sum,
      RingHom.id_apply]
    rw [sum_sigma', sum_sigma']
    refine sum_nbij' (fun x => ⟨(x.2.1, x.1.1 + x.2.2), (x.1.1, x.2.2)⟩)
      (fun x => ⟨(x.2.1, x.1.1 + x.2.2), (x.1.1, x.2.2)⟩) ?_ ?_ ?_ ?_ ?_ <;>
      aesop (add simp [add_left_comm])

/-- The sum `∑ Xⁱ Fᵢ` of a sequence of functions. -/
def orderSum (F : ℕ → α → PowerSeries A) (l : α) : PowerSeries A :=
  seqSum fun i => F i l

theorem coeff_orderSum (F : ℕ → α → PowerSeries A) (l : α) (k : ℕ) :
    PowerSeries.coeff k (orderSum F l) =
      ∑ p ∈ antidiagonal k, PowerSeries.coeff p.2 (F p.1 l) :=
  PowerSeries.coeff_mk k fun k => ∑ p ∈ antidiagonal k, PowerSeries.coeff p.2 (F p.1 l)

/-- The first term and the others. -/
theorem orderSum_eq (F : ℕ → α → PowerSeries A) :
    orderSum F = F 0 + (PowerSeries.X : PowerSeries A) • orderSum fun i => F (i + 1) := by
  funext l
  refine PowerSeries.ext fun k => ?_
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, coeff_orderSum]
  cases k with
  | zero => simp
  | succ k => rw [Nat.sum_antidiagonal_succ, PowerSeries.coeff_succ_X_mul, coeff_orderSum]

/-- A space of functions that has the sums of its sequences. -/
def HasOrderSums (H : Submodule (PowerSeries A) (α → PowerSeries A)) : Prop :=
  ∀ F : ℕ → α → PowerSeries A, (∀ i, F i ∈ H) → orderSum F ∈ H

variable {H : Submodule (PowerSeries A) (α → PowerSeries A)}
  {K : Submodule (PowerSeries A) (β → PowerSeries A)}

/-- The sum of a sequence in a space that has these sums. -/
def HasOrderSums.sum (hH : HasOrderSums H) (F : ℕ → H) : H :=
  ⟨orderSum fun i => F i, hH _ fun i => (F i).2⟩

/-- Functions with equal coefficients. -/
theorem ext_coeff {F G : H}
    (h : ∀ l k, PowerSeries.coeff k ((F : α → PowerSeries A) l) = PowerSeries.coeff k (G.1 l)) :
    F = G :=
  Subtype.ext (funext fun l => PowerSeries.ext (h l))

theorem HasOrderSums.coeff_sum (hH : HasOrderSums H) (F : ℕ → H) (l : α) (k : ℕ) :
    PowerSeries.coeff k ((hH.sum F : α → PowerSeries A) l) =
      ∑ p ∈ antidiagonal k, PowerSeries.coeff p.2 ((F p.1 : α → PowerSeries A) l) :=
  coeff_orderSum (fun i => (F i : α → PowerSeries A)) l k

theorem HasOrderSums.sum_eq (hH : HasOrderSums H) (F : ℕ → H) :
    hH.sum F = F 0 + (PowerSeries.X : PowerSeries A) • hH.sum fun i => F (i + 1) :=
  Subtype.ext (orderSum_eq fun i => (F i : α → PowerSeries A))

/-- **Linear maps respect the sums.** -/
theorem HasOrderSums.map_sum (hH : HasOrderSums H) (hK : HasOrderSums K)
    (T : H →ₗ[PowerSeries A] K) (F : ℕ → H) : T (hH.sum F) = hK.sum fun i => T (F i) := by
  refine ext_coeff fun l k => ?_
  induction k generalizing F with
  | zero => rw [hH.sum_eq, hK.sum_eq, map_add, map_smul]; simp
  | succ k ih =>
    rw [hH.sum_eq, hK.sum_eq, map_add, map_smul]
    simp only [Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      _root_.map_add, PowerSeries.coeff_succ_X_mul, ih]

/-- Sums of sums. -/
theorem HasOrderSums.sum_sum (hH : HasOrderSums H) (F : ℕ → ℕ → H) :
    hH.sum (fun i => hH.sum (F i)) = hH.sum fun k => ∑ p ∈ antidiagonal k, F p.1 p.2 := by
  refine ext_coeff fun l k => ?_
  simp only [hH.coeff_sum, Submodule.coe_sum, Finset.sum_apply, _root_.map_sum]
  rw [sum_sigma', sum_sigma']
  refine sum_nbij' (fun x => ⟨(x.1.1 + x.2.1, x.2.2), (x.1.1, x.2.1)⟩)
    (fun x => ⟨(x.2.1, x.2.2 + x.1.2), (x.2.2, x.1.2)⟩) ?_ ?_ ?_ ?_ ?_ <;>
    aesop (add simp [add_assoc])

/-- Sums are additive. -/
theorem HasOrderSums.sum_add (hH : HasOrderSums H) (F G : ℕ → H) :
    hH.sum (F + G) = hH.sum F + hH.sum G :=
  ext_coeff fun l k => by
    simp only [Submodule.coe_add, Pi.add_apply, hH.coeff_sum, _root_.map_add, sum_add_distrib]

variable (hH : HasOrderSums H) (M : Module.End (PowerSeries A) H)

/-- The operator `f (X M) = ∑ fᵢ Xⁱ Mⁱ`. -/
def operatorSeries (f : PowerSeries A) : Module.End (PowerSeries A) H where
  toFun F := hH.sum fun i => PowerSeries.C (PowerSeries.coeff i f) • (M ^ i) F
  map_add' F G := by
    rw [← hH.sum_add]
    exact congrArg hH.sum (funext fun i => by rw [map_add, smul_add, Pi.add_apply])
  map_smul' z F := by
    refine Eq.trans (congrArg hH.sum (funext fun i => ?_))
      (hH.map_sum hH (z • LinearMap.id) _).symm
    rw [map_smul, smul_comm]
    rfl

variable (f g : PowerSeries A) (F : H)

theorem operatorSeries_apply : operatorSeries hH M f F =
    hH.sum fun i => PowerSeries.C (PowerSeries.coeff i f) • (M ^ i) F :=
  rfl

theorem coeff_operatorSeries (l : α) (k : ℕ) :
    PowerSeries.coeff k ((operatorSeries hH M f F : α → PowerSeries A) l) =
      ∑ p ∈ antidiagonal k, PowerSeries.coeff p.1 f *
        PowerSeries.coeff p.2 (((M ^ p.1) F : α → PowerSeries A) l) := by
  rw [operatorSeries_apply, hH.coeff_sum]
  exact sum_congr rfl fun p _ => PowerSeries.coeff_C_mul _ _ _

/-- **Products of series give compositions.** -/
theorem operatorSeries_mul :
    operatorSeries hH M (f * g) F = operatorSeries hH M f (operatorSeries hH M g F) := by
  symm
  rw [operatorSeries_apply, operatorSeries_apply hH M g]
  refine Eq.trans (congrArg hH.sum (funext fun i =>
    hH.map_sum hH (PowerSeries.C (PowerSeries.coeff i f) • M ^ i) _)) ((hH.sum_sum _).trans
      (congrArg hH.sum (funext fun k => ?_)))
  rw [PowerSeries.coeff_mul, _root_.map_sum, sum_smul]
  refine sum_congr rfl fun p hp => ?_
  rw [LinearMap.smul_apply, map_smul, smul_smul, ← _root_.map_mul, ← Module.End.mul_apply,
    ← pow_add, mem_antidiagonal.1 hp]

theorem operatorSeries_add :
    operatorSeries hH M (f + g) F = operatorSeries hH M f F + operatorSeries hH M g F :=
  ext_coeff fun l k => by
    simp only [Submodule.coe_add, Pi.add_apply, coeff_operatorSeries, _root_.map_add, add_mul,
      sum_add_distrib]

theorem operatorSeries_one : operatorSeries hH M 1 F = F := by
  refine ext_coeff fun l k => ?_
  rw [coeff_operatorSeries]
  cases k with
  | zero => simp
  | succ k => simp [Nat.sum_antidiagonal_succ, PowerSeries.coeff_one]

theorem operatorSeries_X :
    operatorSeries hH M PowerSeries.X F = (PowerSeries.X : PowerSeries A) • M F := by
  refine ext_coeff fun l k => ?_
  rw [coeff_operatorSeries, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
  cases k with
  | zero => simp
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, Nat.sum_antidiagonal_succ]
    cases k with
    | zero => simp
    | succ k => simp [Nat.sum_antidiagonal_succ, PowerSeries.coeff_X]

/-- Where all powers of `M` vanish, series in `M` do. -/
theorem operatorSeries_apply_eq_zero {l : α} (h : ∀ i, ((M ^ i) F : α → PowerSeries A) l = 0) :
    (operatorSeries hH M f F : α → PowerSeries A) l = 0 :=
  PowerSeries.ext fun k => by simp [coeff_operatorSeries, h]

theorem eq_of_X_mul_eq {x y : PowerSeries A} (h : PowerSeries.X * x = PowerSeries.X * y) : x = y :=
  PowerSeries.ext fun k => by simpa using congrArg (PowerSeries.coeff (k + 1)) h

/-- An operator that is the identity in order zero is `1 + X M`. -/
theorem exists_eq_add_X_smul (hX : ∀ F, (PowerSeries.X : PowerSeries A) • F ∈ H → F ∈ H)
    {u : Module.End (PowerSeries A) H} (hu : ∀ (F : H) l, PowerSeries.constantCoeff
      ((u F : α → PowerSeries A) l) = PowerSeries.constantCoeff ((F : α → PowerSeries A) l)) :
    ∃ M : Module.End (PowerSeries A) H, ∀ F, u F = F + (PowerSeries.X : PowerSeries A) • M F := by
  have hex : ∀ F : H, ∃ G : H, u F = F + (PowerSeries.X : PowerSeries A) • G := fun F => by
    let G : α → PowerSeries A := fun l =>
      PowerSeries.mk fun k => PowerSeries.coeff (k + 1) ((u F - F : H).1 l)
    have hG : (PowerSeries.X : PowerSeries A) • G = (u F - F : H).1 := funext fun l => by
      refine PowerSeries.ext fun k => ?_
      rw [Pi.smul_apply, smul_eq_mul]
      cases k with
      | zero => simp [hu]
      | succ k => rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
    exact ⟨⟨G, hX G (hG ▸ (u F - F).2)⟩, eq_add_of_sub_eq' (Subtype.ext hG.symm)⟩
  choose M hM using hex
  have hcancel : ∀ F G : H, (PowerSeries.X : PowerSeries A) • F =
      (PowerSeries.X : PowerSeries A) • G → F = G := fun F G h => Subtype.ext (funext fun l =>
    eq_of_X_mul_eq (congrFun (congrArg Subtype.val h) l))
  have hX' : ∀ F, (PowerSeries.X : PowerSeries A) • M F = u F - F := fun F => by
    rw [hM]
    abel
  exact ⟨{ toFun := M
           map_add' := fun F G => hcancel _ _ (by rw [smul_add, hX', hX', hX', map_add]; abel)
           map_smul' := fun z F => hcancel _ _ (by
             rw [hX', map_smul, RingHom.id_apply, smul_comm, hX', smul_sub]) }, hM⟩

end Supplements
