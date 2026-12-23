/-
The relations of the currents of a tensor product of loop modules.
-/
import Canon.Lemmas.QuantumAffine.LoopExistence.Presentation
import Canon.Lemmas.QuantumGroup.QuantizedEnvelopingTensor
import Canon.Lemmas.StatementNotions.MeromorphicTensor.LoopTensor.Kernel

/-!
# The relations of the currents of a tensor product

Two commuting families with the relations of a quantum loop algebra, whose currents have coprime
recurrences, give a third one: the raising currents are those of the first family plus those of the
second dressed by the series of the first, the lowering currents the mirror image, and the series
are the products.

## Main definitions

* `StatementNotions.MeromorphicTensor.tensorCurrent`: the currents.

## Main results

* `StatementNotions.MeromorphicTensor.loopRelations_tensor`
-/

noncomputable section

open Polynomial Finset LinearRecurrence
open QuantumGroup QuantumGroup.GTL QuantumGroup.QuantumAffine

namespace StatementNotions.MeromorphicTensor

section Series

variable {A : Type*} [Ring A] [Algebra ℂ A] {a : ℂ} {u : ℤˣ} {φ θ x : ℤ → A}

omit [Algebra ℂ A] in
/-- More terms may be added to the sum. -/
theorem seriesMul_eq_sum (hθ : ∀ n, (u : ℤ) * n < 0 → θ n = 0) {n : ℤ} {N : ℕ}
    (hN : n.natAbs < N) :
    seriesMul u φ θ n = ∑ j ∈ range N, φ ((u : ℤ) * j) * θ (n - (u : ℤ) * j) := by
  refine sum_subset (range_mono hN) fun j _ hj => ?_
  rw [hθ, mul_zero]
  rw [mem_range, not_lt] at hj
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp <;> omega

omit [Algebra ℂ A] in
/-- Series with commuting coefficients commute. -/
theorem seriesMul_comm (hφ : ∀ n, (u : ℤ) * n < 0 → φ n = 0) (hθ : ∀ n, (u : ℤ) * n < 0 → θ n = 0)
    (hc : ∀ m n, Commute (φ m) (θ n)) (n : ℤ) : seriesMul u φ θ n = seriesMul u θ φ n := by
  have hu : (u : ℤ) * (u : ℤ) = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  rcases lt_or_ge ((u : ℤ) * n) 0 with hn | hn
  · have hlt : ∀ j : ℕ, (u : ℤ) * (n - (u : ℤ) * j) < 0 := fun j => by
      rw [mul_sub, ← mul_assoc, hu]; omega
    exact (sum_eq_zero fun j _ => by rw [hθ _ (hlt j), mul_zero]).trans
      (sum_eq_zero fun j _ => by rw [hφ _ (hlt j), mul_zero]).symm
  · have hn' : n = (u : ℤ) * n.natAbs := by
      rcases Int.units_eq_one_or u with rfl | rfl <;>
        simp only [Units.val_neg, Units.val_one, neg_one_mul, one_mul] at hn ⊢ <;> omega
    rw [seriesMul, ← sum_range_reflect]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [(hc _ _).eq, Nat.add_sub_cancel, Nat.cast_sub (by omega), mul_sub, ← hn', sub_sub_cancel]

/-- The product of two series exchanges with a current if one of them does and the other commutes
with it. -/
theorem Exchanges.seriesMul (h : Exchanges a θ x) (hθ : ∀ n, (u : ℤ) * n < 0 → θ n = 0)
    (hc : ∀ m n, Commute (φ m) (x n)) : Exchanges a (seriesMul u φ θ) x := fun n l => by
  rw [seriesMul_eq_sum (φ := φ) hθ (show (n + 1).natAbs < n.natAbs + 2 by omega),
    seriesMul_eq_sum (φ := φ) hθ (show n.natAbs < n.natAbs + 2 by omega)]
  simp only [sum_mul, mul_sum, smul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  have := congrArg (φ ((u : ℤ) * j) * ·) (h (n - (u : ℤ) * j) l)
  simp only [mul_sub, mul_smul_comm, ← mul_assoc, (hc _ _).eq] at this ⊢
  rwa [show n + 1 - (u : ℤ) * j = n - (u : ℤ) * j + 1 by ring]

end Series

variable {I : Type} {A : Type*} [Ring A] [Algebra ℂ A] {C : CartanDatum I} {q : ℂˣ}
  {k : I → Aˣ} {x φ : ℤˣ → I → ℤ → A}

section Factor

variable (h : LoopRelations C q k x φ)
include h

/-- The series exchange with the currents. -/
theorem exchanges_series (u s : ℤˣ) (i j : I) :
    Exchanges ((qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ) (φ u i) (x s j) := fun n l => by
  linear_combination (norm := module) h.exchange u s i j n l

/-- The difference of the two series exchanges with the currents. -/
theorem exchanges_sub (s : ℤˣ) (i j : I) :
    Exchanges ((qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ)
      (fun n => φ 1 i n - φ (-1) i n) (x s j) := fun n l => by
  simp only [sub_mul, mul_sub, smul_sub]
  linear_combination (norm := abel) exchanges_series h 1 s i j n l -
    exchanges_series h (-1) s i j n l

/-- The difference of the two series satisfies the recurrence of the currents. -/
theorem isGeneratingPoly_sub (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i)) {p : ℂ[X]}
    (hp : ∀ i m, IsGeneratingPoly p fun n : ℕ => x 1 i (m + n)) (i : I) (m : ℤ) :
    IsGeneratingPoly p fun n : ℕ => φ 1 i (m + n) - φ (-1) i (m + n) := by
  have hv : (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ) ≠ 0 := by
    rw [Units.val_inv_eq_inv_val]
    exact _root_.QuantumAffine.sub_inv_ne_zero_of_not_isOfFinOrder (hq i)
  have := isGeneratingPoly_map (hp i m) (((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ)) •
    (LinearMap.mulRight ℂ (x (-1) i 0) - LinearMap.mulLeft ℂ (x (-1) i 0)))
  refine Eq.mp (congrArg (IsGeneratingPoly p) (funext fun n => ?_)) this
  have e := h.x_comm i (m + n) 0
  rw [Ring.lie_def, add_zero] at e
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.mulRight_apply,
    LinearMap.mulLeft_apply, e, smul_inv_smul₀ hv]

end Factor

/-- The generators of two families commute. -/
structure CommutingFamilies (x₁ φ₁ x₂ φ₂ : ℤˣ → I → ℤ → A) : Prop where
  /-- The currents commute. -/
  x_x : ∀ s t i j m n, Commute (x₁ s i m) (x₂ t j n)
  /-- The currents of the first family commute with the series of the second. -/
  x_φ : ∀ s t i j m n, Commute (x₁ s i m) (φ₂ t j n)
  /-- The series of the first family commute with the currents of the second. -/
  φ_x : ∀ s t i j m n, Commute (φ₁ s i m) (x₂ t j n)
  /-- The series commute. -/
  φ_φ : ∀ s t i j m n, Commute (φ₁ s i m) (φ₂ t j n)

omit [Algebra ℂ A] in
/-- Commuting is symmetric. -/
theorem CommutingFamilies.symm {x₁ φ₁ x₂ φ₂ : ℤˣ → I → ℤ → A}
    (h : CommutingFamilies x₁ φ₁ x₂ φ₂) : CommutingFamilies x₂ φ₂ x₁ φ₁ where
  x_x _ _ _ _ _ _ := (h.x_x _ _ _ _ _ _).symm
  x_φ _ _ _ _ _ _ := (h.φ_x _ _ _ _ _ _).symm
  φ_x _ _ _ _ _ _ := (h.x_φ _ _ _ _ _ _).symm
  φ_φ _ _ _ _ _ _ := (h.φ_φ _ _ _ _ _ _).symm

variable {p r : ℂ[X]}

/-- The second summand of a current of the tensor product. -/
def dressedCurrent (K : ShiftKernel p r) (φ x : ℤˣ → I → ℤ → A) (s : ℤˣ) (i : I) : ℤ → A :=
  K.dressed (φ 1 i) (fun n => φ 1 i n - φ (-1) i n) (x s i)

/-- An element commuting with the series and the current commutes with the second summand. -/
theorem commute_dressedCurrent (K : ShiftKernel p r) {φ x : ℤˣ → I → ℤ → A} {s : ℤˣ} {i : I} {z : A}
    (hφ : ∀ u m, Commute (φ u i m) z) (hx : ∀ n, Commute (x s i n) z) (n : ℤ) :
    Commute (dressedCurrent K φ x s i n) z :=
  K.commute_dressed (hφ _ _) (fun _ => (hφ _ _).sub_left (hφ _ _)) hx n

variable {k₁ k₂ : I → Aˣ} {x₁ x₂ φ₁ φ₂ : ℤˣ → I → ℤ → A}
  (h₁ : LoopRelations C q k₁ x₁ φ₁) (h₂ : LoopRelations C q k₂ x₂ φ₂)
  (hc : CommutingFamilies x₁ φ₁ x₂ φ₂) (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i))
  (K : ShiftKernel p r) (hp : ∀ s i m, IsGeneratingPoly p fun n : ℕ => x₁ s i (m + n))
  (hr : ∀ s i m, IsGeneratingPoly r fun n : ℕ => x₂ s i (m + n))

include h₁ hc hq hp hr in
/-- The second summand exchanges with the currents of the first factor. -/
theorem exchanges_dressedCurrent (s t : ℤˣ) (i j : I) :
    Exchanges ((qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ) (dressedCurrent K φ₁ x₂ t i)
      (x₁ s j) :=
  K.exchanges_dressed (fun _ _ => hc.x_x _ _ _ _ _ _) (h₁.φ_eq_zero 1 i _ (by simp))
    (by simp [h₁.φ_eq_zero (-1) i 1 (by simp)]) (exchanges_series h₁ 1 s i j)
    (exchanges_sub h₁ s i j) (isGeneratingPoly_sub h₁ hq (hp 1) i) (hr t i)

omit h₁ h₂ in
/-- The parameters do not depend on the order of the nodes. -/
theorem qPow_zpow_comm (s : ℤˣ) (i j : I) :
    qPow C q i ^ ((s : ℤ) * C.cartan i j) = qPow C q j ^ ((s : ℤ) * C.cartan j i) := by
  rw [qPow, qPow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_left_comm, C.symm,
    mul_left_comm]

include h₁ h₂ hc hq hp hr in
/-- The sums of the two summands have the quadratic relations. -/
theorem exchanges_add_dressedCurrent (s : ℤˣ) (i j : I) :
    Exchanges ((qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ)
      (fun n => x₁ s i n + dressedCurrent K φ₁ x₂ s i n)
      (fun n => x₁ s j n + dressedCurrent K φ₁ x₂ s j n) := by
  have hφ : ∀ u m n, Commute (φ₁ u i m) (dressedCurrent K φ₁ x₂ s j n) := fun u m n =>
    (commute_dressedCurrent K (fun _ _ => h₁.φ_comm _ _ _ _ _ _)
      (fun _ => (hc.φ_x _ _ _ _ _ _).symm) n).symm
  refine Exchanges.add (Exchanges.symm (Exchanges.add ?_ ?_)) (Exchanges.symm (Exchanges.add ?_ ?_))
  · rw [qPow_zpow_comm]
    exact fun n l => h₁.x_exchange s j i n l
  · rw [qPow_zpow_comm]
    exact exchanges_dressedCurrent h₁ hc hq K hp hr s s j i
  · exact (exchanges_dressedCurrent h₁ hc hq K hp hr s s i j).symm
  · refine Exchanges.symm (K.exchanges_dressed_left (Exchanges.symm ?_) (hφ 1 0)
      fun m n => (hφ 1 m n).sub_left (hφ (-1) m n))
    rw [qPow_zpow_comm]
    exact K.exchanges_dressed_left (fun n l => h₂.x_exchange s j i n l)
      (fun _ => hc.φ_x _ _ _ _ _ _) fun _ _ => (hc.φ_x _ _ _ _ _ _).sub_left (hc.φ_x _ _ _ _ _ _)

include h₁ h₂ hc hq hp hr in
/-- The second summands of currents of opposite signs commute. -/
theorem commute_dressedCurrent_dressedCurrent (i j : I) (k l : ℤ) :
    Commute (dressedCurrent K φ₁ x₂ 1 i k) (dressedCurrent K.swap φ₂ x₁ (-1) j l) := by
  set D := dressedCurrent K φ₁ x₂ 1 i
  set G := dressedCurrent K.swap φ₂ x₁ (-1) j
  set v := qPow C q i ^ C.cartan i j with hv
  have hD : Exchanges (v : ℂ)⁻¹ D (x₁ (-1) j) := by
    simpa [hv, zpow_neg] using exchanges_dressedCurrent h₁ hc hq K hp hr (-1) 1 i j
  have hG : Exchanges (v : ℂ) G (x₂ 1 i) := by
    have := exchanges_dressedCurrent h₂ hc.symm hq K.swap hr hp 1 (-1) j i
    rwa [qPow_zpow_comm, Units.val_one, one_mul] at this
  have hφ : ∀ u m t, Commute (φ₁ u i m)
      (K.swap.mode (φ₂ 1 j) (fun n => φ₂ 1 j n - φ₂ (-1) j n) t) := fun u m t =>
    (K.swap.commute_mode (hc.φ_φ _ _ _ _ _ _).symm
      (fun _ => (hc.φ_φ _ _ _ _ _ _).symm.sub_left (hc.φ_φ _ _ _ _ _ _).symm) t).symm
  set T : ℤ → ℤ → A := fun k l => D k * G l - G l * D k
  have hT : ∀ k l, T (k + 1) l = (v : ℂ) • T k (l + 1) ∧ (v : ℂ) • T (k + 1) l = T k (l + 1) :=
    commutator_of_exchanges v.ne_zero (K.dressed_eq_sum _ _ _) (K.swap.dressed_eq_sum _ _ _)
      (fun t _ => K.commute_mode (hc.φ_x _ _ _ _ _ _)
        (fun _ => (hc.φ_x _ _ _ _ _ _).sub_left (hc.φ_x _ _ _ _ _ _)) t)
      (fun t _ => K.swap.commute_mode (hc.symm.φ_x _ _ _ _ _ _)
        (fun _ => (hc.symm.φ_x _ _ _ _ _ _).sub_left (hc.symm.φ_x _ _ _ _ _ _)) t)
      (fun s t => K.commute_mode (hφ _ _ t) (fun _ => (hφ _ _ t).sub_left (hφ _ _ t)) s)
      (fun _ _ => (hc.x_x _ _ _ _ _ _).symm) hD hG
  refine sub_eq_zero.1 (show T k l = 0 from ?_)
  by_cases hv1 : v = 1
  · have hT' : ∀ k l, T (k + 1) l = T k (l + 1) := fun k l => by
      rw [(hT k l).1, hv1, Units.val_one, one_smul]
    have h0 := K.sum_sub (b := fun m n => T n m)
      (fun m n => isGeneratingPoly_map (K.swap.isGeneratingPoly_dressed (hp (-1) j) m)
        (LinearMap.mulLeft ℂ (D n) - LinearMap.mulRight ℂ (D n)))
      (fun m n => isGeneratingPoly_map (K.isGeneratingPoly_dressed (hr 1 i) n)
        (LinearMap.mulRight ℂ (G m) - LinearMap.mulLeft ℂ (G m))) l k
    rw [← h0, sub_eq_zero]
    refine sum_congr rfl fun t _ => ?_
    beta_reduce
    rw [add_right_comm, hT', add_right_comm l]
  · have hv2 : (1 : ℂ) - v * v ≠ 0 := by
      rw [sub_ne_zero]
      intro e
      have hc0 : C.cartan i j ≠ 0 := fun h0 => hv1 (by rw [hv, h0, zpow_zero])
      refine hq i (isOfFinOrder_iff_zpow_eq_one.2 ⟨C.cartan i j + C.cartan i j, by omega, ?_⟩)
      rw [zpow_add]
      exact (Units.ext e).symm
    obtain ⟨h1, h2⟩ := hT (k - 1) l
    rw [sub_add_cancel] at h1 h2
    rw [← h2, smul_smul] at h1
    refine (smul_eq_zero_iff_right hv2).1 ?_
    rw [sub_smul, one_smul, ← h1, sub_self]

include h₁ h₂ hc in
/-- The products of the series exchange with the currents of the tensor product. -/
theorem exchanges_seriesMul (u s : ℤˣ) (i j : I) :
    Exchanges ((qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ) (seriesMul u (φ₁ u i) (φ₂ u i))
      (fun n => x₁ s j n + dressedCurrent K φ₁ x₂ s j n) := by
  refine Exchanges.symm (Exchanges.add (Exchanges.symm ?_) ?_)
  · rw [show seriesMul u (φ₁ u i) (φ₂ u i) = seriesMul u (φ₂ u i) (φ₁ u i) from funext
      (seriesMul_comm (h₁.φ_eq_zero u i) (h₂.φ_eq_zero u i) fun _ _ => hc.φ_φ _ _ _ _ _ _)]
    exact (exchanges_series h₁ u s i j).seriesMul (h₁.φ_eq_zero u i)
      fun _ _ => (hc.x_φ _ _ _ _ _ _).symm
  · have hφ : ∀ t m n, Commute (φ₁ t j m) (seriesMul u (φ₁ u i) (φ₂ u i) n) := fun t m n =>
      Commute.sum_right _ _ _ fun _ _ =>
        (h₁.φ_comm _ _ _ _ _ _).mul_right (hc.φ_φ _ _ _ _ _ _)
    exact K.exchanges_dressed_left (Exchanges.symm ((exchanges_series h₂ u s i j).seriesMul
      (h₂.φ_eq_zero u i) fun _ _ => hc.φ_x _ _ _ _ _ _)) (hφ 1 0)
      fun _ _ => (hφ _ _ _).sub_left (hφ _ _ _)

include h₁ h₂ hc hq hp hr in
/-- The commutator of two currents of the tensor product. -/
theorem commutator_currents (i j : I) (k l : ℤ) :
    ⁅x₁ 1 i k + dressedCurrent K φ₁ x₂ 1 i k,
        x₂ (-1) j l + dressedCurrent K.swap φ₂ x₁ (-1) j l⁆ =
      K.dressed (φ₁ 1 i) (fun n => φ₁ 1 i n - φ₁ (-1) i n) (fun k => ⁅x₂ 1 i k, x₂ (-1) j l⁆) k +
        K.swap.dressed (φ₂ 1 j) (fun n => φ₂ 1 j n - φ₂ (-1) j n)
          (fun l => ⁅x₁ 1 i k, x₁ (-1) j l⁆) l := by
  simp only [Ring.lie_def, ShiftKernel.dressed_sub, ShiftKernel.dressed_mul]
  rw [K.mul_dressed (hc.φ_x _ _ _ _ _ _)
      fun _ => (hc.φ_x _ _ _ _ _ _).sub_left (hc.φ_x _ _ _ _ _ _),
    K.swap.mul_dressed (hc.x_φ _ _ _ _ _ _).symm
      fun _ => (hc.x_φ _ _ _ _ _ _).symm.sub_left (hc.x_φ _ _ _ _ _ _).symm]
  have e1 := (commute_dressedCurrent_dressedCurrent h₁ h₂ hc hq K hp hr i j k l).eq
  have e2 := (hc.x_x 1 (-1) i j k l).eq
  simp only [dressedCurrent] at e1 ⊢
  simp only [add_mul, mul_add, e1, e2]
  abel

include h₁ h₂ hc hq hp hr in
/-- The commutator of two currents of the tensor product at one node. -/
theorem commutator_currents_self (i : I) (k l : ℤ) :
    ⁅x₁ 1 i k + dressedCurrent K φ₁ x₂ 1 i k,
        x₂ (-1) i l + dressedCurrent K.swap φ₂ x₁ (-1) i l⁆ =
      ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹ • (seriesMul 1 (φ₁ 1 i) (φ₂ 1 i) (k + l) -
        seriesMul (-1) (φ₁ (-1) i) (φ₂ (-1) i) (k + l)) := by
  rw [commutator_currents h₁ h₂ hc hq K hp hr]
  simp only [h₁.x_comm, h₂.x_comm, ShiftKernel.dressed_smul]
  rw [K.dressed_shift _ _ (fun n => φ₂ 1 i n - φ₂ (-1) i n), ← smul_add]
  simp only [add_comm k]
  rw [K.swap.dressed_shift _ _ (fun n => φ₁ 1 i n - φ₁ (-1) i n), K.dressed_add_dressed
    (fun n hn => h₁.φ_eq_zero 1 i n (by simpa using hn))
    (fun n hn => h₁.φ_eq_zero (-1) i n (by simpa using hn))
    (fun n hn => h₂.φ_eq_zero 1 i n (by simpa using hn))
    (fun n hn => h₂.φ_eq_zero (-1) i n (by simpa using hn))
    (fun m n => ?_) (fun n => ?_) (isGeneratingPoly_sub h₁ hq (hp 1) i)
    (isGeneratingPoly_sub h₂ hq (hr 1) i)]
  · exact ((hc.φ_φ _ _ _ _ _ _).sub_left (hc.φ_φ _ _ _ _ _ _)).sub_right
      ((hc.φ_φ _ _ _ _ _ _).sub_left (hc.φ_φ _ _ _ _ _ _))
  · exact (hc.φ_φ _ _ _ _ _ _).symm.sub_right (hc.φ_φ _ _ _ _ _ _).symm

/-- The currents of the tensor product. -/
def tensorCurrent (K : ShiftKernel p r) (x₁ φ₁ x₂ φ₂ : ℤˣ → I → ℤ → A) (s : ℤˣ) (i : I) (n : ℤ) :
    A :=
  if s = 1 then x₁ 1 i n + dressedCurrent K φ₁ x₂ 1 i n
  else x₂ (-1) i n + dressedCurrent K.swap φ₂ x₁ (-1) i n

omit [Algebra ℂ A] in
/-- The value of the raising currents. -/
theorem tensorCurrent_one [Algebra ℂ A] : tensorCurrent K x₁ φ₁ x₂ φ₂ 1 =
    fun i n => x₁ 1 i n + dressedCurrent K φ₁ x₂ 1 i n := rfl

omit [Algebra ℂ A] in
/-- The value of the lowering currents. -/
theorem tensorCurrent_neg_one [Algebra ℂ A] : tensorCurrent K x₁ φ₁ x₂ φ₂ (-1) =
    fun i n => x₂ (-1) i n + dressedCurrent K.swap φ₂ x₁ (-1) i n := rfl

include h₁ h₂ hc hq hp hr in
/-- **The tensor product of two families with the relations of a quantum loop algebra**, whose
poles are disjoint. -/
theorem loopRelations_tensor [FiniteDimensional ℂ A] :
    LoopRelations C q (fun i => k₁ i * k₂ i) (tensorCurrent K x₁ φ₁ x₂ φ₂)
      (fun u i => seriesMul u (φ₁ u i) (φ₂ u i)) := by
  set X := tensorCurrent K x₁ φ₁ x₂ φ₂ with hX
  set Φ : ℤˣ → I → ℤ → A := fun u i => seriesMul u (φ₁ u i) (φ₂ u i) with hΦdef
  have hk : ∀ i j, Commute (k₁ i) (k₂ j) := fun i j => Units.ext (by
    have := hc.φ_φ 1 1 i j 0 0
    rw [h₁.φ_zero, h₂.φ_zero, Units.val_one, zpow_one, zpow_one] at this
    exact this)
  have hΦ : ∀ (u : ℤˣ) i n, (u : ℤ) * n < 0 → Φ u i n = 0 := fun u i n hn =>
    sum_eq_zero fun j _ => by
      rw [h₂.φ_eq_zero u i _ (by
        rw [mul_sub, ← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one]; omega),
        mul_zero]
  have hΦ0 : ∀ (u : ℤˣ) i, Φ u i 0 = (((k₁ i * k₂ i) ^ (u : ℤ) : Aˣ) : A) :=
    fun u i => by
      rw [(hk i i).mul_zpow, Units.val_mul, ← h₁.φ_zero, ← h₂.φ_zero]
      simp [hΦdef, seriesMul]
  have hΦΦ : ∀ (u u' : ℤˣ) i j n m, Commute (Φ u i n) (Φ u' j m) := fun u u' i j n m =>
    Commute.sum_left _ _ _ fun _ _ => Commute.sum_right _ _ _ fun _ _ =>
      ((h₁.φ_comm _ _ _ _ _ _).mul_right (hc.φ_φ _ _ _ _ _ _)).mul_left
        ((hc.φ_φ _ _ _ _ _ _).symm.mul_right (h₂.φ_comm _ _ _ _ _ _))
  have hexch : ∀ (u s : ℤˣ) (i j : I), Exchanges ((qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ)
      (Φ u i) (X s j) := fun u s i j => by
    rcases Int.units_eq_one_or s with rfl | rfl
    · exact exchanges_seriesMul h₁ h₂ hc K u 1 i j
    · rw [show Φ u i = seriesMul u (φ₂ u i) (φ₁ u i) from funext
        (seriesMul_comm (h₁.φ_eq_zero u i) (h₂.φ_eq_zero u i) fun _ _ => hc.φ_φ _ _ _ _ _ _)]
      exact exchanges_seriesMul h₂ h₁ hc.symm K.swap u (-1) i j
  have hkX : ∀ (s : ℤˣ) (i j : I) (n : ℤ), ((k₁ i * k₂ i : Aˣ) : A) * X s j n =
      ((qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ) • (X s j n * (k₁ i * k₂ i : Aˣ)) :=
    fun s i j n => by
      have := hexch 1 s i j (-1) n
      rwa [hΦ 1 i (-1) (by simp), zero_mul, smul_zero, mul_zero, sub_zero, neg_add_cancel,
        sub_eq_zero, hΦ0, Units.val_one, zpow_one] at this
  have hXX : ∀ i n l, ⁅X 1 i n, X (-1) i l⁆ = ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹ •
      (Φ 1 i (n + l) - Φ (-1) i (n + l)) := commutator_currents_self h₁ h₂ hc hq K hp hr
  have hne : ∀ i j, i ≠ j → ∀ n l, Commute (X 1 i n) (X (-1) j l) := fun i j hij n l => by
    rw [commute_iff_lie_eq]
    refine (commutator_currents h₁ h₂ hc hq K hp hr i j n l).trans ?_
    simp only [(h₁.x_ne i j hij _ _).lie_eq, (h₂.x_ne i j hij _ _).lie_eq,
      ShiftKernel.dressed_eq_sum, mul_zero, sum_const_zero, add_zero]
  refine {
    k_comm := fun i j => ?_
    k_x := hkX
    φ_zero := hΦ0
    φ_eq_zero := hΦ
    k_φ := fun u i j n => by simpa [hΦ0] using hΦΦ 1 u i j 0 n
    φ_comm := hΦΦ
    exchange := fun u s i j n l => ?_
    x_comm := hXX
    x_ne := hne
    x_exchange := fun s i j => ?_
    serre := fun s i j hij => ?_ }
  · exact ((h₁.k_comm i j).mul_right (hk i j)).mul_left ((hk j i).symm.mul_right (h₂.k_comm i j))
  · linear_combination (norm := module) hexch u s i j n l
  · rcases Int.units_eq_one_or s with rfl | rfl
    · exact exchanges_add_dressedCurrent h₁ h₂ hc hq K hp hr 1 i j
    · exact exchanges_add_dressedCurrent h₂ h₁ hc.symm hq K.swap hr hp (-1) i j
  · set v := qPow C q i
    set K' : ℤˣ → A := fun s => (((k₁ i * k₂ i) ^ (s : ℤ) : Aˣ) : A) with hK'
    have hkk : ∀ s, K' s * K' (-s) = 1 := fun s => by
      rw [← Units.val_mul, ← zpow_add, Units.val_neg, add_neg_cancel, zpow_zero, Units.val_one]
    have hkx : ∀ b, K' s * X s b 0 = ((v ^ C.cartan i b : ℂˣ) : ℂ) • (X s b 0 * K' s) := fun b => by
      simp only [hK']
      rw [units_zpow_mul (hkX s i b 0) (s : ℤ), ← zpow_mul, mul_right_comm, ← Units.val_mul,
        Int.units_mul_self, Units.val_one, one_mul]
    have hEF : X s i 0 * X (-s) i 0 - X (-s) i 0 * X s i 0 =
        ((v : ℂ) - ((v⁻¹ : ℂˣ) : ℂ))⁻¹ • (K' s - K' (-s)) := by
      have e := hXX i 0 0
      rw [add_zero, hΦ0, hΦ0, Ring.lie_def] at e
      rcases Int.units_eq_one_or s with rfl | rfl
      · exact e
      · rw [neg_neg, ← neg_sub (X 1 i 0 * X (-1) i 0), e, ← smul_neg, neg_sub]
    have hFY : X (-s) i 0 * X s j 0 = X s j 0 * X (-s) i 0 := by
      rcases Int.units_eq_one_or s with rfl | rfl
      · exact (hne j i hij.symm 0 0).eq.symm
      · rw [neg_neg]
        exact (hne i j hij 0 0).eq
    exact (quantizedEnveloping.sum_range_serre_eq_zero_iff _ _ _ _).1 <| GTL.qSerre_eq_zero v
      (fun n hn e => hq i (isOfFinOrder_iff_zpow_eq_one.2 ⟨n, hn, e⟩)) (hkk s)
      (by simpa only [neg_neg] using hkk (-s)) (C.cartan i j) (C.cartan_nonpos i j hij)
      (by simpa only [C.cartan_diag] using hkx i) (hkx j) hEF hFY

end StatementNotions.MeromorphicTensor

end
