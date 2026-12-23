/-
The two-pointed genus-zero term of a vertex on adjacent legs.
-/
import Canon.Lemmas.TopologicalVertex.HodgeSide.Leg

/-!
# The unstable vertex with two markings

The two-pointed genus-zero term contributes `1 / (n / w + z')` to the marking `n` on a leg of
weight `w`, where `z'` is the ratio of the winding and the weight of the other marking.  These
numbers times the disc factors are continued between the legs of weights `a` and `b`, wherever the
other marking sits: the function `U` with `U' + a z' κ U = y / (1 - y)`, `' = y d/dy`, is a
polynomial in `1 / y`, in `y` or in `1 / (1 - y)` when `z'` belongs to the leg `a`, `b` or `c`.

## Main results

* `TopologicalVertex.HodgeSide.isContinued_leg_div_add`: the continuation.
-/

noncomputable section

open Finset Homfly.TorusKnot TopologicalVertex.Continuation

namespace TopologicalVertex.HodgeSide

variable {K : Type*} [Field K]

/-- `U'` is `y d/dy` of `U` in both expansions. -/
def IsEuler (U U' : RatFunc K) : Prop :=
  theta (expandZero U) = expandZero U' ∧ theta (expandInfty U) = -expandInfty U'

variable {U U' V V' : RatFunc K}

/-- Constants have derivative zero. -/
theorem isEuler_C (c : K) : IsEuler (RatFunc.C c) 0 :=
  ⟨by rw [expandZero_C, theta_C, map_zero], by rw [expandInfty_C, theta_C, map_zero, neg_zero]⟩

/-- The variable is its own derivative. -/
theorem isEuler_X : IsEuler (RatFunc.X : RatFunc K) RatFunc.X := by
  refine ⟨?_, ?_⟩ <;> ext n
  · rw [expandZero_X, coeff_theta, HahnSeries.coeff_single]
    split_ifs with h
    · simp [h]
    · simp
  · rw [expandInfty_X, coeff_theta, HahnSeries.coeff_neg, HahnSeries.coeff_single]
    split_ifs with h
    · simp [h]
    · simp

/-- The derivative is additive. -/
theorem IsEuler.add (h : IsEuler U U') (h' : IsEuler V V') : IsEuler (U + V) (U' + V') :=
  ⟨by simp only [map_add, h.1, h'.1], by simp only [map_add, h.2, h'.2, neg_add]⟩

/-- The rule of Leibniz. -/
theorem IsEuler.mul (h : IsEuler U U') (h' : IsEuler V V') :
    IsEuler (U * V) (U' * V + U * V') :=
  ⟨by simp only [map_mul, map_add, theta_mul, h.1, h'.1],
    by simp only [map_mul, map_add, theta_mul, h.2, h'.2]; ring⟩

/-- A constant factor. -/
theorem IsEuler.const_mul (c : K) (h : IsEuler U U') :
    IsEuler (RatFunc.C c * U) (RatFunc.C c * U') := by
  simpa using (isEuler_C c).mul h

/-- A finite sum. -/
theorem IsEuler.sum {ι : Type*} (s : Finset ι) {f g : ι → RatFunc K}
    (h : ∀ i ∈ s, IsEuler (f i) (g i)) : IsEuler (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isEuler_C (0 : K)
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (h i (mem_insert_self i s)).add (ih fun j hj => h j (mem_insert_of_mem hj))

/-- Powers. -/
theorem IsEuler.pow (h : IsEuler U (V * U)) (k : ℕ) :
    IsEuler (U ^ k) ((k : RatFunc K) * V * U ^ k) := by
  induction k with
  | zero => simpa using isEuler_C (1 : K)
  | succ k ih =>
    rw [pow_succ]
    convert ih.mul h using 1
    push_cast
    ring

/-- The derivative of an inverse. -/
theorem IsEuler.inv (h : IsEuler U (V * U)) (hU : U ≠ 0) : IsEuler U⁻¹ (-V * U⁻¹) := by
  have h1 : ∀ e : RatFunc K →+* LaurentSeries K,
      theta (e U⁻¹) * e U + e U⁻¹ * theta (e U) = 0 := fun e => by
    rw [← theta_mul, ← map_mul, inv_mul_cancel₀ hU, map_one,
      ← map_one (HahnSeries.C (Γ := ℤ) (R := K)), theta_C]
  constructor
  · have e := h1 expandZero
    rw [h.1] at e
    refine mul_right_cancel₀ ((map_ne_zero expandZero).2 hU) ?_
    simp only [map_mul, map_neg, map_inv₀] at e ⊢
    linear_combination e
  · have e := h1 expandInfty
    rw [h.2] at e
    refine mul_right_cancel₀ ((map_ne_zero expandInfty).2 hU) ?_
    simp only [map_mul, map_neg, map_inv₀] at e ⊢
    linear_combination e

/-- `1 - y` is not zero. -/
theorem one_sub_X_ne_zero : (1 : RatFunc K) - RatFunc.X ≠ 0 := fun h => by
  have := congrArg (fun r => (expandZero r).coeff 0) h
  simp [map_sub, expandZero_X, HahnSeries.coeff_single_of_ne (show (0 : ℤ) ≠ 1 by omega)] at this

/-- The kernel times `1 - y`. -/
theorem kernelRat_mul_one_sub (β : K) :
    kernelRat β * (1 - RatFunc.X) = 1 - RatFunc.C (1 + β) * RatFunc.X := by
  have h := one_sub_X_ne_zero (K := K)
  rw [kernelRat, map_add, map_one]
  field_simp
  ring

/-- A telescoping sum with prescribed value. -/
theorem exists_sum_mul_eq (p q : ℕ → K) (r t : RatFunc K) (m : ℕ) (hq : ∀ k ≤ m, q k ≠ 0)
    (hp : p m = 0) : ∃ a : ℕ → K, ∑ k ∈ range (m + 1),
      RatFunc.C (a k) * ((RatFunc.C (q k) * r + RatFunc.C (p k) * (r * t)) * t ^ k) = r := by
  set a : ℕ → K := fun n => Nat.rec (q 0)⁻¹ (fun k ak => -(p k * ak) / q (k + 1)) n
  refine ⟨a, ?_⟩
  have main : ∀ j ≤ m, ∑ k ∈ range (j + 1),
      RatFunc.C (a k) * ((RatFunc.C (q k) * r + RatFunc.C (p k) * (r * t)) * t ^ k) =
        r + RatFunc.C (p j * a j) * r * t ^ (j + 1) := by
    intro j
    induction j with
    | zero =>
      intro _
      have : RatFunc.C (a 0) * RatFunc.C (q 0) = 1 := by
        rw [← map_mul, show a 0 = (q 0)⁻¹ from rfl, inv_mul_cancel₀ (hq 0 (Nat.zero_le m)), map_one]
      rw [sum_range_one, map_mul]
      linear_combination r * this
    | succ j ih =>
      intro hj
      have : RatFunc.C (a (j + 1)) * RatFunc.C (q (j + 1)) = -RatFunc.C (p j * a j) := by
        rw [← map_mul, ← map_neg, show a (j + 1) = -(p j * a j) / q (j + 1) from rfl,
          div_mul_cancel₀ _ (hq _ hj)]
      rw [sum_range_succ, ih (by omega), map_mul RatFunc.C (p (j + 1))]
      linear_combination (r * t ^ (j + 1)) * this
  rw [main m le_rfl, hp, zero_mul, map_zero, zero_mul, zero_mul, add_zero]

variable [Algebra ℚ K]

/-- A solution of the equation gives the continued pair. -/
theorem isContinued_of_isEuler {β γ : K} (hβ : 1 + β ≠ 0) (hU : IsEuler U U')
    (heq : U' + RatFunc.C γ * (kernelRat β * U) = RatFunc.X / (1 - RatFunc.X))
    (h0 : ∀ n : ℕ, 0 < n → (n : K) + γ ≠ 0)
    (h1 : ∀ n : ℕ, 0 < n → (n : K) - γ * (1 + β) ≠ 0) :
    IsContinued β (fun n => legFactor β n / ((n : K) + γ))
      fun n => legFactor (nextFraming β) n / ((n : K) - γ * (1 + β)) := by
  refine ⟨kernelRat β * U, fun n hn => ⟨?_, ?_⟩⟩
  · show legFactor β n / _ = _
    have e := congrArg (fun r => framedCoeff β (n : ℤ) (expandZero r)) heq
    simp only [map_add, map_mul, expandZero_C, framedCoeff_C_mul, expandZero_kernelRat, ← hU.1,
      framedCoeff_expandZero_leg β hn, ← mul_framedCoeff_kernelSer] at e
    rw [div_eq_iff (h0 n hn), map_mul, expandZero_kernelRat]
    push_cast at e
    linear_combination -e
  · show legFactor (nextFraming β) n / _ = _
    have e := congrArg (fun r => framedCoeff (nextFraming β) (n : ℤ) (expandInfty r)) heq
    simp only [map_add, map_mul, expandInfty_C, framedCoeff_C_mul,
      show expandInfty U' = -theta (expandInfty U) by rw [hU.2, neg_neg], map_neg,
      framedCoeff_expandInfty_leg _ hn, ← mul_framedCoeff_kernelSer] at e
    rw [expandInfty_kernelRat β hβ, mul_assoc, framedCoeff_C_mul] at e
    rw [div_eq_iff (h1 n hn), map_mul, expandInfty_kernelRat β hβ, mul_assoc, framedCoeff_C_mul]
    push_cast at e
    have hb : (1 + β) * (1 + nextFraming β) = 1 := by rw [nextFraming]; field_simp; ring
    linear_combination (1 + β) * e - legFactor (nextFraming β) n * hb

variable {a b c : K}

/-- Weights with an irrational ratio have one relation. -/
theorem eq_of_rat_combination (ha : a ≠ 0) (h : a + b + c = 0) (hirr : ∀ r : ℚ, c / a ≠ r)
    (p q r : ℚ) (he : (p : K) * a + (q : K) * b + (r : K) * c = 0) : p = q ∧ r = q := by
  have : CharZero K := charZero_of_injective_ringHom (algebraMap ℚ K).injective
  have e : ((p : K) - q) * a + ((r : K) - q) * c = 0 := by linear_combination he - (q : K) * h
  by_cases hr : r = q
  · refine ⟨?_, hr⟩
    rw [hr, sub_self, zero_mul, add_zero, mul_eq_zero, sub_eq_zero] at e
    exact_mod_cast e.resolve_right ha
  · refine absurd ?_ (hirr ((p - q) / (q - r)))
    have hd : (q : K) - r ≠ 0 := sub_ne_zero.2 fun hh => hr (by exact_mod_cast hh.symm)
    push_cast
    rw [div_eq_div_iff ha hd]
    linear_combination -e

omit [Algebra ℚ K] in
/-- The solution for a marking on the leg `a`. -/
theorem exists_isEuler_self (β : K) {d : ℕ} (hq : ∀ k ≤ d, (k : K) - d * (1 + β) ≠ 0) :
    ∃ U U' : RatFunc K, IsEuler U U' ∧
      U' + RatFunc.C (d : K) * (kernelRat β * U) = RatFunc.X / (1 - RatFunc.X) := by
  have hx : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  obtain ⟨α, hα⟩ := exists_sum_mul_eq (fun k => (d : K) - k) (fun k => (k : K) - d * (1 + β))
    RatFunc.X RatFunc.X⁻¹ d hq (sub_self _)
  refine ⟨∑ k ∈ range (d + 1), RatFunc.C (α k) * RatFunc.X⁻¹ ^ k,
    ∑ k ∈ range (d + 1), RatFunc.C (α k) * ((k : RatFunc K) * -1 * RatFunc.X⁻¹ ^ k),
    IsEuler.sum _ fun k _ => IsEuler.const_mul _ (IsEuler.pow ?_ k), ?_⟩
  · exact IsEuler.inv (V := 1) (by simpa using isEuler_X) hx
  · rw [eq_div_iff one_sub_X_ne_zero]
    conv_rhs => rw [← hα]
    rw [add_mul, mul_assoc (RatFunc.C (d : K)), mul_right_comm (kernelRat β),
      kernelRat_mul_one_sub, sum_mul, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    simp only [map_sub, map_mul, map_add, map_one, map_natCast, mul_inv_cancel₀ hx]
    ring

omit [Algebra ℚ K] in
/-- The solution for a marking on the leg `b`. -/
theorem exists_isEuler_infty (β γ : K) {d : ℕ} (hd : 0 < d) (hγ : γ * (1 + β) = -(d : K))
    (hq : ∀ k < d, γ + k + 1 ≠ 0) :
    ∃ U U' : RatFunc K, IsEuler U U' ∧
      U' + RatFunc.C γ * (kernelRat β * U) = RatFunc.X / (1 - RatFunc.X) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  obtain ⟨α, hα⟩ := exists_sum_mul_eq (fun k => (m : K) - k) (fun k => γ + k + 1)
    (1 : RatFunc K) RatFunc.X m (fun k hk => hq k (by omega)) (sub_self _)
  refine ⟨∑ k ∈ range (m + 1), RatFunc.C (α k) * RatFunc.X ^ (k + 1),
    ∑ k ∈ range (m + 1), RatFunc.C (α k) * (((k + 1 : ℕ) : RatFunc K) * 1 * RatFunc.X ^ (k + 1)),
    IsEuler.sum _ fun k _ => IsEuler.const_mul _ (IsEuler.pow (by simpa using isEuler_X) _), ?_⟩
  rw [eq_div_iff one_sub_X_ne_zero]
  conv_rhs => rw [← mul_one RatFunc.X, ← hα, mul_sum]
  rw [add_mul, mul_assoc (RatFunc.C γ), mul_right_comm (kernelRat β),
    kernelRat_mul_one_sub, sum_mul, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  have hC := congrArg (RatFunc.C (K := K)) hγ
  simp only [map_sub, map_mul, map_add, map_one, map_natCast, map_neg, Nat.cast_add, Nat.cast_one]
    at hC ⊢
  linear_combination (-(RatFunc.C (α k) * RatFunc.X ^ (k + 2))) * hC

/-- The solution for a marking on the third leg. -/
theorem exists_isEuler_one (β γ : K) {d : ℕ} (hd : 0 < d) (hγ : γ * β = (d : K))
    (hq : ∀ k ≤ d, γ * (1 + β) - k ≠ 0) :
    ∃ U U' : RatFunc K, IsEuler U U' ∧
      U' + RatFunc.C γ * (kernelRat β * U) = RatFunc.X / (1 - RatFunc.X) := by
  have : CharZero (RatFunc K) :=
    charZero_of_injective_ringHom ((RatFunc.C (K := K)).comp (algebraMap ℚ K)).injective
  have hu := one_sub_X_ne_zero (K := K)
  set u : RatFunc K := 1 - RatFunc.X with hudef
  obtain ⟨α, hα⟩ := exists_sum_mul_eq (fun k => (k : K) - d) (fun k => γ * (1 + β) - k)
    u u⁻¹ d hq (sub_self _)
  have heu : IsEuler u (-(RatFunc.X / u) * u) := by
    rw [neg_mul, div_mul_cancel₀ _ hu, hudef, sub_eq_add_neg]
    simpa [map_neg, map_one] using (isEuler_C (1 : K)).add (isEuler_X.const_mul (-1))
  refine ⟨RatFunc.C (-(d : K)⁻¹) + RatFunc.C (γ * (1 + β) / d - 1) *
      ∑ k ∈ range (d + 1), RatFunc.C (α k) * u⁻¹ ^ k,
    0 + RatFunc.C (γ * (1 + β) / d - 1) *
      ∑ k ∈ range (d + 1), RatFunc.C (α k) * ((k : RatFunc K) * (RatFunc.X / u) * u⁻¹ ^ k),
    (isEuler_C _).add (IsEuler.const_mul _ (IsEuler.sum _ fun k _ =>
      IsEuler.const_mul _ (IsEuler.pow (by simpa using heu.inv hu) k))), ?_⟩
  have hκ := kernelRat_mul_one_sub β
  rw [← hudef] at hκ
  have hC := congrArg (RatFunc.C (K := K)) hγ
  simp only [map_mul, map_natCast] at hC
  have hS : (∑ k ∈ range (d + 1), RatFunc.C (α k) * ((k : RatFunc K) * (RatFunc.X / u) * u⁻¹ ^ k)) * u
      + RatFunc.C γ * (1 - RatFunc.C (1 + β) * RatFunc.X) *
        ∑ k ∈ range (d + 1), RatFunc.C (α k) * u⁻¹ ^ k = u := by
    conv_rhs => rw [← hα]
    rw [sum_mul, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    simp only [map_sub, map_mul, map_add, map_one, map_natCast, mul_inv_cancel₀ hu]
    rw [show (k : RatFunc K) * (RatFunc.X / u) * u⁻¹ ^ k = (k : RatFunc K) * u⁻¹ ^ k *
      (RatFunc.X / u) by ring, mul_assoc (RatFunc.C (α k)), mul_assoc ((k : RatFunc K) * u⁻¹ ^ k),
      div_mul_cancel₀ _ hu, hudef]
    linear_combination (-(RatFunc.C (α k) * (1 - RatFunc.X)⁻¹ ^ k)) * hC
  have hd' : (d : RatFunc K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [eq_div_iff hu]
  simp only [map_neg, map_inv₀, map_natCast, map_sub, map_div₀, map_mul, map_add, map_one] at hS hκ ⊢
  set S₁ := ∑ k ∈ range (d + 1), RatFunc.C (α k) * u⁻¹ ^ k
  set S₂ := ∑ k ∈ range (d + 1), RatFunc.C (α k) * ((k : RatFunc K) * (RatFunc.X / u) * u⁻¹ ^ k)
  have hd'' : (d : RatFunc K) * (d : RatFunc K)⁻¹ = 1 := mul_inv_cancel₀ hd'
  linear_combination (RatFunc.C γ * (1 + RatFunc.C β) / (d : RatFunc K) - 1) * hS +
    (RatFunc.C γ * (-(d : RatFunc K)⁻¹ +
      (RatFunc.C γ * (1 + RatFunc.C β) / (d : RatFunc K) - 1) * S₁)) * hκ +
    (d : RatFunc K)⁻¹ * hC + hd'' - hudef

/-- **The two-pointed genus-zero term is continued**, the other marking on any of the legs. -/
theorem isContinued_leg_div_add (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (h : a + b + c = 0)
    (hirr : ∀ r : ℚ, c / a ≠ r) {x : K} (hx : x = a ∨ x = b ∨ x = c) {d : ℕ} (hd : 0 < d) :
    IsContinued (c / a) (fun n => legFactor (c / a) n / a / ((n : K) / a + (d : K) / x))
      fun n => legFactor (c / b) n / b / ((n : K) / b + (d : K) / x) := by
  have hce : c = -a - b := by linear_combination h
  have hne : 1 + c / a ≠ 0 := by
    rw [hce]; field_simp; ring_nf; simp [ha, hb]
  have hβ : 1 + c / a = -(b / a) := by rw [hce]; field_simp; ring
  have hnext : nextFraming (c / a) = c / b := by
    rw [nextFraming, div_eq_div_iff hne hb, hce]; field_simp; ring
  have hxne : x ≠ 0 := by rcases hx with rfl | rfl | rfl <;> assumption
  have rel := eq_of_rat_combination ha h hirr
  have : CharZero K := charZero_of_injective_ringHom (algebraMap ℚ K).injective
  set γ := a * ((d : K) / x) with hγ
  have hz : ∀ n : ℕ, 0 < n → (n : K) / a + (d : K) / x ≠ 0 ∧ (n : K) / b + (d : K) / x ≠ 0 := by
    intro n hn
    constructor <;> intro e <;> field_simp at e <;> rcases hx with rfl | rfl | rfl
    · have := rel (n + d) 0 0 (by push_cast; linear_combination e)
      exact absurd this.1 (by positivity)
    · have := rel d n 0 (by push_cast; linear_combination e)
      exact absurd this.2 (by norm_cast; omega)
    · have := rel d 0 n (by push_cast; linear_combination e)
      exact absurd this.1 (by norm_cast; omega)
    · have := rel n d 0 (by push_cast; linear_combination e)
      exact absurd this.2 (by norm_cast; omega)
    · have := rel 0 (n + d) 0 (by push_cast; linear_combination e)
      exact absurd this.2 (by positivity)
    · have := rel 0 d n (by push_cast; linear_combination e)
      exact absurd this.1 (by norm_cast; omega)
  have h1 : ∀ n : ℕ, (n : K) + γ = a * ((n : K) / a + (d : K) / x) := fun n => by
    rw [hγ, mul_add, mul_div_cancel₀ _ ha]
  have h2 : ∀ n : ℕ, (n : K) - γ * (1 + c / a) = b * ((n : K) / b + (d : K) / x) := fun n => by
    rw [hγ, hβ]; field_simp; ring
  obtain ⟨U, U', hU, heq⟩ : ∃ U U' : RatFunc K, IsEuler U U' ∧
      U' + RatFunc.C γ * (kernelRat (c / a) * U) = RatFunc.X / (1 - RatFunc.X) := by
    rcases hx with rfl | rfl | rfl
    · rw [hγ, mul_div_cancel₀ _ ha]
      refine exists_isEuler_self _ fun k hk e => ?_
      rw [hβ] at e
      field_simp at e
      exact absurd (rel k d 0 (by push_cast; linear_combination e)).2 (by norm_cast; omega)
    · refine exists_isEuler_infty _ _ hd ?_ fun k _ e => ?_
      · rw [hγ, hβ]; field_simp
      · rw [hγ] at e
        field_simp at e
        exact absurd (rel d (k + 1) 0 (by push_cast; linear_combination e)).2
          (by norm_cast)
    · refine exists_isEuler_one _ _ hd ?_ fun k _ e => ?_
      · rw [hγ]; field_simp
      · rw [hγ, hβ] at e
        field_simp at e
        exact absurd (rel 0 d k (by push_cast; linear_combination -e)).1 (by norm_cast; omega)
  refine (isContinued_of_isEuler hne hU heq (fun n hn => ?_) fun n hn => ?_).congr
    (fun n _ => ?_) fun n _ => ?_
  · rw [h1]; exact mul_ne_zero ha (hz n hn).1
  · rw [h2]; exact mul_ne_zero hb (hz n hn).2
  · simp only [h1, div_div]
  · simp only [h2, hnext, div_div]

end TopologicalVertex.HodgeSide
