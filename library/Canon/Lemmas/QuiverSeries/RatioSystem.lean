/-
The system of ratios `P(q^(2v) x) / P(x)` of a motivic quiver series and its behaviour at roots of
unity.
-/
import Canon.Lemmas.QuiverSeries.LogDeriv
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

/-!
# Ratio systems of symmetric quivers

The ratios `R v = P(q^(2v) x) / P(x)` of the motivic series of a symmetric matrix satisfy a
system of functional equations with coefficients in any ring containing a unit `q`. The system has
one solution only. When `q ^ 2` is a primitive `k`th root of unity, the ratios along multiples of
`k` are obtained from the ratios at `q ^ k` by raising every variable to the `k`th power.
-/

noncomputable section

namespace QuiverSeries

open MvPowerSeries Finset

variable {σ : Type*} [Fintype σ] {A B : Type*} [CommRing A] [CommRing B]

/-- The pairing of an integer vector with an exponent. -/
def pairing (v : σ → ℤ) (d : σ →₀ ℕ) : ℤ := ∑ i, v i * (d i : ℤ)

/-- The substitution `x i ↦ q ^ (2 * v i) * x i`. -/
def shift (q : Aˣ) (v : σ → ℤ) : MvPowerSeries σ A →+* MvPowerSeries σ A :=
  rescale fun i => ((q ^ (2 * v i) : Aˣ) : A)

/-- A product of integer powers of a unit adds the exponents. -/
theorem prod_zpow_eq (q : Aˣ) (a : σ → ℤ) : ∏ i, q ^ a i = q ^ ∑ i, a i := by
  classical
  have : ∀ s : Finset σ, ∏ i ∈ s, q ^ a i = q ^ ∑ i ∈ s, a i := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [prod_insert hi, sum_insert hi, ih, zpow_add]
  exact this univ

/-- Coefficients of a shifted series. -/
theorem coeff_shift (q : Aˣ) (v : σ → ℤ) (F : MvPowerSeries σ A) (d : σ →₀ ℕ) :
    coeff d (shift q v F) = ((q ^ (2 * pairing v d) : Aˣ) : A) * coeff d F := by
  rw [shift, coeff_rescale]
  congr 1
  rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp only [← Units.val_pow_eq_pow_val, ← Units.coe_prod, ← zpow_natCast, ← zpow_mul]
  rw [prod_zpow_eq, pairing, mul_sum]
  exact congrArg _ (congrArg _ (sum_congr rfl fun i _ => by ring))

/-- The pairing is additive in the vector. -/
theorem pairing_add (u w : σ → ℤ) (d : σ →₀ ℕ) :
    pairing (u + w) d = pairing u d + pairing w d := by
  simp [pairing, add_mul, sum_add_distrib]

/-- The pairing with a multiple of a vector. -/
theorem pairing_smul (m : ℤ) (u : σ → ℤ) (d : σ →₀ ℕ) :
    pairing (m • u) d = m * pairing u d := by
  simp [pairing, mul_sum, mul_assoc]

/-- The pairing with a multiple of an exponent. -/
theorem pairing_nsmul (u : σ → ℤ) (m : ℕ) (d : σ →₀ ℕ) :
    pairing u (m • d) = m * pairing u d := by
  simp [pairing, mul_sum, mul_left_comm]

/-- Shifts compose by adding vectors. -/
theorem shift_shift (q : Aˣ) (u w : σ → ℤ) (F : MvPowerSeries σ A) :
    shift q u (shift q w F) = shift q (u + w) F := by
  ext d
  rw [coeff_shift, coeff_shift, coeff_shift, pairing_add, mul_add, zpow_add, Units.val_mul]
  ring

/-- The zero shift is the identity. -/
theorem shift_zero (q : Aˣ) (F : MvPowerSeries σ A) : shift q 0 F = F := by
  ext d; simp [coeff_shift, pairing]

/-- Shifts commute with changing coefficients. -/
theorem map_shift (f : A →+* B) (q : Aˣ) (v : σ → ℤ) (F : MvPowerSeries σ A) :
    map f (shift q v F) = shift (Units.map f q) v (map f F) := by
  ext d
  rw [coeff_map, coeff_shift, coeff_shift, coeff_map, map_mul, ← map_zpow]
  rfl

/-- The shift by multiples of the order of `q ^ 2` is trivial. -/
theorem shift_natCast_smul (q : Aˣ) {k : ℕ} (hk : q ^ (2 * k) = 1) (v : σ → ℤ)
    (F : MvPowerSeries σ A) : shift q ((k : ℤ) • v) F = F := by
  ext d
  rw [coeff_shift, pairing_smul, ← mul_assoc, zpow_mul]
  have : q ^ (2 * (k : ℤ)) = 1 := by exact_mod_cast hk
  rw [this, one_zpow, Units.val_one, one_mul]

/-- The functional equations of the ratios `P(q^(2v) x) / P(x)` of the motivic series of the
symmetric matrix `C`. -/
structure IsRatioSystem [DecidableEq σ] (q : Aˣ) (C : σ → σ → ℤ)
    (R : (σ → ℤ) → MvPowerSeries σ A) : Prop where
  constantCoeff : ∀ v, MvPowerSeries.constantCoeff (R v) = 1
  zero : R 0 = 1
  add : ∀ u w, R (u + w) = R u * shift q u (R w)
  single : ∀ i, R (Pi.single i 1) =
    1 - MvPowerSeries.C (((-q) ^ C i i : Aˣ) : A) * X i * R (C i)

variable [DecidableEq σ] {q : Aˣ} {C : σ → σ → ℤ} {R : (σ → ℤ) → MvPowerSeries σ A}

/-- A ring map carries ratio systems to ratio systems. -/
theorem IsRatioSystem.map (h : IsRatioSystem q C R) (f : A →+* B) :
    IsRatioSystem (Units.map f q) C fun v => MvPowerSeries.map f (R v) where
  constantCoeff v := by simp [h.constantCoeff v]
  zero := by simp [h.zero]
  add u w := by simp [h.add, map_shift]
  single i := by
    rw [h.single, map_sub, map_one, map_mul, map_mul, map_C, map_X]
    congr 4
    rw [show -(Units.map (f : A →* B) q) = Units.map (f : A →* B) (-q) from by ext; simp,
      ← map_zpow]
    rfl

/-- Every vector is obtained from unit vectors by sums and differences. -/
theorem induction_single {p : (σ → ℤ) → Prop} (h0 : p 0) (h1 : ∀ i, p (Pi.single i 1))
    (hadd : ∀ u w, p u → p w → p (u + w)) (hneg : ∀ u, p u → p (-u)) (v : σ → ℤ) : p v := by
  let S : AddSubgroup (σ → ℤ) :=
    { carrier := {v | p v}
      add_mem' := fun {u w} hu hw => hadd u w hu hw
      zero_mem' := h0
      neg_mem' := fun {u} hu => hneg u hu }
  have hv : ∑ i, Pi.single i (v i) ∈ S := by
    refine S.sum_mem fun i _ => ?_
    have : Pi.single i (v i) = v i • (Pi.single i 1 : σ → ℤ) := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [this]
    exact S.zsmul_mem (h1 i) _
  rwa [univ_sum_single] at hv

/-- Two families that are multiplicative along the same shifts and satisfy the same equations at
the unit vectors are equal. -/
theorem eq_of_equations {Y : σ → MvPowerSeries σ A} (hY : ∀ i, MvPowerSeries.constantCoeff (Y i) = 0)
    {T : (σ → ℤ) → MvPowerSeries σ A →+* MvPowerSeries σ A}
    (hT : ∀ u n F, F ∈ tail n → T u F ∈ tail n) {w : σ → σ → ℤ} {N W : (σ → ℤ) → MvPowerSeries σ A}
    (hN0 : N 0 = 1) (hW0 : W 0 = 1)
    (hNa : ∀ a b, N (a + b) = N a * T a (N b)) (hWa : ∀ a b, W (a + b) = W a * T a (W b))
    (hN : ∀ i, N (Pi.single i 1) = 1 - Y i * N (w i))
    (hW : ∀ i, W (Pi.single i 1) = 1 - Y i * W (w i)) (v : σ → ℤ) : N v = W v := by
  refine eq_of_forall_sub_mem_tail fun n => ?_
  induction n generalizing v with
  | zero => exact mem_tail_zero _
  | succ n ih =>
    refine induction_single ?_ ?_ ?_ ?_ v (p := fun v => N v - W v ∈ tail (n + 1))
    · simp [hN0, hW0]
    · intro i
      rw [hN, hW, show (1 - Y i * N (w i)) - (1 - Y i * W (w i)) =
        -(Y i * (N (w i) - W (w i))) by ring, neg_mem_iff, add_comm n 1]
      exact mul_mem_tail (mem_tail_one.mpr (hY i)) (ih (w i))
    · intro a b ha hb
      rw [hNa, hWa, show N a * T a (N b) - W a * T a (W b) =
        (N a - W a) * T a (N b) + W a * (T a (N b) - T a (W b)) by ring, ← map_sub]
      exact add_mem (Ideal.mul_mem_right _ _ ha) (Ideal.mul_mem_left _ _ (hT _ _ _ hb))
    · intro a ha
      have e1 : N (-a) * T (-a) (N a) = 1 := by rw [← hNa, neg_add_cancel, hN0]
      have e2 : W (-a) * T (-a) (W a) = 1 := by rw [← hWa, neg_add_cancel, hW0]
      have : N (-a) - W (-a) = N (-a) * W (-a) * T (-a) (W a - N a) := by
        rw [map_sub]
        linear_combination (-(N (-a))) * e2 + W (-a) * e1
      rw [this]
      exact Ideal.mul_mem_left _ _ (hT _ _ _ (by rw [← neg_sub]; exact neg_mem ha))

/-- One step of iterating the functional equation at the vertex `i`. -/
def step (q : Aˣ) (C : σ → σ → ℤ) (R : (σ → ℤ) → MvPowerSeries σ A) (i : σ) :
    Module.End A (MvPowerSeries σ A) where
  toFun F := MvPowerSeries.C (((-q) ^ C i i : Aˣ) : A) * X i * R (C i) * shift q (C i) F
  map_add' F G := by rw [map_add, mul_add]
  map_smul' r F := by
    simp only [smul_eq_C_mul, map_mul, RingHom.id_apply]
    rw [show shift q (C i) (MvPowerSeries.C r) = MvPowerSeries.C r from by
      classical
      ext d
      rw [coeff_shift, coeff_C]
      split_ifs with hd <;> simp [hd, pairing]]
    ring

/-- The shift of a variable. -/
theorem shift_X (v : σ → ℤ) (i : σ) :
    shift q v (X i) = MvPowerSeries.C ((q ^ (2 * v i) : Aˣ) : A) * X i := by
  ext d
  rw [coeff_shift, coeff_C_mul, coeff_X]
  split_ifs with hd
  · subst hd
    simp [pairing, Finsupp.single_apply, Finset.sum_ite_eq]
  · simp

/-- Iterating the equation at a vertex gives ratios along its multiples. -/
theorem IsRatioSystem.single_natCast (h : IsRatioSystem q C R) (i : σ) (m : ℕ) :
    R ((m : ℤ) • Pi.single i 1) =
      (Polynomial.aeval (step q C R i)
        (∏ j ∈ Finset.range m,
          (1 - Polynomial.C ((q : A) ^ (2 * j)) * Polynomial.X))) 1 := by
  induction m with
  | zero => simp [h.zero]
  | succ m ih =>
    rw [Finset.prod_range_succ, mul_comm]
    rw [map_mul, Module.End.mul_apply, ← ih, map_sub, map_one, map_mul, Polynomial.aeval_C,
      Polynomial.aeval_X, LinearMap.sub_apply, Module.End.one_apply, Module.End.mul_apply,
      Module.algebraMap_end_apply]
    have e : ((m + 1 : ℕ) : ℤ) • (Pi.single i 1 : σ → ℤ) = (m : ℤ) • Pi.single i 1 + Pi.single i 1 := by
      push_cast; rw [add_smul, one_smul]
    have hR : R ((m : ℤ) • Pi.single i 1) * shift q ((m : ℤ) • Pi.single i 1) (R (C i)) =
        R (C i) * shift q (C i) (R ((m : ℤ) • Pi.single i 1)) := by
      rw [← h.add, ← h.add, add_comm]
    have hX : shift q ((m : ℤ) • Pi.single i 1) (X i) =
        MvPowerSeries.C ((q : A) ^ (2 * m)) * X i := by
      rw [shift_X]
      congr 2
      simp [← Units.val_pow_eq_pow_val, ← zpow_natCast]
    have hC : ∀ r : A, shift q ((m : ℤ) • Pi.single i 1) (MvPowerSeries.C r) =
        (MvPowerSeries.C r : MvPowerSeries σ A) := fun r => by
      classical
      ext d
      rw [coeff_shift, coeff_C]
      split_ifs with hd <;> simp [hd, pairing]
    rw [e, h.add, h.single, map_sub, map_one, map_mul, map_mul, hX, hC, smul_eq_C_mul]
    simp only [step, LinearMap.coe_mk, AddHom.coe_mk]
    linear_combination (-(MvPowerSeries.C (((-q) ^ C i i : Aˣ) : A) *
      (MvPowerSeries.C ((q : A) ^ (2 * m)) * X i))) * hR

/-- Iterates of the step, in closed form. -/
theorem IsRatioSystem.step_pow (h : IsRatioSystem q C R) (i : σ) (m : ℕ) :
    (step q C R i ^ m) 1 =
      MvPowerSeries.C ((((-q) ^ C i i) ^ m * q ^ (C i i * ((m : ℤ) * (m - 1))) : Aˣ) : A) *
        X i ^ m * R ((m : ℤ) • C i) := by
  induction m with
  | zero => simp [h.zero]
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    simp only [step, LinearMap.coe_mk, AddHom.coe_mk]
    have hC : ∀ r : A, shift q (C i) (MvPowerSeries.C r) =
        (MvPowerSeries.C r : MvPowerSeries σ A) := fun r => by
      classical
      ext d
      rw [coeff_shift, coeff_C]
      split_ifs with hd <;> simp [hd, pairing]
    have e : ((m + 1 : ℕ) : ℤ) • C i = C i + (m : ℤ) • C i := by
      push_cast; rw [add_smul, one_smul, add_comm]
    have ex : ((-q) ^ C i i) ^ (m + 1) * q ^ (C i i * (((m + 1 : ℕ) : ℤ) * ((m + 1 : ℕ) - 1))) =
        (-q) ^ C i i * ((((-q) ^ C i i) ^ m) * q ^ (C i i * ((m : ℤ) * (m - 1)))) *
          (q ^ (2 * C i i)) ^ m := by
      rw [← zpow_natCast (q ^ (2 * C i i)), ← zpow_mul, pow_succ', mul_assoc, mul_assoc, mul_assoc,
        ← zpow_add]
      congr 3
      push_cast; ring
    rw [e, h.add, map_mul, map_mul, map_pow, hC, shift_X, ex]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow]
    ring

/-- The product `∏ (1 - ω ^ j T)` over the `k`th roots of unity is `1 - T ^ k`. -/
theorem prod_one_sub_C_mul_X [IsDomain A] {ω : A} {k : ℕ} (hk : 0 < k)
    (hω : IsPrimitiveRoot ω k) :
    ∏ j ∈ Finset.range k, (1 - Polynomial.C (ω ^ j) * Polynomial.X) =
      (1 - Polynomial.X ^ k : Polynomial A) := by
  have h : IsPrimitiveRoot (Polynomial.C ω) k := hω.map_of_injective Polynomial.C_injective
  have := h.pow_sub_pow_eq_prod_sub_mul (x := (1 : Polynomial A)) (y := Polynomial.X) hk
  have hne : NeZero k := ⟨hk.ne'⟩
  rw [one_pow] at this
  rw [this]
  refine Finset.prod_bij (fun j _ => Polynomial.C ω ^ j) (fun j _ => ?_) (fun a ha b hb hab => ?_)
    (fun x hx => ?_) (fun j _ => by rw [map_pow])
  · rw [Polynomial.mem_nthRootsFinset hk, ← pow_mul, mul_comm, pow_mul, h.pow_eq_one, one_pow]
  · exact h.pow_inj (mem_range.mp ha) (mem_range.mp hb) hab
  · obtain ⟨j, hj, rfl⟩ := h.eq_pow_of_pow_eq_one ((Polynomial.mem_nthRootsFinset hk _).mp hx)
    exact ⟨j, mem_range.mpr hj, rfl⟩

/-- The sign identity behind the reduction at a root of unity. -/
theorem neg_zpow_pow_mul [IsDomain A] {k : ℕ} (hk : 0 < k)
    (hq : IsPrimitiveRoot ((q : A) ^ 2) k) (c : ℤ) :
    ((-q) ^ c) ^ k * q ^ (c * ((k : ℤ) * (k - 1))) = (-(q ^ k)) ^ c := by
  have hm : ∀ n : ℕ, (-q) ^ n = (-1 : Aˣ) ^ n * q ^ n := fun n => neg_pow q n
  have key : (-q) ^ k * q ^ (k * (k - 1)) = -(q ^ k) := by
    have e : (q ^ k) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]
      exact Units.ext (by simpa using hq.pow_eq_one)
    rw [hm, mul_assoc, ← pow_add, show k + k * (k - 1) = k * k by
      cases k with
      | zero => simp
      | succ n => simp; ring]
    rcases Nat.even_or_odd k with ⟨t, ht⟩ | ho
    · have hqk : q ^ k = -1 := by
        rcases sq_eq_one_iff.mp (congrArg Units.val e) with h1 | h1
        · exfalso
          simp only [Units.val_pow_eq_pow_val] at h1
          have : ((q : A) ^ 2) ^ t = 1 := by rw [← pow_mul, ← h1, ht, two_mul]
          have := Nat.le_of_dvd (by omega) (hq.dvd_of_pow_eq_one t this)
          omega
        · exact Units.ext (by simpa using h1)
      rw [pow_mul, hqk, ← mul_pow, neg_mul_neg, one_mul, one_pow, neg_neg]
    · obtain ⟨t, rfl⟩ := ho
      rw [pow_mul q, pow_succ (q ^ (2 * t + 1)) (2 * t), pow_mul (q ^ (2 * t + 1)) 2 t, e]
      simp [pow_succ, pow_mul, sq]
  rw [show c * ((k : ℤ) * (k - 1)) = ((k * (k - 1) : ℕ) : ℤ) * c by
    push_cast [Nat.cast_sub (by omega : 1 ≤ k)]; ring, zpow_mul, zpow_natCast,
    ← zpow_natCast ((-q) ^ c), ← zpow_mul, mul_comm c (k : ℤ), zpow_mul, zpow_natCast,
    ← mul_zpow, key]

omit [DecidableEq σ] in
/-- Expanding the variables turns a shift into the shift at the power of `q`. -/
theorem expand_shift_natCast (k : ℕ) (hk : k ≠ 0) (hq : q ^ (2 * k) = 1) (v : σ → ℤ)
    (F : MvPowerSeries σ A) :
    expand k hk (shift (q ^ k) v F) = expand k hk F := by
  congr 1
  ext d
  rw [coeff_shift, zpow_mul, ← zpow_natCast q k, ← zpow_mul q (k : ℤ) 2,
    show (k : ℤ) * 2 = ((2 * k : ℕ) : ℤ) by push_cast; ring, zpow_natCast, hq, one_zpow,
    Units.val_one, one_mul]

/-- At a root of unity the ratios along multiples of the order reduce to the ratios at `q ^ k`
with every variable raised to the `k`th power. -/
theorem IsRatioSystem.expand_eq [IsDomain A] {k : ℕ} (hk : 0 < k)
    (hq : IsPrimitiveRoot ((q : A) ^ 2) k) {R' : (σ → ℤ) → MvPowerSeries σ A}
    (h : IsRatioSystem q C R) (h' : IsRatioSystem (q ^ k) C R') (v : σ → ℤ) :
    R ((k : ℤ) • v) = expand k hk.ne' (R' v) := by
  have hq' : q ^ (2 * k) = 1 := Units.ext (by simpa [pow_mul] using hq.pow_eq_one)
  refine eq_of_equations (T := fun _ => RingHom.id _)
    (Y := fun i => MvPowerSeries.C (((-(q ^ k)) ^ C i i : Aˣ) : A) * X i ^ k)
    (w := C) (N := fun v => R ((k : ℤ) • v)) (W := fun v => expand k hk.ne' (R' v))
    (fun i => by simp [zero_pow hk.ne']) (fun _ _ _ hF => hF)
    (by simp [h.zero]) (by simp [h'.zero]) (fun a b => ?_) (fun a b => ?_) (fun i => ?_)
    (fun i => ?_) v
  · rw [smul_add, h.add, shift_natCast_smul q hq', RingHom.id_apply]
  · rw [h'.add, map_mul, expand_shift_natCast k hk.ne' hq', RingHom.id_apply]
  · simp only [h.single_natCast]
    have : ∀ j, (q : A) ^ (2 * j) = ((q : A) ^ 2) ^ j := fun j => pow_mul _ _ _
    simp only [this]
    rw [prod_one_sub_C_mul_X hk hq]
    simp only [map_sub, map_one, map_pow, Polynomial.aeval_X, LinearMap.sub_apply,
      Module.End.one_apply, h.step_pow, neg_zpow_pow_mul hk hq]
  · simp [h'.single, expand_C, mul_assoc]

end QuiverSeries
