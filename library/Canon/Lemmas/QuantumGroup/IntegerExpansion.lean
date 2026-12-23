/-
Laurent expansions at `q = 0` with integer coefficients.
-/
import Canon.QuantumGroup.IntegralForm
import Canon.Lemmas.QuantumGroup.LaurentExpansion
import Canon.Lemmas.Crystal.Loop.LocalRing

/-!
# Rational functions with integral Laurent expansion at `q = 0`

An element of `ℚ(q) = RatFunc ℚ` has a Laurent expansion at `q = 0`, its image in
`LaurentSeries ℚ`.  This file compares the expansion with the ring `A₀` of functions regular at
`0` and with the value at `0`, and introduces the subring of `ℚ(q)` of the functions whose
expansion has integer coefficients.

* `QuantumGroup.exists_ofPowerSeries_eq_of_mem_regularAtZero`,
  `QuantumGroup.mem_regularAtZero_of_eq_ofPowerSeries`: a function is regular at `0` exactly when
  its expansion is a power series; `QuantumGroup.coeff_zero_of_mem_regularAtZero`: its constant
  term is then the value at `0`.
* `QuantumGroup.integerExpansion`: the subring `ℚ(q) ∩ ℤ((q))`.  It contains `ℤ[q, q⁻¹]`
  (`QuantumGroup.mem_integerExpansion_of_mem_laurentSubalgebra`) and the functions with expansion
  in `1 + q ℤ[[q]]` (`QuantumGroup.IsOnePlusExpansion.mem_integerExpansion`); its constants are
  the integers (`QuantumGroup.algebraMap_mem_integerExpansion_iff`).
* `QuantumGroup.isOnePlusExpansion_of_mem_integerExpansion`: a member that is regular at `0`
  with value `1` has expansion in `1 + q ℤ[[q]]`; `QuantumGroup.exists_expansion_eq_ite_add`: the
  same for the values `1` and `0` at once.
-/

namespace QuantumGroup

open Crystal (regularAtZero evalZero)

open scoped RatFunc

/-- The Laurent expansion of a polynomial is the polynomial seen as a power series. -/
theorem algebraMap_polynomial_eq_ofPowerSeries (P : Polynomial ℚ) :
    algebraMap (RatFunc ℚ) (LaurentSeries ℚ) (algebraMap (Polynomial ℚ) (RatFunc ℚ) P) =
      HahnSeries.ofPowerSeries ℤ ℚ (P : PowerSeries ℚ) :=
  (RatFunc.coe_coe P).symm

/-- The Laurent expansion of a rational number is the constant series. -/
theorem algebraMap_algebraMap_rat (c : ℚ) :
    algebraMap (RatFunc ℚ) (LaurentSeries ℚ) (algebraMap ℚ (RatFunc ℚ) c) = HahnSeries.C c := by
  rw [eq_ratCast (algebraMap ℚ (RatFunc ℚ)), map_ratCast,
    ← eq_ratCast (HahnSeries.C : ℚ →+* LaurentSeries ℚ)]

/-- The Laurent expansion at `q = 0` of a function that is regular at `0` is a power series. -/
theorem exists_ofPowerSeries_eq_of_mem_regularAtZero {a : RatFunc ℚ} (ha : a ∈ regularAtZero) :
    ∃ p : PowerSeries ℚ,
      algebraMap (RatFunc ℚ) (LaurentSeries ℚ) a = HahnSeries.ofPowerSeries ℤ ℚ p := by
  have hd : a.denom.eval 0 ≠ 0 := ha
  have hc : PowerSeries.constantCoeff (a.denom : PowerSeries ℚ) ≠ 0 := by
    rw [Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero]
    exact hd
  refine ⟨(a.num : PowerSeries ℚ) * (a.denom : PowerSeries ℚ)⁻¹, ?_⟩
  have h0 : HahnSeries.ofPowerSeries ℤ ℚ (a.denom : PowerSeries ℚ) ≠ 0 := by
    intro h
    have h1 := congrArg (fun z : LaurentSeries ℚ => z.coeff ((0 : ℕ) : ℤ)) h
    simp only [HahnSeries.ofPowerSeries_apply_coeff, HahnSeries.coeff_zero] at h1
    exact hc (by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact h1)
  conv_lhs => rw [← RatFunc.num_div_denom a]
  rw [map_div₀, algebraMap_polynomial_eq_ofPowerSeries, algebraMap_polynomial_eq_ofPowerSeries,
    div_eq_iff h0, ← map_mul, mul_assoc, PowerSeries.inv_mul_cancel _ hc, mul_one]

/-- The constant term of the Laurent expansion of a function regular at `0` is its value at
`0`. -/
theorem coeff_zero_of_mem_regularAtZero {a : RatFunc ℚ} (ha : a ∈ regularAtZero) :
    (algebraMap (RatFunc ℚ) (LaurentSeries ℚ) a).coeff 0 = evalZero a := by
  obtain ⟨y, hy, hay⟩ := (Crystal.evalZero_eq_iff ha (evalZero a)).mp rfl
  obtain ⟨p, hp⟩ := exists_ofPowerSeries_eq_of_mem_regularAtZero hy
  conv_lhs => rw [hay]
  rw [map_add, map_mul, hp, algebraMap_algebraMap_rat, RatFunc.coe_X,
    ← HahnSeries.ofPowerSeries_X, ← map_mul, HahnSeries.coeff_add,
    coeff_zero_ofPowerSeries_X_mul, add_zero, HahnSeries.C_apply, HahnSeries.coeff_single_same]

/-- A rational function whose Laurent expansion at `q = 0` is a power series is regular at
`0`. -/
theorem mem_regularAtZero_of_eq_ofPowerSeries {a : RatFunc ℚ} {p : PowerSeries ℚ}
    (h : algebraMap (RatFunc ℚ) (LaurentSeries ℚ) a = HahnSeries.ofPowerSeries ℤ ℚ p) :
    a ∈ regularAtZero := by
  by_contra hcon
  obtain ⟨y, hy, hay⟩ := Crystal.exists_inv_eq_X_mul_of_not_mem hcon
  obtain ⟨r, hr⟩ := exists_ofPowerSeries_eq_of_mem_regularAtZero hy
  have ha0 : a ≠ 0 := fun h0 => hcon (h0 ▸ zero_mem _)
  have h1 : a * (RatFunc.X * y) = 1 := by rw [← hay, mul_inv_cancel₀ ha0]
  have h2 := congrArg (fun z => (algebraMap (RatFunc ℚ) (LaurentSeries ℚ) z).coeff 0) h1
  simp only [map_mul, map_one, h, hr, RatFunc.coe_X] at h2
  rw [← HahnSeries.ofPowerSeries_X, ← map_mul, ← map_mul, mul_left_comm,
    coeff_zero_ofPowerSeries_X_mul, HahnSeries.coeff_one, if_pos rfl] at h2
  exact zero_ne_one h2

/-- A rational number is the cast of an integer exactly when it lies in the range of the cast
homomorphism. -/
theorem exists_int_eq_iff_mem_range (x : ℚ) :
    (∃ z : ℤ, x = z) ↔ x ∈ (Int.castRingHom ℚ).range :=
  ⟨fun ⟨z, hz⟩ => ⟨z, hz.symm⟩, fun ⟨z, hz⟩ => ⟨z, hz.symm⟩⟩

/-- The subring `ℚ(q) ∩ ℤ((q))` of `ℚ(q)`: the rational functions whose Laurent expansion at
`q = 0` has integer coefficients. -/
noncomputable def integerExpansion : Subring (RatFunc ℚ) where
  carrier := {a | ∀ t : ℤ, ∃ z : ℤ, (algebraMap (RatFunc ℚ) (LaurentSeries ℚ) a).coeff t = z}
  mul_mem' := by
    intro a b ha hb t
    rw [exists_int_eq_iff_mem_range, map_mul, HahnSeries.coeff_mul]
    exact Subring.sum_mem _ fun ij _ => Subring.mul_mem _
      ((exists_int_eq_iff_mem_range _).mp (ha _)) ((exists_int_eq_iff_mem_range _).mp (hb _))
  one_mem' := by
    intro t
    rw [map_one, HahnSeries.coeff_one]
    split_ifs
    · exact ⟨1, by rw [Int.cast_one]⟩
    · exact ⟨0, by rw [Int.cast_zero]⟩
  add_mem' := by
    intro a b ha hb t
    obtain ⟨z, hz⟩ := ha t
    obtain ⟨w, hw⟩ := hb t
    exact ⟨z + w, by rw [map_add, HahnSeries.coeff_add, hz, hw, Int.cast_add]⟩
  zero_mem' := by
    intro t
    exact ⟨0, by rw [map_zero, HahnSeries.coeff_zero, Int.cast_zero]⟩
  neg_mem' := by
    intro a ha t
    obtain ⟨z, hz⟩ := ha t
    exact ⟨-z, by rw [map_neg, HahnSeries.coeff_neg, hz, Int.cast_neg]⟩

/-- The coefficients of a power series with integer coefficients, seen as a Laurent series over
`ℚ`, are integers. -/
theorem exists_int_coeff_ofPowerSeries_map (u : PowerSeries ℤ) (t : ℤ) :
    ∃ z : ℤ,
      (HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.map (Int.castRingHom ℚ) u)).coeff t = z := by
  rcases lt_or_ge t 0 with ht | ht
  · refine ⟨0, ?_⟩
    rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range, Int.cast_zero]
    rintro ⟨n, hn⟩
    have h1 : ((n : ℕ) : ℤ) = t := hn
    omega
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le ht
    rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_map]
    exact ⟨_, rfl⟩

/-- The variable `q` has integral expansion. -/
theorem X_mem_integerExpansion : (RatFunc.X : RatFunc ℚ) ∈ integerExpansion := by
  intro t
  rw [RatFunc.coe_X, HahnSeries.coeff_single]
  split_ifs
  · exact ⟨1, by rw [Int.cast_one]⟩
  · exact ⟨0, by rw [Int.cast_zero]⟩

/-- The inverse of the variable `q` has integral expansion. -/
theorem inv_X_mem_integerExpansion : (RatFunc.X : RatFunc ℚ)⁻¹ ∈ integerExpansion := by
  intro t
  rw [map_inv₀, RatFunc.coe_X, HahnSeries.inv_single, inv_one, HahnSeries.coeff_single]
  split_ifs
  · exact ⟨1, by rw [Int.cast_one]⟩
  · exact ⟨0, by rw [Int.cast_zero]⟩

/-- The Laurent polynomials in `q` with integer coefficients have integral expansion. -/
theorem mem_integerExpansion_of_mem_laurentSubalgebra {a : RatFunc ℚ}
    (ha : a ∈ laurentSubalgebra ℤ ℚ) : a ∈ integerExpansion := by
  unfold laurentSubalgebra at ha
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact X_mem_integerExpansion
    · rw [Units.val_inv_eq_inv_val]
      exact inv_X_mem_integerExpansion
  | algebraMap m =>
    rw [eq_intCast]
    exact intCast_mem _ m
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

/-- A rational function with expansion in `1 + q ℤ[[q]]` has integral expansion. -/
theorem IsOnePlusExpansion.mem_integerExpansion {a : RatFunc ℚ} (ha : IsOnePlusExpansion a) :
    a ∈ integerExpansion := by
  obtain ⟨u, -, hu⟩ := (isOnePlusExpansion_iff a).mp ha
  intro t
  rw [hu]
  exact exists_int_coeff_ofPowerSeries_map u t

/-- A rational number has integral expansion exactly when it is an integer. -/
theorem algebraMap_mem_integerExpansion_iff (c : ℚ) :
    algebraMap ℚ (RatFunc ℚ) c ∈ integerExpansion ↔ ∃ z : ℤ, c = z := by
  constructor
  · intro h
    have h0 := h 0
    rwa [algebraMap_algebraMap_rat, HahnSeries.C_apply, HahnSeries.coeff_single_same] at h0
  · rintro ⟨m, rfl⟩
    rw [map_intCast]
    exact intCast_mem _ m

/-- A rational function with integral expansion that is regular at `0` with value `1` has
expansion in `1 + q ℤ[[q]]`. -/
theorem isOnePlusExpansion_of_mem_integerExpansion {a : RatFunc ℚ} (ha : a ∈ integerExpansion)
    (h0 : a ∈ regularAtZero) (h1 : evalZero a = 1) : IsOnePlusExpansion a := by
  obtain ⟨p, hp⟩ := exists_ofPowerSeries_eq_of_mem_regularAtZero h0
  have hcoeff : ∀ n : ℕ, ∃ m : ℤ, (m : ℚ) = PowerSeries.coeff n p := by
    intro n
    obtain ⟨m, hm⟩ := ha n
    refine ⟨m, ?_⟩
    rw [hp, HahnSeries.ofPowerSeries_apply_coeff] at hm
    exact hm.symm
  choose c hc using hcoeff
  have hmap : PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.mk c) = p := by
    ext n
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]
    exact hc n
  refine (isOnePlusExpansion_iff a).mpr ⟨PowerSeries.mk c, ?_, by rw [hmap, hp]⟩
  have h2 := coeff_zero_of_mem_regularAtZero h0
  rw [hp, h1] at h2
  have h3 := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) p 0
  rw [Nat.cast_zero, h2] at h3
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
  exact_mod_cast (hc 0).trans h3.symm

/-- A rational function with integral expansion that is regular at `0` with value `1` or `0`
has expansion in `1 + q ℤ[[q]]` or in `q ℤ[[q]]`: the shape of the entries of the Gram matrix of
a family that is orthonormal at `q = 0`. -/
theorem exists_expansion_eq_ite_add {a : RatFunc ℚ} (ha : a ∈ integerExpansion)
    (h0 : a ∈ regularAtZero) (P : Prop) [Decidable P]
    (h1 : evalZero a = if P then 1 else 0) :
    ∃ p : PowerSeries ℤ, algebraMap (RatFunc ℚ) (LaurentSeries ℚ) a = (if P then 1 else 0) +
      HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.X * PowerSeries.map (Int.castRingHom ℚ) p) := by
  by_cases hP : P
  · rw [if_pos hP] at h1 ⊢
    exact isOnePlusExpansion_of_mem_integerExpansion ha h0 h1
  · rw [if_neg hP] at h1 ⊢
    obtain ⟨p, hp⟩ := isOnePlusExpansion_of_mem_integerExpansion
      (add_mem (one_mem _) ha) (add_mem (one_mem _) h0)
      (by rw [Crystal.evalZero_add (one_mem _) h0, h1, Crystal.evalZero_one, add_zero])
    refine ⟨p, ?_⟩
    rw [map_add, map_one] at hp
    rw [zero_add]
    exact add_left_cancel hp

end QuantumGroup
