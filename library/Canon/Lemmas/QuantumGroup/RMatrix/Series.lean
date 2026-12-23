/-
Laurent series with coefficients in a noncommutative ring: series in a power of the variable.
-/
import Mathlib.RingTheory.LaurentSeries
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Laurent series in a power of the variable

For a ring `B`, not necessarily commutative, the ring `HahnSeries ℤ B` of Laurent series with
coefficients in `B` (the variable is central) is used as a completion in which infinite sums of
homogeneous elements make sense.  This file provides the series
`QuantumGroup.scaledSeries d t = ∑_n t n z^(d n)` for a positive integer `d`, and two ways of
moving a polynomial past it: an element that commutes with every `t n`
(`single_mul_scaledSeries_comm`), and a two-term polynomial `b₀ z^a + b₁ z^(a + d)`, which turns
into `b₀' z^a + b₁' z^(a + d)` when `b₀ (t (n + 1)) + b₁ (t n) = (t (n + 1)) b₀' + (t n) b₁'` for
all `n` (`single_add_single_mul_scaledSeries`).

It also provides three algebra maps into Laurent series over an algebra `B` over a commutative
ring `k`: the constants (`constCoeff`), the application of an algebra map to the coefficients
(`mapCoeff`), and the map `∑ a_μ [μ] ↦ ∑ φ (a_μ) z^(ℓ μ)` from the polynomial algebra of an
additive monoid `Λ` over an algebra `A`, for an algebra map `φ : A → B` and an additive map
`ℓ : Λ → ℤ` (`laurentOfDegree`).
-/

namespace QuantumGroup

open HahnSeries

variable {B : Type*} [Ring B]

/-- The Laurent series `∑_n t n z^(d n)` with coefficients in a ring `B`: its coefficient at
`d n` is `t n` for every natural number `n`, and the other coefficients are zero.  It is meant
for `d > 0`. -/
noncomputable def scaledSeries (d : ℤ) (t : ℕ → B) : HahnSeries ℤ B :=
  HahnSeries.ofSuppBddBelow (fun m => if 0 ≤ m ∧ d ∣ m then t (m / d).toNat else 0)
    ⟨0, fun m hm => by
      by_contra h
      exact hm (if_neg fun h' => h h'.1)⟩

/-- The coefficients of `scaledSeries d t`. -/
theorem coeff_scaledSeries (d : ℤ) (t : ℕ → B) (m : ℤ) :
    (scaledSeries d t).coeff m = if 0 ≤ m ∧ d ∣ m then t (m / d).toNat else 0 := rfl

/-- The coefficient of `scaledSeries d t` at `d n` is `t n`. -/
theorem coeff_scaledSeries_mul {d : ℤ} (hd : 0 < d) (t : ℕ → B) (n : ℕ) :
    (scaledSeries d t).coeff (d * n) = t n := by
  rw [coeff_scaledSeries, if_pos ⟨by positivity, dvd_mul_right d n⟩,
    Int.mul_ediv_cancel_left _ hd.ne', Int.toNat_natCast]

/-- The coefficient of `scaledSeries d t` vanishes away from the multiples `d n`. -/
theorem coeff_scaledSeries_eq_zero {d : ℤ} (hd : 0 < d) (t : ℕ → B) {m : ℤ}
    (hm : ∀ n : ℕ, m ≠ d * n) : (scaledSeries d t).coeff m = 0 := by
  rw [coeff_scaledSeries, if_neg]
  rintro ⟨h0, c, rfl⟩
  have hc : 0 ≤ c := by
    by_contra hc
    have : d * c < 0 := mul_neg_of_pos_of_neg hd (not_le.mp hc)
    omega
  exact hm c.toNat (by rw [Int.toNat_of_nonneg hc])

/-- Applying a ring homomorphism to the coefficients of `scaledSeries d t`. -/
theorem map_scaledSeries {B' : Type*} [Ring B'] (φ : B →+* B') (d : ℤ) (t : ℕ → B) :
    (scaledSeries d t).map φ = scaledSeries d fun n => φ (t n) := by
  ext m
  rw [HahnSeries.map_coeff, coeff_scaledSeries, coeff_scaledSeries]
  split_ifs
  · rfl
  · exact map_zero φ

/-- A series whose coefficients commute with `b` commutes with the monomial `b z^a`. -/
theorem single_mul_comm_of_forall (a : ℤ) {b : B} {Y : HahnSeries ℤ B}
    (h : ∀ m, b * Y.coeff m = Y.coeff m * b) : single a b * Y = Y * single a b := by
  ext m
  rw [coeff_single_mul, coeff_mul_single, h]

/-- An element that commutes with every `t n` gives monomials that commute with
`scaledSeries d t`. -/
theorem single_mul_scaledSeries_comm (a d : ℤ) {b : B} {t : ℕ → B}
    (h : ∀ n, b * t n = t n * b) :
    single a b * scaledSeries d t = scaledSeries d t * single a b := by
  refine single_mul_comm_of_forall a fun m => ?_
  rw [coeff_scaledSeries]
  split_ifs
  · exact h _
  · rw [mul_zero, zero_mul]

/-- **Moving a two-term polynomial past a series.**  If `b₀ (t 0) = (t 0) b₀'` and
`b₀ (t (n + 1)) + b₁ (t n) = (t (n + 1)) b₀' + (t n) b₁'` for all `n`, then
`(b₀ z^a + b₁ z^(a + d)) * ∑_n t n z^(d n) = (∑_n t n z^(d n)) * (b₀' z^a + b₁' z^(a + d))`. -/
theorem single_add_single_mul_scaledSeries {d : ℤ} (hd : 0 < d) (a : ℤ) {b₀ b₁ b₀' b₁' : B}
    {t : ℕ → B} (h0 : b₀ * t 0 = t 0 * b₀')
    (h : ∀ n, b₀ * t (n + 1) + b₁ * t n = t (n + 1) * b₀' + t n * b₁') :
    (single a b₀ + single (a + d) b₁) * scaledSeries d t =
      scaledSeries d t * (single a b₀' + single (a + d) b₁') := by
  ext m
  rw [add_mul, mul_add, coeff_add, coeff_add, coeff_single_mul, coeff_single_mul,
    coeff_mul_single, coeff_mul_single]
  by_cases hm : ∃ n : ℕ, m - a = d * n
  · obtain ⟨n, hn⟩ := hm
    rcases n with _ | n
    · have e1 : m - a = d * (0 : ℕ) := hn
      have e2 : (scaledSeries d t).coeff (m - (a + d)) = 0 := by
        refine coeff_scaledSeries_eq_zero hd t fun n' hn' => ?_
        have : (0 : ℤ) ≤ d * n' := by positivity
        push_cast at hn
        omega
      rw [e1, coeff_scaledSeries_mul hd, e2, mul_zero, zero_mul, add_zero, add_zero, h0]
    · have e1 : m - a = d * ((n + 1 : ℕ) : ℤ) := hn
      have e2 : m - (a + d) = d * (n : ℤ) := by
        push_cast at hn
        linarith
      rw [e1, e2, coeff_scaledSeries_mul hd, coeff_scaledSeries_mul hd, h n]
  · have e1 : (scaledSeries d t).coeff (m - a) = 0 :=
      coeff_scaledSeries_eq_zero hd t fun n hn => hm ⟨n, hn⟩
    have e2 : (scaledSeries d t).coeff (m - (a + d)) = 0 := by
      refine coeff_scaledSeries_eq_zero hd t fun n hn => hm ⟨n + 1, ?_⟩
      push_cast
      linarith
    rw [e1, e2, mul_zero, mul_zero, zero_mul, zero_mul]

section Algebra

variable {k : Type*} [CommRing k] {A B' : Type*} [Ring A] [Ring B'] [Algebra k A] [Algebra k B]
  [Algebra k B'] {Λ : Type*} [AddCommMonoid Λ]

/-- Applying a ring homomorphism to the coefficients of a monomial. -/
theorem map_single_ringHom (f : B →+* B') (a : ℤ) (b : B) :
    (single a b).map f = single a (f b) := by
  ext m
  rw [HahnSeries.map_coeff, coeff_single, coeff_single]
  split_ifs
  · rfl
  · exact map_zero f

/-- The algebra map of Laurent series that applies an algebra map to the coefficients. -/
noncomputable def mapCoeff (φ : B →ₐ[k] B') : HahnSeries ℤ B →ₐ[k] HahnSeries ℤ B' where
  toFun x := x.map (φ : B →+* B')
  map_one' := by
    rw [← single_zero_one, map_single_ringHom, RingHom.coe_coe, map_one, single_zero_one]
  map_mul' x y := HahnSeries.map_mul ((φ : B →+* B') : B →ₙ+* B')
  map_zero' := by
    ext a
    simp
  map_add' x y := by
    ext a
    simp
  commutes' r := by
    rw [HahnSeries.algebraMap_apply, C_apply, map_single_ringHom, RingHom.coe_coe,
      AlgHom.commutes, HahnSeries.algebraMap_apply, C_apply]

/-- `mapCoeff φ` on a monomial. -/
theorem mapCoeff_single (φ : B →ₐ[k] B') (a : ℤ) (b : B) :
    mapCoeff φ (single a b) = single a (φ b) :=
  map_single_ringHom (φ : B →+* B') a b

/-- `mapCoeff φ` on a series in a power of the variable. -/
theorem mapCoeff_scaledSeries (φ : B →ₐ[k] B') (d : ℤ) (t : ℕ → B) :
    mapCoeff φ (scaledSeries d t) = scaledSeries d fun n => φ (t n) :=
  map_scaledSeries (φ : B →+* B') d t

/-- The constant Laurent series, as an algebra map. -/
noncomputable def constCoeff (k : Type*) [CommRing k] (B : Type*) [Ring B] [Algebra k B] :
    B →ₐ[k] HahnSeries ℤ B :=
  { (C : B →+* HahnSeries ℤ B) with commutes' := fun _ => HahnSeries.algebraMap_apply.symm }

/-- The constant Laurent series of `b` is the monomial `b z^0`. -/
theorem constCoeff_apply (b : B) : constCoeff k B b = single 0 b := rfl

/-- The monoid homomorphism `μ ↦ z^(ℓ μ)` into the Laurent series, for an additive map
`ℓ : Λ → ℤ`. -/
noncomputable def laurentMonomial (B : Type*) [Ring B] (ℓ : Λ →+ ℤ) :
    Multiplicative Λ →* HahnSeries ℤ B where
  toFun μ := single (ℓ μ.toAdd) 1
  map_one' := by simp
  map_mul' μ ν := by
    rw [single_mul_single, one_mul, toAdd_mul, map_add]

/-- The algebra map `∑ a_μ [μ] ↦ ∑ φ (a_μ) z^(ℓ μ)` from the polynomial algebra of an additive
monoid `Λ` over `A` to the Laurent series over `B`, for an algebra map `φ : A → B` and an
additive map `ℓ : Λ → ℤ`. -/
noncomputable def laurentOfDegree (φ : A →ₐ[k] B) (ℓ : Λ →+ ℤ) :
    AddMonoidAlgebra A Λ →ₐ[k] HahnSeries ℤ B :=
  { AddMonoidAlgebra.liftNCRingHom ((C : B →+* HahnSeries ℤ B).comp (φ : A →+* B))
      (laurentMonomial B ℓ) (fun a μ => by
        change C (φ a) * single _ 1 = single _ 1 * C (φ a)
        rw [C_apply, single_mul_single, single_mul_single, zero_add, add_zero, mul_one,
          one_mul]) with
    commutes' := fun r => by
      change AddMonoidAlgebra.liftNC _ _ (AddMonoidAlgebra.single 0 (algebraMap k A r)) = _
      rw [AddMonoidAlgebra.liftNC_single]
      simp [laurentMonomial, HahnSeries.algebraMap_apply] }

/-- `laurentOfDegree φ ℓ` sends `a [μ]` to `φ a z^(ℓ μ)`. -/
theorem laurentOfDegree_single (φ : A →ₐ[k] B) (ℓ : Λ →+ ℤ) (μ : Λ) (a : A) :
    laurentOfDegree φ ℓ (AddMonoidAlgebra.single μ a) = single (ℓ μ) (φ a) := by
  change AddMonoidAlgebra.liftNC _ _ (AddMonoidAlgebra.single μ a) = _
  rw [AddMonoidAlgebra.liftNC_single]
  change C (φ a) * single (ℓ μ) 1 = _
  rw [C_apply, single_mul_single, zero_add, mul_one]

/-- A constant that commutes with the image of `φ` commutes with the image of
`laurentOfDegree φ ℓ`. -/
theorem single_zero_mul_laurentOfDegree_comm (φ : A →ₐ[k] B) (ℓ : Λ →+ ℤ) {b : B}
    (hb : ∀ a, b * φ a = φ a * b) (x : AddMonoidAlgebra A Λ) :
    single 0 b * laurentOfDegree φ ℓ x = laurentOfDegree φ ℓ x * single 0 b := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero, mul_zero, zero_mul]
  | add x y hx hy => rw [map_add, mul_add, add_mul, hx, hy]
  | single μ a =>
    rw [laurentOfDegree_single, single_mul_single, single_mul_single, zero_add, add_zero, hb]

end Algebra

end QuantumGroup
