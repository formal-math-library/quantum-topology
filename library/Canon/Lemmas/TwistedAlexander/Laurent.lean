import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Span

/-!
# Laurent polynomial lemmas for twisted Alexander modules

## Elementary facts about `t - 1`, `t + 1` and `t ^ n - 1` in `ℤ[t^{±1}]`

The Laurent polynomial `t ^ n - 1` divides every `t ^ (n m) - 1`, so that powers of `t` with
exponents congruent modulo `n` agree modulo `t ^ n - 1`. Evaluation at `t = 1` and at `t = -1`
shows that `t - 1` is not a unit and that `t ^ 2 - 1` does not divide `(t - 1) ^ 2`. Evaluation
at `t = 2` shows that `t - 2` and `2 t - 1` do not differ by a unit.

## Finitely supported families of Laurent polynomials fixed by a twisted shift

Let `G` be a group, `a ∈ G`, `n ≠ 0` an integer and `R` a domain.  A finitely supported function
`x : G → R[T;T⁻¹]` with `x (a * b) = T ^ n * x b` for all `b` vanishes: along an orbit of `a` the
non-zero values would have pairwise distinct degrees and the orbit would lie in the support.
This is the reason why an element `g` of a group `π` with `φ(g) ≠ 0` fixes no non-zero vector of
the module `R[G][t^{±1}]` on which twisted Alexander polynomials are built.

## The twisted cyclic shift of `ℤ[ℤ/n][t^{±1}]`

On the free `ℤ[t^{±1}]`-module with basis `ℤ/n` consider the twisted shift that sends the basis
vector `j` to `t` times the basis vector `j + 1`. Its `n`-th power is multiplication by `t ^ n`,
and its module of coinvariants, the quotient by the image of `shift - 1`, is
`ℤ[t^{±1}] / (t ^ n - 1)`: every basis vector becomes a power of `t` times the basis vector `0`,
on which the only relation left is `t ^ n = 1`.  This is the action of a generator of `ℤ` on the
coefficient module of the twisted Alexander polynomial for the homomorphism `ℤ → ℤ/n`.

## Coordinates for the group with two elements

For the group `G` with two elements, `ℤ[G][t^{±1}]` is identified with the pairs of Laurent
polynomials (`TwistedAlexanderB.zmodTwoCoordinates`).
-/

open scoped LaurentPolynomial

open LaurentPolynomial

namespace TwistedAlexanderB

/-! ### Divisibility and units -/

/-- `t ^ n - 1` divides `t ^ (n m) - 1` for all integers `n` and `m`. -/
theorem T_sub_one_dvd (n m : ℤ) : (T n - 1 : ℤ[T;T⁻¹]) ∣ T (n * m) - 1 := by
  have hnat : ∀ k : ℕ, (T n - 1 : ℤ[T;T⁻¹]) ∣ T (n * (k : ℤ)) - 1 := by
    intro k
    have h := sub_dvd_pow_sub_pow (T n : ℤ[T;T⁻¹]) 1 k
    rwa [one_pow, T_pow, mul_comm] at h
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · exact hnat k
  · have h : (T (n * -(k : ℤ)) - 1 : ℤ[T;T⁻¹]) = -(T (n * -(k : ℤ))) * (T (n * (k : ℤ)) - 1) := by
      rw [mul_sub, neg_mul, ← T_add, mul_neg, neg_add_cancel, T_zero]
      ring
    rw [h]
    exact (hnat k).mul_left _

/-- Powers of `t` whose exponents are congruent modulo `n` agree modulo `t ^ n - 1`. -/
theorem T_sub_T_mem_span {n k l : ℤ} (h : n ∣ k - l) :
    (T k - T l : ℤ[T;T⁻¹]) ∈ Ideal.span {(T n - 1 : ℤ[T;T⁻¹])} := by
  obtain ⟨m, hm⟩ := h
  have h2 : (T k - T l : ℤ[T;T⁻¹]) = T l * (T (n * m) - 1) := by
    rw [mul_sub, ← T_add, ← hm, mul_one]
    congr 2
    ring
  rw [h2]
  exact Ideal.mem_span_singleton.mpr ((T_sub_one_dvd n m).mul_left _)

/-- `t - 1` divides `t ^ n - 1` for every integer `n`. -/
theorem T_one_sub_one_dvd (n : ℤ) : (T 1 - 1 : ℤ[T;T⁻¹]) ∣ T n - 1 := by
  have h := T_sub_one_dvd 1 n
  rwa [one_mul] at h

/-- Evaluation of Laurent polynomials at `t = 1`. -/
noncomputable def evalOne : ℤ[T;T⁻¹] →+* ℤ := LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ)

/-- Evaluation of Laurent polynomials at `t = -1`. -/
noncomputable def evalNegOne : ℤ[T;T⁻¹] →+* ℤ := LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1 : ℤˣ)

/-- The value of `t ^ n` at `t = 1`. -/
theorem evalOne_T (n : ℤ) : evalOne (T n) = 1 := by
  simp [evalOne, LaurentPolynomial.eval₂_T]

/-- The value of a constant at `t = -1`. -/
theorem evalNegOne_C (a : ℤ) : evalNegOne (C a) = a := by
  simp [evalNegOne]

/-- The value of `t` at `t = -1`. -/
theorem evalNegOne_T_one : evalNegOne (T 1) = -1 := by
  simp [evalNegOne, LaurentPolynomial.eval₂_T]

/-- The value of `t ^ 2` at `t = -1`. -/
theorem evalNegOne_T_two : evalNegOne (T 2) = 1 := by
  simp [evalNegOne, LaurentPolynomial.eval₂_T]

/-- `t - 1` is not a unit of `ℤ[t^{±1}]`. -/
theorem not_isUnit_T_one_sub_one : ¬ IsUnit (T 1 - 1 : ℤ[T;T⁻¹]) := by
  intro hu
  have h := hu.map evalOne
  simp [evalOne_T] at h

/-- `t - 1` is not zero. -/
theorem T_one_sub_one_ne_zero : (T 1 - 1 : ℤ[T;T⁻¹]) ≠ 0 := by
  intro h
  have h2 := congrArg evalNegOne h
  simp [evalNegOne_T_one] at h2

/-- `t ^ 2 - 1 = (t - 1) (t + 1)`. -/
theorem T_two_sub_one_eq : (T 2 - 1 : ℤ[T;T⁻¹]) = (T 1 - 1) * (T 1 + 1) := by
  have h : (T 2 : ℤ[T;T⁻¹]) = T 1 * T 1 := by rw [← T_add]; rfl
  rw [h]
  ring

/-- `t ^ 2 - 1` does not divide `(t - 1) ^ 2`. -/
theorem not_T_two_sub_one_dvd_sq : ¬ (T 2 - 1 : ℤ[T;T⁻¹]) ∣ (T 1 - 1) * (T 1 - 1) := by
  rw [T_two_sub_one_eq]
  intro h
  have h2 : (T 1 + 1 : ℤ[T;T⁻¹]) ∣ T 1 - 1 :=
    (mul_dvd_mul_iff_left T_one_sub_one_ne_zero).mp h
  have h3 := map_dvd evalNegOne h2
  simp [evalNegOne_T_one] at h3

/-- The Laurent polynomials `t - 2` and `2 t - 1` do not differ by a unit: the first vanishes at
`t = 2` and the second does not. -/
theorem not_associated_T_one_sub_two :
    ¬ Associated (T 1 - 2 : ℤ[T;T⁻¹]) (2 * T 1 - 1) := by
  intro h
  have h2 := h.map
    (LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (Units.mk0 (2 : ℚ) two_ne_zero)).toMonoidHom
  have e2 : LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (Units.mk0 (2 : ℚ) two_ne_zero)
      (2 : ℤ[T;T⁻¹]) = 2 := map_ofNat _ 2
  simp only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, map_sub, map_mul, e2,
    map_one, LaurentPolynomial.eval₂_T, zpow_one, Units.val_mk0] at h2
  norm_num at h2
  exact three_ne_zero (zero_dvd_iff.mp h2.dvd)

/-! ### Vectors fixed by a twisted shift -/

/-- The powers of `T` are pairwise distinct. -/
theorem T_injective {R : Type*} [CommRing R] [Nontrivial R] :
    Function.Injective (T : ℤ → R[T;T⁻¹]) := by
  intro i j h
  have h2 := congrArg LaurentPolynomial.degree h
  simpa [degree_T] using h2

/-- A finitely supported family of Laurent polynomials over a domain, indexed by a group, which is
multiplied by `T ^ n`, `n ≠ 0`, under left translation by `a` vanishes. -/
theorem eq_zero_of_apply_mul_eq_T_mul {R : Type*} [CommRing R] [IsDomain R] {G : Type*} [Group G]
    (x : G →₀ R[T;T⁻¹]) (a : G) {n : ℤ} (hn : n ≠ 0) (h : ∀ b : G, x (a * b) = T n * x b) :
    x = 0 := by
  by_contra hx
  obtain ⟨b, hb⟩ : ∃ b, x b ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hx (Finsupp.ext hcon)
  have hpow : ∀ k : ℕ, x (a ^ k * b) = T (k * n) * x b := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc, h, ih, ← mul_assoc, ← T_add]
      congr 2
      push_cast
      ring
  have hmem : ∀ k : ℕ, a ^ k * b ∈ x.support := by
    intro k
    rw [Finsupp.mem_support_iff, hpow]
    exact mul_ne_zero (isUnit_T _).ne_zero hb
  have hninj : ¬ Function.Injective fun k : ℕ => (⟨a ^ k * b, hmem k⟩ : x.support) :=
    not_injective_infinite_finite _
  apply hninj
  intro k l hkl
  have h1 : a ^ k * b = a ^ l * b := congrArg Subtype.val hkl
  have h2 : T (k * n) * x b = T (l * n) * x b := by rw [← hpow, ← hpow, h1]
  have h3 : (T (k * n) : R[T;T⁻¹]) = T (l * n) := mul_right_cancel₀ hb h2
  have h4 : (k : ℤ) * n = l * n := T_injective h3
  exact_mod_cast mul_right_cancel₀ hn h4

/-! ### The twisted cyclic shift -/

section CyclicShift

variable (n : ℕ)

/-- The twisted cyclic shift of `ℤ[ℤ/n][t^{±1}]`: the basis vector `j` with coefficient `p` goes
to the basis vector `j + 1` with coefficient `t p`. -/
noncomputable def cyclicShift : (Multiplicative (ZMod n) →₀ ℤ[T;T⁻¹]) →ₗ[ℤ[T;T⁻¹]]
    (Multiplicative (ZMod n) →₀ ℤ[T;T⁻¹]) :=
  (T 1 : ℤ[T;T⁻¹]) •
    Finsupp.lmapDomain ℤ[T;T⁻¹] ℤ[T;T⁻¹] (Multiplicative.ofAdd (1 : ZMod n) * ·)

/-- The twisted shift on a basis vector. -/
theorem cyclicShift_single (j : Multiplicative (ZMod n)) (p : ℤ[T;T⁻¹]) :
    cyclicShift n (Finsupp.single j p)
      = Finsupp.single (Multiplicative.ofAdd (1 : ZMod n) * j) (T 1 * p) := by
  simp [cyclicShift, Finsupp.lmapDomain_apply]

/-- Modulo the image of `shift - 1`, the shift acts trivially. -/
theorem mkQ_cyclicShift (x : Multiplicative (ZMod n) →₀ ℤ[T;T⁻¹]) :
    (LinearMap.range (cyclicShift n - LinearMap.id)).mkQ (cyclicShift n x)
      = (LinearMap.range (cyclicShift n - LinearMap.id)).mkQ x := by
  rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact ⟨x, rfl⟩

/-- Modulo the image of `shift - 1`, the basis vector `m` with coefficient `t ^ m q` is the
basis vector `0` with coefficient `q`. -/
theorem mkQ_single_natCast (m : ℕ) (q : ℤ[T;T⁻¹]) :
    (LinearMap.range (cyclicShift n - LinearMap.id)).mkQ
        (Finsupp.single (Multiplicative.ofAdd (m : ZMod n)) (T (m : ℤ) * q))
      = (LinearMap.range (cyclicShift n - LinearMap.id)).mkQ (Finsupp.single 1 q) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h : Finsupp.single (Multiplicative.ofAdd ((m + 1 : ℕ) : ZMod n)) (T ((m + 1 : ℕ) : ℤ) * q)
        = cyclicShift n (Finsupp.single (Multiplicative.ofAdd (m : ZMod n)) (T (m : ℤ) * q)) := by
      rw [cyclicShift_single, ← ofAdd_add, ← mul_assoc, ← T_add]
      push_cast
      rw [add_comm (m : ZMod n), add_comm (m : ℤ)]
    rw [h, mkQ_cyclicShift, ih]

/-- The basis vector `0` with a coefficient divisible by `t ^ n - 1` lies in the image of
`shift - 1`. -/
theorem mkQ_single_one_eq_zero {r : ℤ[T;T⁻¹]}
    (hr : r ∈ Ideal.span {(T (n : ℤ) - 1 : ℤ[T;T⁻¹])}) :
    (LinearMap.range (cyclicShift n - LinearMap.id)).mkQ (Finsupp.single 1 r) = 0 := by
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.mp hr
  have h := mkQ_single_natCast n n q
  rw [ZMod.natCast_self, ofAdd_zero] at h
  rw [mul_sub, mul_one, Finsupp.single_sub, map_sub, mul_comm, h, sub_self]

/-- The weighted sum of the coordinates: the basis vector `j` goes to `t ^ (-j)`, for the
representative of `j` in `{0, …, n - 1}`. -/
noncomputable def cyclicWeight : (Multiplicative (ZMod n) →₀ ℤ[T;T⁻¹]) →ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹] :=
  Finsupp.linearCombination ℤ[T;T⁻¹]
    fun j : Multiplicative (ZMod n) => (T (-((Multiplicative.toAdd j).val : ℤ)) : ℤ[T;T⁻¹])

/-- The weighted sum of a basis vector. -/
theorem cyclicWeight_single (j : Multiplicative (ZMod n)) (p : ℤ[T;T⁻¹]) :
    cyclicWeight n (Finsupp.single j p) = p * T (-((Multiplicative.toAdd j).val : ℤ)) := by
  simp [cyclicWeight]

variable [NeZero n]

/-- The weighted sum changes by a multiple of `t ^ n - 1` under the twisted shift. -/
theorem cyclicWeight_shift_sub_mem (x : Multiplicative (ZMod n) →₀ ℤ[T;T⁻¹]) :
    cyclicWeight n (cyclicShift n x - x) ∈ Ideal.span {(T (n : ℤ) - 1 : ℤ[T;T⁻¹])} := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    have h : cyclicWeight n (cyclicShift n (x + y) - (x + y))
        = cyclicWeight n (cyclicShift n x - x) + cyclicWeight n (cyclicShift n y - y) := by
      simp only [map_add, map_sub]
      ring
    rw [h]
    exact Ideal.add_mem _ hx hy
  | single j p =>
    rw [map_sub, cyclicShift_single, cyclicWeight_single, cyclicWeight_single]
    have h : (T 1 * p *
          T (-((Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod n) * j)).val : ℤ))
        - p * T (-((Multiplicative.toAdd j).val : ℤ)) : ℤ[T;T⁻¹])
        = p * (T (1 - ((Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod n) * j)).val : ℤ))
          - T (-((Multiplicative.toAdd j).val : ℤ))) := by
      rw [sub_eq_add_neg (1 : ℤ), T_add]
      ring
    rw [h]
    refine Ideal.mul_mem_left _ _ (T_sub_T_mem_span ?_)
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    simp

/-- Modulo the image of `shift - 1`, every vector is the basis vector `0` with its weighted sum
as coefficient. -/
theorem mkQ_eq_mkQ_single_cyclicWeight (x : Multiplicative (ZMod n) →₀ ℤ[T;T⁻¹]) :
    (LinearMap.range (cyclicShift n - LinearMap.id)).mkQ x
      = (LinearMap.range (cyclicShift n - LinearMap.id)).mkQ
          (Finsupp.single 1 (cyclicWeight n x)) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy, map_add, Finsupp.single_add, map_add]
  | single j p =>
    rw [cyclicWeight_single, ← mkQ_single_natCast n (Multiplicative.toAdd j).val,
      ZMod.natCast_zmod_val, ofAdd_toAdd]
    congr 2
    rw [mul_comm p, ← mul_assoc, ← T_add, add_neg_cancel, T_zero, one_mul]

/-- The coinvariants of the twisted cyclic shift of `ℤ[ℤ/n][t^{±1}]` are
`ℤ[t^{±1}] / (t ^ n - 1)`. -/
noncomputable def cyclicShiftQuotientEquiv :
    (ℤ[T;T⁻¹] ⧸ Ideal.span {(T (n : ℤ) - 1 : ℤ[T;T⁻¹])}) ≃ₗ[ℤ[T;T⁻¹]]
      ((Multiplicative (ZMod n) →₀ ℤ[T;T⁻¹]) ⧸ LinearMap.range (cyclicShift n - LinearMap.id)) :=
  LinearEquiv.ofLinearMap
    ((Ideal.span {(T (n : ℤ) - 1 : ℤ[T;T⁻¹])}).liftQ
      ((LinearMap.range (cyclicShift n - LinearMap.id)).mkQ ∘ₗ Finsupp.lsingle 1)
      (fun r hr => mkQ_single_one_eq_zero n hr))
    ((LinearMap.range (cyclicShift n - LinearMap.id)).liftQ
      ((Ideal.span {(T (n : ℤ) - 1 : ℤ[T;T⁻¹])}).mkQ ∘ₗ cyclicWeight n)
      (by
        rintro y ⟨x, rfl⟩
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        exact cyclicWeight_shift_sub_mem n x))
    (by
      refine LinearMap.ext fun y => ?_
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ y
      simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
        Submodule.liftQ_apply, LinearMap.id_coe, id_eq]
      exact (mkQ_eq_mkQ_single_cyclicWeight n x).symm)
    (by
      refine LinearMap.ext fun y => ?_
      obtain ⟨r, rfl⟩ := Submodule.mkQ_surjective _ y
      change (Ideal.span {(T (n : ℤ) - 1 : ℤ[T;T⁻¹])}).mkQ (cyclicWeight n (Finsupp.single 1 r))
        = (Ideal.span {(T (n : ℤ) - 1 : ℤ[T;T⁻¹])}).mkQ r
      rw [cyclicWeight_single, toAdd_one, ZMod.val_zero, Nat.cast_zero, neg_zero, T_zero, mul_one])

end CyclicShift

/-! ### Coordinates for the group with two elements -/

/-- The coordinates of `ℤ[G][t^{±1}]` for the group `G` with two elements. -/
noncomputable def zmodTwoCoordinates :
    (Multiplicative (ZMod 2) →₀ ℤ[T;T⁻¹]) ≃ₗ[ℤ[T;T⁻¹]] (Fin 2 → ℤ[T;T⁻¹]) :=
  (Finsupp.linearEquivFunOnFinite ℤ[T;T⁻¹] ℤ[T;T⁻¹] (Multiplicative (ZMod 2))).trans
    (LinearEquiv.funCongrLeft ℤ[T;T⁻¹] ℤ[T;T⁻¹]
      ((ZMod.finEquiv 2).toEquiv.trans Multiplicative.ofAdd))

/-- The coordinates are the two values. -/
theorem zmodTwoCoordinates_apply (x : Multiplicative (ZMod 2) →₀ ℤ[T;T⁻¹]) (i : Fin 2) :
    zmodTwoCoordinates x i = x (Multiplicative.ofAdd (ZMod.finEquiv 2 i)) :=
  rfl

/-! ### Coefficients -/

/-- The coefficients of `t ^ n - 1`, for `n ≥ 1`. -/
theorem coeff_T_natCast_sub_one (n : ℕ) [NeZero n] (k : ℤ) :
    (T (n : ℤ) - 1 : ℤ[T;T⁻¹]).coeff k = if k = n then 1 else if k = 0 then -1 else 0 := by
  have hn : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (NeZero.ne n)
  rw [← T_zero]
  simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, T_apply]
  split_ifs <;> omega

/-- The coefficients of `T 4 + T 2 + 1`. -/
theorem coeff_T_four_add_T_two_add_one (n : ℤ) : (T 4 + T 2 + 1 : ℤ[T;T⁻¹]).coeff n =
    if n = 4 then 1 else if n = 2 then 1 else if n = 0 then 1 else 0 := by
  rw [← T_zero]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, T_apply]
  split_ifs <;> omega

end TwistedAlexanderB
