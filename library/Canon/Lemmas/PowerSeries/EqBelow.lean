import Mathlib.RingTheory.PowerSeries.Inverse
import Canon.Lemmas.Lie.Cabling

/-!
# Congruences of power series below a degree

Two power series over a ring `A`, not necessarily commutative, agree below degree `n`
(`PowerSeries.EqBelow n a b`) when their coefficients of degree less than `n` are equal. This
file gives the calculus of these congruences: they are compatible with sums, products, inverses
of invertible series and homomorphisms of the coefficient rings, and the first coefficient of a
difference of products is the sum of the first coefficients of the differences of the factors.
It also contains the invertible series `1 + f ℏ ^ (n + 1)` (`PowerSeries.oneAddMonomial`), the
limit of a sequence of series that converges coefficientwise, and the behaviour of inverses
under homomorphisms of the coefficient rings.
-/

namespace PowerSeries

section EqBelow

variable {A : Type*} [Ring A]

/-- The invertible series `1 + f ℏ ^ (n + 1)`. -/
noncomputable def oneAddMonomial (n : ℕ) (f : A) : (PowerSeries A)ˣ :=
  (isUnit_iff_constantCoeff.mpr (by
      rw [map_add, map_one, ← coeff_zero_eq_constantCoeff_apply, coeff_monomial,
        if_neg (Nat.succ_ne_zero n).symm, add_zero]
      exact isUnit_one) : IsUnit (1 + monomial (n + 1) f : PowerSeries A)).unit

theorem val_oneAddMonomial (n : ℕ) (f : A) :
    ((oneAddMonomial n f : (PowerSeries A)ˣ) : PowerSeries A) = 1 + monomial (n + 1) f :=
  IsUnit.unit_spec _

theorem EqBelow.refl (n : ℕ) (a : PowerSeries A) : EqBelow n a a := fun _ _ => rfl

theorem EqBelow.symm {n : ℕ} {a b : PowerSeries A} (h : EqBelow n a b) : EqBelow n b a :=
  fun d hd => (h d hd).symm

theorem EqBelow.trans {n : ℕ} {a b c : PowerSeries A} (h : EqBelow n a b) (h' : EqBelow n b c) :
    EqBelow n a c := fun d hd => (h d hd).trans (h' d hd)

theorem EqBelow.mono {m n : ℕ} {a b : PowerSeries A} (h : EqBelow n a b) (hmn : m ≤ n) :
    EqBelow m a b := fun d hd => h d (lt_of_lt_of_le hd hmn)

theorem eqBelow_zero (a b : PowerSeries A) : EqBelow 0 a b :=
  fun d hd => absurd hd (Nat.not_lt_zero d)

theorem eqBelow_succ_iff {n : ℕ} {a b : PowerSeries A} :
    EqBelow (n + 1) a b ↔ EqBelow n a b ∧ coeff n a = coeff n b := by
  refine ⟨fun h => ⟨h.mono (Nat.le_succ n), h n (Nat.lt_succ_self n)⟩, fun h d hd => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hd with hlt | rfl
  · exact h.1 d hlt
  · exact h.2

theorem eqBelow_iff_sub {n : ℕ} {a b : PowerSeries A} : EqBelow n a b ↔ EqBelow n (a - b) 0 := by
  refine ⟨fun h d hd => ?_, fun h d hd => ?_⟩
  · rw [map_sub, h d hd, sub_self, map_zero]
  · have := h d hd
    rw [map_sub, map_zero] at this
    exact sub_eq_zero.mp this

theorem EqBelow.add {n : ℕ} {a a' b b' : PowerSeries A} (ha : EqBelow n a' a)
    (hb : EqBelow n b' b) : EqBelow n (a' + b') (a + b) :=
  fun d hd => by rw [map_add, map_add, ha d hd, hb d hd]

theorem EqBelow.sub {n : ℕ} {a a' b b' : PowerSeries A} (ha : EqBelow n a' a)
    (hb : EqBelow n b' b) : EqBelow n (a' - b') (a - b) :=
  fun d hd => by rw [map_sub, map_sub, ha d hd, hb d hd]

/-- Congruences below degree `n` may be multiplied. -/
theorem EqBelow.mul {n : ℕ} {x x' y y' : PowerSeries A} (hx : EqBelow n x' x)
    (hy : EqBelow n y' y) : EqBelow n (x' * y') (x * y) := by
  intro d hd
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.mem_antidiagonal] at hp
  rw [hx p.1 (by omega), hy p.2 (by omega)]

/-- A homomorphism of the coefficient rings preserves congruences below degree `n`. -/
theorem EqBelow.map {B : Type*} [Ring B] (φ : A →+* B) {n : ℕ} {a b : PowerSeries A}
    (h : EqBelow n a b) : EqBelow n (PowerSeries.map φ a) (PowerSeries.map φ b) :=
  fun d hd => by rw [coeff_map, coeff_map, h d hd]

/-- The inverses of two invertible series that agree below degree `n` agree below degree `n`. -/
theorem EqBelow.inv {n : ℕ} {u v : (PowerSeries A)ˣ}
    (h : EqBelow n (u : PowerSeries A) (v : PowerSeries A)) :
    EqBelow n ((u⁻¹ : (PowerSeries A)ˣ) : PowerSeries A)
      ((v⁻¹ : (PowerSeries A)ˣ) : PowerSeries A) := by
  have key : ((u⁻¹ : (PowerSeries A)ˣ) : PowerSeries A) =
      ((v⁻¹ : (PowerSeries A)ˣ) : PowerSeries A) +
        ((u⁻¹ : (PowerSeries A)ˣ) : PowerSeries A) * ((v : PowerSeries A) - (u : PowerSeries A)) *
          ((v⁻¹ : (PowerSeries A)ˣ) : PowerSeries A) := by
    rw [mul_sub, sub_mul, Units.inv_mul, mul_assoc, Units.mul_inv, mul_one, one_mul]
    abel
  have h0 : EqBelow n ((v : PowerSeries A) - (u : PowerSeries A)) 0 := eqBelow_iff_sub.mp h.symm
  intro d hd
  have h1 := ((EqBelow.refl n ((u⁻¹ : (PowerSeries A)ˣ) : PowerSeries A)).mul h0).mul
    (EqBelow.refl n ((v⁻¹ : (PowerSeries A)ˣ) : PowerSeries A)) d hd
  rw [mul_zero, zero_mul, map_zero] at h1
  rw [key, map_add, h1, add_zero]

/-- The coefficient of degree `n` of a product whose first factor vanishes below degree `n`. -/
theorem coeff_mul_of_eqBelow_zero_left {n : ℕ} {x : PowerSeries A} (hx : EqBelow n x 0)
    (y : PowerSeries A) : coeff n (x * y) = coeff n x * coeff 0 y := by
  rw [coeff_mul, Finset.sum_eq_single (n, 0)]
  · intro p hp hne
    rw [Finset.mem_antidiagonal] at hp
    have hlt : p.1 < n := by
      rcases Nat.lt_or_ge p.1 n with h | h
      · exact h
      · exact absurd (Prod.ext (by omega) (by omega)) hne
    rw [hx p.1 hlt, map_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_antidiagonal.mpr (add_zero n)) h

/-- The coefficient of degree `n` of a product whose second factor vanishes below degree `n`. -/
theorem coeff_mul_of_eqBelow_zero_right {n : ℕ} (x : PowerSeries A) {y : PowerSeries A}
    (hy : EqBelow n y 0) : coeff n (x * y) = coeff 0 x * coeff n y := by
  rw [coeff_mul, Finset.sum_eq_single (0, n)]
  · intro p hp hne
    rw [Finset.mem_antidiagonal] at hp
    have hlt : p.2 < n := by
      rcases Nat.lt_or_ge p.2 n with h | h
      · exact h
      · exact absurd (Prod.ext (by omega) (by omega)) hne
    rw [hy p.2 hlt, map_zero, mul_zero]
  · intro h
    exact absurd (Finset.mem_antidiagonal.mpr (zero_add n)) h

/-- The first coefficient of the difference of two products whose factors agree below degree
`n`, when the constant terms concerned are `1`: the sum of the first coefficients of the
differences of the factors. -/
theorem coeff_mul_sub_mul {n : ℕ} {x x' y y' : PowerSeries A} (hx : EqBelow n x' x)
    (hy : EqBelow n y' y) (hx0 : coeff 0 x = 1) (hy0 : coeff 0 y' = 1) :
    coeff n (x' * y' - x * y) = coeff n (x' - x) + coeff n (y' - y) := by
  have e : x' * y' - x * y = (x' - x) * y' + x * (y' - y) := by
    rw [sub_mul, mul_sub]
    abel
  rw [e, map_add, coeff_mul_of_eqBelow_zero_left (eqBelow_iff_sub.mp hx),
    coeff_mul_of_eqBelow_zero_right _ (eqBelow_iff_sub.mp hy), hy0, hx0, mul_one, one_mul]

/-- The first coefficient of the difference of two products of three factors that agree below
degree `n`, when the constant terms concerned are `1`. -/
theorem coeff_mul_mul_sub_mul_mul {n : ℕ} {x x' y y' z z' : PowerSeries A} (hx : EqBelow n x' x)
    (hy : EqBelow n y' y) (hz : EqBelow n z' z) (hx0 : coeff 0 x = 1) (hy0 : coeff 0 y = 1)
    (hy0' : coeff 0 y' = 1) (hz0 : coeff 0 z' = 1) :
    coeff n (x' * y' * z' - x * y * z) =
      coeff n (x' - x) + coeff n (y' - y) + coeff n (z' - z) := by
  have hxy0 : coeff 0 (x * y) = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply] at hx0 hy0 ⊢
    rw [map_mul, hx0, hy0, mul_one]
  rw [coeff_mul_sub_mul (hx.mul hy) hz hxy0 hz0, coeff_mul_sub_mul hx hy hx0 hy0']

/-- A sequence of series whose consecutive terms `x n`, `x (n + 1)` agree below degree `n + 1`
has the limit `mk fun d => coeff d (x d)`: it agrees with `x n` below degree `n + 1`. -/
theorem eqBelow_mk_of_forall_eqBelow_succ (x : ℕ → PowerSeries A)
    (h : ∀ n, EqBelow (n + 1) (x (n + 1)) (x n)) (n : ℕ) :
    EqBelow (n + 1) (mk fun d => coeff d (x d)) (x n) := by
  intro d hd
  have key : ∀ m, d ≤ m → coeff d (x m) = coeff d (x d) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih => rw [h m d (Nat.lt_succ_of_le hm), ih]
  rw [coeff_mk]
  exact (key n (Nat.lt_succ_iff.mp hd)).symm

/-- Two series that agree below every degree are equal. -/
theorem eq_of_forall_eqBelow {x y : PowerSeries A} (h : ∀ n, EqBelow n x y) : x = y :=
  PowerSeries.ext fun d => h (d + 1) d (Nat.lt_succ_self d)

/-- Two series all of whose coefficients commute with each other commute. -/
theorem commute_of_forall_commute_coeff {x y : PowerSeries A}
    (h : ∀ i j, Commute (coeff i x) (coeff j y)) : Commute x y := by
  refine PowerSeries.ext fun n => ?_
  calc coeff n (x * y) = ∑ p ∈ Finset.antidiagonal n, coeff p.1 x * coeff p.2 y := coeff_mul ..
    _ = ∑ p ∈ Finset.antidiagonal n, coeff p.swap.1 y * coeff p.swap.2 x :=
        Finset.sum_congr rfl fun p _ => (h p.1 p.2).eq
    _ = ∑ p ∈ Finset.antidiagonal n, coeff p.1 y * coeff p.2 x :=
        Finset.Nat.sum_antidiagonal_swap (f := fun p => coeff p.1 y * coeff p.2 x)
    _ = coeff n (y * x) := (coeff_mul ..).symm

/-- The coefficients of a product of series with coefficients in a subring lie in the subring. -/
theorem coeff_mul_mem {S : Subring A} {x y : PowerSeries A} (hx : ∀ n, coeff n x ∈ S)
    (hy : ∀ n, coeff n y ∈ S) (n : ℕ) : coeff n (x * y) ∈ S := by
  rw [coeff_mul]
  exact Subring.sum_mem _ fun p _ => Subring.mul_mem _ (hx _) (hy _)

theorem coeff_zero_oneAddMonomial (n : ℕ) (f : A) :
    coeff 0 ((oneAddMonomial n f : (PowerSeries A)ˣ) : PowerSeries A) = 1 := by
  rw [val_oneAddMonomial, map_add, coeff_one, if_pos rfl, coeff_monomial,
    if_neg (Nat.succ_ne_zero n).symm, add_zero]

/-- The series `1 + f ℏ ^ (n + 1)` agrees with `1` below degree `n + 1`. -/
theorem eqBelow_oneAddMonomial (n : ℕ) (f : A) :
    EqBelow (n + 1) ((oneAddMonomial n f : (PowerSeries A)ˣ) : PowerSeries A) 1 := by
  intro d hd
  rw [val_oneAddMonomial, map_add, coeff_monomial, if_neg (ne_of_lt hd), add_zero]

theorem coeff_succ_oneAddMonomial (n : ℕ) (f : A) :
    coeff (n + 1) ((oneAddMonomial n f : (PowerSeries A)ˣ) : PowerSeries A) = f := by
  rw [val_oneAddMonomial, map_add, coeff_one, if_neg (Nat.succ_ne_zero n), coeff_monomial,
    if_pos rfl, zero_add]

/-- The inverse of `1 + f ℏ ^ (n + 1)` agrees with `1` below degree `n + 1`. -/
theorem eqBelow_inv_oneAddMonomial (n : ℕ) (f : A) :
    EqBelow (n + 1) (((oneAddMonomial n f)⁻¹ : (PowerSeries A)ˣ) : PowerSeries A) 1 := by
  have h := EqBelow.inv (u := oneAddMonomial n f) (v := 1)
    (by rw [Units.val_one]; exact eqBelow_oneAddMonomial n f)
  rwa [inv_one, Units.val_one] at h

theorem coeff_succ_inv_oneAddMonomial (n : ℕ) (f : A) :
    coeff (n + 1) (((oneAddMonomial n f)⁻¹ : (PowerSeries A)ˣ) : PowerSeries A) = -f := by
  have h0 : coeff 0 (((oneAddMonomial n f)⁻¹ : (PowerSeries A)ˣ) : PowerSeries A) = 1 := by
    rw [eqBelow_inv_oneAddMonomial n f 0 (Nat.succ_pos n), coeff_one, if_pos rfl]
  have h := coeff_mul_sub_mul (eqBelow_oneAddMonomial n f) (eqBelow_inv_oneAddMonomial n f)
    (by rw [coeff_one, if_pos rfl]) h0
  rw [Units.mul_inv, mul_one, sub_self, map_zero, map_sub, map_sub, coeff_succ_oneAddMonomial,
    coeff_one, if_neg (Nat.succ_ne_zero n), sub_zero, sub_zero] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

theorem map_oneAddMonomial {B : Type*} [Ring B] (φ : A →+* B) (n : ℕ) (f : A) :
    PowerSeries.map φ ((oneAddMonomial n f : (PowerSeries A)ˣ) : PowerSeries A) =
      ((oneAddMonomial n (φ f) : (PowerSeries B)ˣ) : PowerSeries B) := by
  rw [val_oneAddMonomial, val_oneAddMonomial, map_add, map_one]
  congr 1
  refine PowerSeries.ext fun d => ?_
  rw [coeff_map, coeff_monomial, coeff_monomial, apply_ite φ, map_zero]

/-- A homomorphism of the coefficient rings sends the inverse of an invertible series to the
inverse of its image. -/
theorem map_inv_eq_of_map_eq {B : Type*} [Ring B] (φ : A →+* B) {u : (PowerSeries A)ˣ}
    {v : (PowerSeries B)ˣ} (h : PowerSeries.map φ (u : PowerSeries A) = v) :
    PowerSeries.map φ ((u⁻¹ : (PowerSeries A)ˣ) : PowerSeries A) =
      ((v⁻¹ : (PowerSeries B)ˣ) : PowerSeries B) := by
  apply Units.eq_inv_of_mul_eq_one_left
  rw [← h, ← map_mul, Units.mul_inv, map_one]

/-- A homomorphism of the coefficient rings sends the inverse of an invertible series to a left
inverse of its image. -/
theorem map_inv_mul_map {B : Type*} [Ring B] (φ : A →+* B) (u : (PowerSeries A)ˣ) :
    PowerSeries.map φ ((u⁻¹ : (PowerSeries A)ˣ) : PowerSeries A) *
      PowerSeries.map φ (u : PowerSeries A) = 1 := by
  rw [← map_mul, Units.inv_mul, map_one]

/-- A homomorphism of the coefficient rings sends the inverse of an invertible series to a right
inverse of its image. -/
theorem map_mul_map_inv {B : Type*} [Ring B] (φ : A →+* B) (u : (PowerSeries A)ˣ) :
    PowerSeries.map φ (u : PowerSeries A) *
      PowerSeries.map φ ((u⁻¹ : (PowerSeries A)ˣ) : PowerSeries A) = 1 := by
  rw [← map_mul, Units.mul_inv, map_one]

/-- In front of a product, the image of the inverse of an invertible series cancels against the
image of the series. -/
theorem map_inv_mul_map_mul {B : Type*} [Ring B] (φ : A →+* B) (u : (PowerSeries A)ˣ)
    (z : PowerSeries B) :
    PowerSeries.map φ ((u⁻¹ : (PowerSeries A)ˣ) : PowerSeries A) *
      (PowerSeries.map φ (u : PowerSeries A) * z) = z := by
  rw [← mul_assoc, map_inv_mul_map, one_mul]

/-- In front of a product, the image of an invertible series cancels against the image of its
inverse. -/
theorem map_mul_map_inv_mul {B : Type*} [Ring B] (φ : A →+* B) (u : (PowerSeries A)ˣ)
    (z : PowerSeries B) :
    PowerSeries.map φ (u : PowerSeries A) *
      (PowerSeries.map φ ((u⁻¹ : (PowerSeries A)ˣ) : PowerSeries A) * z) = z := by
  rw [← mul_assoc, map_mul_map_inv, one_mul]

/-- A constant series commutes with a series exactly when the constant commutes with every
coefficient. -/
theorem commute_C_iff_forall_coeff {a : A} {x : PowerSeries A} :
    Commute (C a) x ↔ ∀ n, Commute a (coeff n x) := by
  refine ⟨fun h n => ?_, fun h => PowerSeries.ext fun n => ?_⟩
  · have := congrArg (coeff n) h.eq
    rwa [coeff_C_mul, coeff_mul_C] at this
  · rw [coeff_C_mul, coeff_mul_C]
    exact (h n).eq

end EqBelow

end PowerSeries
