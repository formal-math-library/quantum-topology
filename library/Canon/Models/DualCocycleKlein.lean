import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

namespace DualCocycleKlein

/-- `(-1)^n` depends only on the parity of `n`, in a monoid with a distributive negation. -/
theorem neg_one_pow_mod_two {M : Type*} [Monoid M] [HasDistribNeg M] (n : ℕ) :
    (-1 : M) ^ n = (-1) ^ (n % 2) := by
  rw [← Nat.mod_add_div n 2, pow_add, pow_mul]
  simp [sq]

/-- The cocycle identity for the exponent `a b ↦ a b` on `ℤ/2`, computed on representatives. -/
theorem exp_cocycle (a b c : ZMod 2) :
    a.val * b.val + (a + b).val * c.val = b.val * c.val + a.val * (b + c).val := by
  revert a b c
  decide

/-- The symmetric cocycle `c(x, y) = 2^{x₁y₁} 3^{x₂y₂}` on `ℤ/2 × ℤ/2` with values in `ℚ^×`. -/
noncomputable def cocycle (x y : ZMod 2 × ZMod 2) : ℚˣ :=
  Units.mk0 2 two_ne_zero ^ (x.1.val * y.1.val) * Units.mk0 3 (by norm_num) ^ (x.2.val * y.2.val)

/-- The cocycle is normalised on the left: `c(0, x) = 1`. -/
theorem cocycle_zero_left (x : ZMod 2 × ZMod 2) : cocycle 0 x = 1 := by
  simp [cocycle]

/-- The cocycle is symmetric: `c(x, y) = c(y, x)`. -/
theorem cocycle_comm (x y : ZMod 2 × ZMod 2) : cocycle x y = cocycle y x := by
  simp only [cocycle, mul_comm x.1.val, mul_comm x.2.val]

/-- The cocycle condition `c(x, y) c(x + y, z) = c(y, z) c(x, y + z)`. -/
theorem cocycle_assoc (x y z : ZMod 2 × ZMod 2) :
    cocycle x y * cocycle (x + y) z = cocycle y z * cocycle x (y + z) := by
  simp only [cocycle, Prod.fst_add, Prod.snd_add]
  rw [mul_mul_mul_comm, ← pow_add, ← pow_add, exp_cocycle, exp_cocycle, mul_mul_mul_comm,
    ← pow_add, ← pow_add]

/-- The value `c((1, 0), (1, 0)) = 2`. -/
theorem cocycle_fst_fst : (cocycle (1, 0) (1, 0) : ℚ) = 2 := by
  simp [cocycle, show ZMod.val (1 : ZMod 2) = 1 from rfl]

/-- The symmetric function `c_{p,q}(x, y) = p^{x₁y₁} q^{x₂y₂}` on `ℤ/2 × ℤ/2` with values in
`ℚ^×`, for units `p, q`; `cocycle` is `c_{2,3}`. -/
def pairCocycle (p q : ℚˣ) (x y : ZMod 2 × ZMod 2) : ℚˣ :=
  p ^ (x.1.val * y.1.val) * q ^ (x.2.val * y.2.val)

/-- `c_{p,q}` is normalised on the left: `c_{p,q}(0, x) = 1`. -/
theorem pairCocycle_zero_left (p q : ℚˣ) (x : ZMod 2 × ZMod 2) : pairCocycle p q 0 x = 1 := by
  simp [pairCocycle]

/-- `c_{p,q}` is symmetric. -/
theorem pairCocycle_comm (p q : ℚˣ) (x y : ZMod 2 × ZMod 2) :
    pairCocycle p q x y = pairCocycle p q y x := by
  simp only [pairCocycle, mul_comm x.1.val, mul_comm x.2.val]

/-- `c_{p,q}` satisfies the cocycle condition. -/
theorem pairCocycle_assoc (p q : ℚˣ) (x y z : ZMod 2 × ZMod 2) :
    pairCocycle p q x y * pairCocycle p q (x + y) z =
      pairCocycle p q y z * pairCocycle p q x (y + z) := by
  simp only [pairCocycle, Prod.fst_add, Prod.snd_add]
  rw [mul_mul_mul_comm, ← pow_add, ← pow_add, exp_cocycle, exp_cocycle, mul_mul_mul_comm,
    ← pow_add, ← pow_add]

/-- The unit `2 ∈ ℚ^×`. -/
noncomputable def twoUnit : ℚˣ := Units.mk0 2 two_ne_zero

/-- The unit `3 ∈ ℚ^×`. -/
noncomputable def threeUnit : ℚˣ := Units.mk0 3 (by norm_num)

/-- The unit `8 ∈ ℚ^×`. -/
noncomputable def eightUnit : ℚˣ := Units.mk0 8 (by norm_num)

/-- `c_{2,3}` is the cocycle `2^{x₁y₁} 3^{x₂y₂}`. -/
theorem pairCocycle_two_three (x y : ZMod 2 × ZMod 2) :
    pairCocycle twoUnit threeUnit x y = cocycle x y :=
  rfl

/-- `c_{8,3}` and `c_{2,3}` differ by the coboundary of `u(x) = 2^{x₁}`:
`u(x + y) c_{8,3}(x, y) = c_{2,3}(x, y) u(x) u(y)`. -/
theorem twoPow_mul_pairCocycle_eight (x y : ZMod 2 × ZMod 2) :
    twoUnit ^ (x + y).1.val * pairCocycle eightUnit threeUnit x y =
      cocycle x y * (twoUnit ^ x.1.val * twoUnit ^ y.1.val) := by
  have h8 : eightUnit = twoUnit ^ 3 := by
    ext
    norm_num [eightUnit, twoUnit]
  have key : ∀ a b : ZMod 2, (a + b).val + 3 * (a.val * b.val) = a.val * b.val + (a.val + b.val) :=
    by decide
  have e : twoUnit ^ (x.1 + y.1).val * twoUnit ^ (3 * (x.1.val * y.1.val)) =
      twoUnit ^ (x.1.val * y.1.val) * (twoUnit ^ x.1.val * twoUnit ^ y.1.val) := by
    rw [← pow_add, ← pow_add, ← pow_add, key]
  rw [← pairCocycle_two_three]
  simp only [pairCocycle, Prod.fst_add, h8, ← pow_mul]
  calc twoUnit ^ (x.1 + y.1).val *
        (twoUnit ^ (3 * (x.1.val * y.1.val)) * threeUnit ^ (x.2.val * y.2.val))
      = (twoUnit ^ (x.1 + y.1).val * twoUnit ^ (3 * (x.1.val * y.1.val))) *
          threeUnit ^ (x.2.val * y.2.val) := (mul_assoc _ _ _).symm
    _ = _ := by rw [e]; ac_rfl

/-- The value `c_{8,3}((1, 0), (1, 0)) = 8`. -/
theorem pairCocycle_eight_fst_fst : (pairCocycle eightUnit threeUnit (1, 0) (1, 0) : ℚ) = 8 := by
  simp [pairCocycle, eightUnit, show ZMod.val (1 : ZMod 2) = 1 from rfl]

/-- The value `c_{2,3}((0, 1), (0, 1)) = 3`. -/
theorem cocycle_snd_snd : (cocycle (0, 1) (0, 1) : ℚ) = 3 := by
  simp [cocycle, show ZMod.val (1 : ZMod 2) = 1 from rfl]

/-- The value `c_{2,1}((0, 1), (0, 1)) = 1`. -/
theorem pairCocycle_two_one_snd_snd : (pairCocycle twoUnit 1 (0, 1) (0, 1) : ℚ) = 1 := by
  simp [pairCocycle]

/-- The skew function `(-1)^{x₁y₂}` on `ℤ/2 × ℤ/2`, with values in `ℚ^×`. -/
def skew (x y : ZMod 2 × ZMod 2) : ℚˣ := (-1) ^ (x.1.val * y.2.val)

/-- The skew function is normalised on the left: `s(0, x) = 1`. -/
theorem skew_zero_left (x : ZMod 2 × ZMod 2) : skew 0 x = 1 := by
  simp [skew]

/-- The skew function satisfies the cocycle condition (its exponent is bilinear mod 2). -/
theorem skew_assoc (x y z : ZMod 2 × ZMod 2) :
    skew x y * skew (x + y) z = skew y z * skew x (y + z) := by
  have key : ∀ a₁ b₁ b₂ c₂ : ZMod 2, (a₁.val * b₂.val + (a₁ + b₁).val * c₂.val) % 2 =
      (b₁.val * c₂.val + a₁.val * (b₂ + c₂).val) % 2 := by decide
  simp only [skew, Prod.fst_add, Prod.snd_add, ← pow_add]
  rw [neg_one_pow_mod_two, key, ← neg_one_pow_mod_two]

/-- The skew function is not symmetric: `s((1, 0), (0, 1)) = -1 ≠ 1 = s((0, 1), (1, 0))`. -/
theorem skew_not_comm : ¬ ∀ x y : ZMod 2 × ZMod 2, skew x y = skew y x := by
  intro h
  have h1 := congrArg Units.val (h (1, 0) (0, 1))
  simp [skew, show ZMod.val (1 : ZMod 2) = 1 from rfl] at h1
  norm_num at h1

/-- The exponent of the bump: `1` at `((1, 0), (0, 1))` and `((0, 1), (1, 0))`, else `0`. -/
def bumpExp (x y : ZMod 2 × ZMod 2) : ℕ :=
  if (x = (1, 0) ∧ y = (0, 1)) ∨ (x = (0, 1) ∧ y = (1, 0)) then 1 else 0

/-- The bump `2^{b(x, y)}`: a normalised symmetric function that is not a cocycle. -/
noncomputable def bump (x y : ZMod 2 × ZMod 2) : ℚˣ := Units.mk0 2 two_ne_zero ^ bumpExp x y

/-- The bump is normalised on the left: `b(0, x) = 1`. -/
theorem bump_zero_left (x : ZMod 2 × ZMod 2) : bump 0 x = 1 := by
  revert x
  unfold bump bumpExp
  decide +revert

/-- The bump is symmetric. -/
theorem bump_comm (x y : ZMod 2 × ZMod 2) : bump x y = bump y x := by
  have : bumpExp x y = bumpExp y x := by revert x y; unfold bumpExp; decide
  rw [bump, bump, this]

/-- The bump fails the cocycle condition at `((1, 0), (0, 1), (0, 1))`. -/
theorem bump_not_assoc :
    ¬ ∀ x y z : ZMod 2 × ZMod 2, bump x y * bump (x + y) z = bump y z * bump x (y + z) := by
  intro h
  have h1 := congrArg Units.val (h (1, 0) (0, 1) (0, 1))
  have e1 : bumpExp (1, 0) (0, 1) = 1 := by decide
  have e2 : bumpExp ((1, 0) + (0, 1)) (0, 1) = 0 := by decide
  have e3 : bumpExp (0, 1) (0, 1) = 0 := by decide
  have e4 : bumpExp (1, 0) ((0, 1) + (0, 1)) = 0 := by decide
  simp only [bump, e1, e2, e3, e4, pow_one, pow_zero, mul_one, Units.val_one,
    Units.val_mk0] at h1
  norm_num at h1

/-- The values of the skew function at `((1, 0), (0, 1))` and `((0, 1), (1, 0))` differ. -/
theorem skew_val_ne : (skew (1, 0) (0, 1) : ℚ) ≠ skew (0, 1) (1, 0) := by
  norm_num [skew, show ZMod.val (1 : ZMod 2) = 1 from rfl]

/-- The two sides of the cocycle condition for the bump differ at `((1, 0), (0, 1), (0, 1))`. -/
theorem bump_val_ne : (bump ((1, 0) + (0, 1)) (0, 1) : ℚ) * bump (1, 0) (0, 1) ≠
    bump (1, 0) ((0, 1) + (0, 1)) * bump (0, 1) (0, 1) := by
  have e1 : bumpExp (1, 0) (0, 1) = 1 := by decide
  have e2 : bumpExp ((1, 0) + (0, 1)) (0, 1) = 0 := by decide
  have e3 : bumpExp (0, 1) (0, 1) = 0 := by decide
  have e4 : bumpExp (1, 0) ((0, 1) + (0, 1)) = 0 := by decide
  simp only [bump, e1, e2, e3, e4, pow_one, pow_zero, mul_one, one_mul, Units.val_one,
    Units.val_mk0]
  norm_num

/-- The exponent of the character `ε`: `ε₁x₁ + ε₂x₂` on representatives. -/
def charExp (ε x : ZMod 2 × ZMod 2) : ℕ := ε.1.val * x.1.val + ε.2.val * x.2.val

/-- The character `x ↦ (-1)^{ε₁x₁ + ε₂x₂}` of `ℤ/2 × ℤ/2` in a commutative ring is additive. -/
theorem neg_one_pow_charExp_add {R : Type*} [CommRing R] (ε x y : ZMod 2 × ZMod 2) :
    ((-1 : Rˣ) ^ charExp ε (x + y)) = (-1) ^ charExp ε x * (-1) ^ charExp ε y := by
  have key : ∀ e₁ e₂ a₁ a₂ b₁ b₂ : ZMod 2,
      (e₁.val * (a₁ + b₁).val + e₂.val * (a₂ + b₂).val) % 2 =
        (e₁.val * a₁.val + e₂.val * a₂.val + (e₁.val * b₁.val + e₂.val * b₂.val)) % 2 := by
    decide
  rw [← pow_add, neg_one_pow_mod_two, charExp, Prod.fst_add, Prod.snd_add, key,
    ← neg_one_pow_mod_two, charExp, charExp]

/-- The character is additive in `ε`: `(-1)^{(ε + ε')·x} = (-1)^{ε·x} (-1)^{ε'·x}`. -/
theorem neg_one_pow_charExp_add_left {R : Type*} [CommRing R] (ε ε' x : ZMod 2 × ZMod 2) :
    ((-1 : Rˣ) ^ charExp (ε + ε') x) = (-1) ^ charExp ε x * (-1) ^ charExp ε' x := by
  have key : ∀ e₁ e₂ f₁ f₂ a₁ a₂ : ZMod 2,
      ((e₁ + f₁).val * a₁.val + (e₂ + f₂).val * a₂.val) % 2 =
        (e₁.val * a₁.val + e₂.val * a₂.val + (f₁.val * a₁.val + f₂.val * a₂.val)) % 2 := by
    decide
  rw [← pow_add, neg_one_pow_mod_two, charExp, Prod.fst_add, Prod.snd_add, key,
    ← neg_one_pow_mod_two, charExp, charExp]

/-- The character is trivial at `0`. -/
theorem charExp_zero_right (ε : ZMod 2 × ZMod 2) : charExp ε 0 = 0 := by
  simp [charExp]

/-- The character `ε` is read off at the generators: `charExp ε (1, 0) = ε₁`,
`charExp ε (0, 1) = ε₂` on representatives. -/
theorem charExp_gens (ε : ZMod 2 × ZMod 2) :
    charExp ε (1, 0) = ε.1.val ∧ charExp ε (0, 1) = ε.2.val := by
  simp [charExp, show ZMod.val (1 : ZMod 2) = 1 from rfl]

/-- A sign `(-1)^{a}` in `ℚ` determines `a ∈ ℤ/2`. -/
theorem neg_one_pow_val_inj (a b : ZMod 2) (h : (-1 : ℚ) ^ a.val = (-1) ^ b.val) : a = b := by
  fin_cases a <;> fin_cases b <;> first | rfl | (norm_num [ZMod.val] at h)

end DualCocycleKlein
