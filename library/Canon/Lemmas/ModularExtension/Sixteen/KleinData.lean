/-
The fusion data of the Klein type: cocycle and hexagon equations, unitarity and
non-degeneracy.
-/
import Canon.Lemmas.ModularExtension.Sixteen.GroupData
import Canon.Lemmas.ModularExtension.Sixteen.RootPower

/-!
# The fusion data of the Klein type

For a complex number `κ` with `κ ^ 4 = 1`, the scalars `TensorCat.Sixteen.kleinAssoc κ` and
`TensorCat.Sixteen.kleinBraid κ` on the group `ℤ/2 × ℤ/2` satisfy the equations of an abelian
3-cocycle: both are products of a power of `κ` and a sign (`kleinAssoc_eq_kleinPow`,
`kleinBraid_eq_kleinPow`), and the equations hold for the exponents in `ℤ/4 × ℤ/2`
(`kleinAssocExp_cocycle`, `kleinExp_hexagon`, `kleinExp_hexagon_inv`), where they are decided.
The scalars have absolute value one, and the double braiding is non-degenerate, with the label
`(0, 1)` a fermion centralized only by `0` and `(0, 1)`.
-/

namespace TensorCat.Sixteen

open FSymbol

/-- The product `κ ^ a (-1) ^ b` for a pair of exponents modulo four and modulo two. -/
noncomputable def kleinPow (κ : ℂ) (p : ZMod 4 × ZMod 2) : ℂ :=
  rootPow κ p.1 * rootPow (-1 : ℂ) p.2

/-- The exponents of the associativity scalar of the Klein type: `κ ^ 2` when the first
coordinates of the three labels are `1`. -/
def kleinAssocExp (x y z : ZMod 2 × ZMod 2) : ZMod 4 × ZMod 2 :=
  if x.1 = 1 ∧ y.1 = 1 ∧ z.1 = 1 then (2, 0) else 0

/-- The exponents of the braiding scalar of the Klein type. -/
def kleinBraidExp (x y : ZMod 2 × ZMod 2) : ZMod 4 × ZMod 2 :=
  (if x.1 = 1 ∧ y.1 = 1 then 1 else 0,
    (if x.2 = 1 ∧ y.2 = 1 then 1 else 0) + (if x.1 = 1 ∧ y.2 = 1 then 1 else 0))

variable {κ : ℂ}

/-- The products `κ ^ a (-1) ^ b` at the pair `0` is `1`. -/
theorem kleinPow_zero : kleinPow κ 0 = 1 := by
  rw [kleinPow, Prod.fst_zero, Prod.snd_zero, rootPow_zero, rootPow_zero, mul_one]

/-- The products `κ ^ a (-1) ^ b` are additive in the exponents. -/
theorem kleinPow_add (hκ : κ ^ 4 = 1) (p q : ZMod 4 × ZMod 2) :
    kleinPow κ (p + q) = kleinPow κ p * kleinPow κ q := by
  have h2 : (-1 : ℂ) ^ 2 = 1 := by norm_num
  rw [kleinPow, kleinPow, kleinPow, Prod.fst_add, Prod.snd_add, rootPow_add hκ, rootPow_add h2,
    mul_mul_mul_comm]

/-- The product `κ ^ a (-1) ^ b` at the opposite exponents is the inverse. -/
theorem kleinPow_neg (hκ : κ ^ 4 = 1) (p : ZMod 4 × ZMod 2) :
    kleinPow κ (-p) = (kleinPow κ p)⁻¹ := by
  have h2 : (-1 : ℂ) ^ 2 = 1 := by norm_num
  rw [kleinPow, kleinPow, Prod.fst_neg, Prod.snd_neg, rootPow_neg hκ, rootPow_neg h2, mul_inv]

/-- A complex number with `κ ^ 4 = 1` is not zero. -/
theorem ne_zero_of_pow_four_eq_one (hκ : κ ^ 4 = 1) : κ ≠ 0 := by
  rintro rfl
  norm_num at hκ

/-- The products `κ ^ a (-1) ^ b` do not vanish. -/
theorem kleinPow_ne_zero (hκ : κ ^ 4 = 1) (p : ZMod 4 × ZMod 2) : kleinPow κ p ≠ 0 :=
  mul_ne_zero (rootPow_ne_zero (ne_zero_of_pow_four_eq_one hκ) _)
    (rootPow_ne_zero (by norm_num) _)

/-- The products `κ ^ a (-1) ^ b` have absolute value one. -/
theorem norm_kleinPow (hκ : κ ^ 4 = 1) (p : ZMod 4 × ZMod 2) : ‖kleinPow κ p‖ = 1 := by
  rw [kleinPow, norm_mul,
    norm_rootPow (Complex.norm_eq_one_of_pow_eq_one hκ (by norm_num)),
    norm_rootPow (by simp), one_mul]

/-- The associativity scalars of the Klein type are products of a power of `κ` and a sign. -/
theorem kleinAssoc_eq_kleinPow (hκ : κ ^ 4 = 1) (x y z : ZMod 2 × ZMod 2) :
    kleinAssoc κ x y z = kleinPow κ (kleinAssocExp x y z) := by
  unfold kleinAssoc kleinAssocExp
  split_ifs
  · rw [kleinPow, rootPow_zero, mul_one, show (2 : ZMod 4) = ((2 : ℕ) : ZMod 4) from rfl,
      rootPow_natCast hκ]
  · rw [kleinPow_zero]

/-- The braiding scalars of the Klein type are products of a power of `κ` and a sign. -/
theorem kleinBraid_eq_kleinPow (κ : ℂ) (x y : ZMod 2 × ZMod 2) :
    kleinBraid κ x y = kleinPow κ (kleinBraidExp x y) := by
  have h2 : (-1 : ℂ) ^ 2 = 1 := by norm_num
  have h1 : rootPow κ (1 : ZMod 4) = κ := by
    rw [rootPow, show (1 : ZMod 4).val = 1 from rfl, pow_one]
  have h3 : rootPow (-1 : ℂ) (1 : ZMod 2) = -1 := by
    rw [rootPow, show (1 : ZMod 2).val = 1 from rfl, pow_one]
  change _ = rootPow κ (if x.1 = 1 ∧ y.1 = 1 then 1 else 0) *
    rootPow (-1 : ℂ) ((if x.2 = 1 ∧ y.2 = 1 then 1 else 0) + (if x.1 = 1 ∧ y.2 = 1 then 1 else 0))
  rw [rootPow_add h2, apply_ite (rootPow κ), apply_ite (rootPow (-1 : ℂ)),
    apply_ite (rootPow (-1 : ℂ)), h1, h3, rootPow_zero, rootPow_zero, kleinBraid, mul_assoc]

/-- The associativity scalars of the Klein type do not vanish. -/
theorem kleinAssoc_ne_zero (hκ : κ ^ 4 = 1) (x y z : ZMod 2 × ZMod 2) : kleinAssoc κ x y z ≠ 0 := by
  rw [kleinAssoc_eq_kleinPow hκ]
  exact kleinPow_ne_zero hκ _

/-- The associativity scalars of the Klein type have absolute value one. -/
theorem norm_kleinAssoc (hκ : κ ^ 4 = 1) (x y z : ZMod 2 × ZMod 2) : ‖kleinAssoc κ x y z‖ = 1 := by
  rw [kleinAssoc_eq_kleinPow hκ]
  exact norm_kleinPow hκ _

/-- The associativity scalars of the Klein type are normalised. -/
theorem kleinAssoc_zero_mid (x z : ZMod 2 × ZMod 2) : kleinAssoc κ x 0 z = 1 :=
  if_neg fun h => absurd h.2.1 (by decide)

/-- The braiding scalars of the Klein type have absolute value one. -/
theorem norm_kleinBraid (hκ : κ ^ 4 = 1) (x y : ZMod 2 × ZMod 2) : ‖kleinBraid κ x y‖ = 1 := by
  rw [kleinBraid_eq_kleinPow κ]
  exact norm_kleinPow hκ _

/-- The 3-cocycle equation for the exponents of the Klein type. -/
theorem kleinAssocExp_cocycle (s t u w : ZMod 2 × ZMod 2) :
    kleinAssocExp (s + t) u w + kleinAssocExp s t (u + w) =
      kleinAssocExp s t u + kleinAssocExp s (t + u) w + kleinAssocExp t u w := by
  revert s t u w
  decide +kernel

/-- The first hexagon equation for the exponents of the Klein type. -/
theorem kleinExp_hexagon (s t u : ZMod 2 × ZMod 2) :
    kleinAssocExp s t u + kleinBraidExp s (t + u) + kleinAssocExp t u s =
      kleinBraidExp s t + kleinAssocExp t s u + kleinBraidExp s u := by
  revert s t u
  decide +kernel

/-- The second hexagon equation for the exponents of the Klein type. -/
theorem kleinExp_hexagon_inv (s t u : ZMod 2 × ZMod 2) :
    kleinAssocExp s t u + -kleinBraidExp (t + u) s + kleinAssocExp t u s =
      -kleinBraidExp t s + kleinAssocExp t s u + -kleinBraidExp u s := by
  revert s t u
  decide +kernel

/-- The associativity scalars of the Klein type form a 3-cocycle. -/
theorem kleinAssoc_cocycle (hκ : κ ^ 4 = 1) (s t u w : ZMod 2 × ZMod 2) :
    kleinAssoc κ (s + t) u w * kleinAssoc κ s t (u + w) =
      kleinAssoc κ s t u * kleinAssoc κ s (t + u) w * kleinAssoc κ t u w := by
  simp only [kleinAssoc_eq_kleinPow hκ, ← kleinPow_add hκ]
  rw [kleinAssocExp_cocycle]

/-- The product `κ ^ 0 (-1) ^ 1` is `-1`. -/
theorem kleinPow_zero_one : kleinPow κ (0, 1) = -1 := by
  change rootPow κ 0 * rootPow (-1 : ℂ) (1 : ZMod 2) = -1
  rw [rootPow_zero, rootPow, show (1 : ZMod 2).val = 1 from rfl, pow_one, one_mul]

/-- In the Klein type the label `(0, 1)` is a fermion: its braiding scalar with itself is
`-1`. -/
theorem kleinBraid_fermion_self : kleinBraid κ (0, 1) (0, 1) = -1 := by
  rw [kleinBraid_eq_kleinPow, show kleinBraidExp (0, 1) (0, 1) = (0, 1) by decide +kernel,
    kleinPow_zero_one]

/-- In the Klein type the labels with first coordinate `1` have double braiding scalar `-1`
with the label `(0, 1)`. -/
theorem kleinBraid_fermion (hκ : κ ^ 4 = 1) (s : ZMod 2 × ZMod 2) (hs : s ≠ 0)
    (hs' : s ≠ (0, 1)) : kleinBraid κ s (0, 1) * kleinBraid κ (0, 1) s = -1 := by
  have key : ∀ s : ZMod 2 × ZMod 2, s ≠ 0 → s ≠ (0, 1) →
      kleinBraidExp s (0, 1) + kleinBraidExp (0, 1) s = (0, 1) := by decide +kernel
  rw [kleinBraid_eq_kleinPow, kleinBraid_eq_kleinPow, ← kleinPow_add hκ, key s hs hs',
    kleinPow_zero_one]

/-- The double braiding of the Klein type is non-degenerate: every label other than `0` has
double braiding scalar `-1` with `(0, 1)` or with `(1, 0)`. -/
theorem kleinBraid_nondegenerate (hκ : κ ^ 4 = 1) (s : ZMod 2 × ZMod 2) (hs : s ≠ 0) :
    ∃ t, kleinBraid κ s t * kleinBraid κ t s ≠ 1 := by
  by_cases hs' : s = (0, 1)
  · subst hs'
    refine ⟨(1, 0), ?_⟩
    rw [kleinBraid_eq_kleinPow, kleinBraid_eq_kleinPow, ← kleinPow_add hκ,
      show kleinBraidExp (0, 1) (1, 0) + kleinBraidExp (1, 0) (0, 1) = (0, 1) by decide +kernel,
      kleinPow_zero_one]
    norm_num
  · refine ⟨(0, 1), ?_⟩
    rw [kleinBraid_fermion hκ s hs hs']
    norm_num

end TensorCat.Sixteen
