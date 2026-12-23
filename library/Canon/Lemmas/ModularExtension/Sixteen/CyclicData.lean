/-
The fusion data of the cyclic type: cocycle and hexagon equations, unitarity and
non-degeneracy.
-/
import Canon.Lemmas.ModularExtension.Sixteen.GroupData
import Canon.Lemmas.ModularExtension.Sixteen.RootPower

/-!
# The fusion data of the cyclic type

For a complex number `κ` with `κ ^ 4 = -1`, the scalars
`TensorCat.Sixteen.cyclicAssoc` and `TensorCat.Sixteen.cyclicBraid κ` on the cyclic group of
order four satisfy the equations of an abelian 3-cocycle: both are powers of `κ`
(`cyclicAssoc_eq_rootPow`, `cyclicBraid_eq_rootPow`), and the hexagon equations hold for the
exponents modulo eight (`cyclicExp_hexagon`, `cyclicExp_hexagon_inv`), where they are decided;
the 3-cocycle equation is `cyclicAssoc_cocycle`.  The scalars have absolute value one, and the
double braiding is non-degenerate, with the label `2` a fermion centralized only by `0` and
`2`.
-/

namespace TensorCat.Sixteen

open FSymbol

/-- The exponent modulo eight of the associativity scalar of the cyclic type as a power of
`κ`: `4` when `x` is odd and `y + z ≥ 4`, and `0` otherwise. -/
def cyclicAssocExp (x y z : ZMod 4) : ZMod 8 :=
  if Odd x.val ∧ 4 ≤ y.val + z.val then 4 else 0

/-- The exponent modulo eight of the braiding scalar of the cyclic type as a power of `κ`:
the product of the representatives. -/
def cyclicBraidExp (x y : ZMod 4) : ZMod 8 :=
  ((x.val * y.val : ℕ) : ZMod 8)

variable {κ : ℂ}

/-- A complex number with `κ ^ 4 = -1` is an eighth root of unity. -/
theorem pow_eight_of_pow_four (hκ : κ ^ 4 = -1) : κ ^ 8 = 1 := by
  rw [show κ ^ 8 = (κ ^ 4) ^ 2 by ring, hκ]
  norm_num

/-- The associativity scalars of the cyclic type are powers of `κ`. -/
theorem cyclicAssoc_eq_rootPow (hκ : κ ^ 4 = -1) (x y z : ZMod 4) :
    cyclicAssoc x y z = rootPow κ (cyclicAssocExp x y z) := by
  unfold cyclicAssoc cyclicAssocExp
  split_ifs
  · rw [show (4 : ZMod 8) = ((4 : ℕ) : ZMod 8) from rfl,
      rootPow_natCast (pow_eight_of_pow_four hκ), hκ]
  · rw [rootPow_zero]

/-- The braiding scalars of the cyclic type are powers of `κ`. -/
theorem cyclicBraid_eq_rootPow (hκ : κ ^ 4 = -1) (x y : ZMod 4) :
    cyclicBraid κ x y = rootPow κ (cyclicBraidExp x y) := by
  rw [cyclicBraidExp, rootPow_natCast (pow_eight_of_pow_four hκ), cyclicBraid]

/-- The associativity scalars of the cyclic type do not vanish. -/
theorem cyclicAssoc_ne_zero (x y z : ZMod 4) : cyclicAssoc x y z ≠ 0 := by
  unfold cyclicAssoc
  split_ifs <;> norm_num

/-- The associativity scalars of the cyclic type have absolute value one. -/
theorem norm_cyclicAssoc (x y z : ZMod 4) : ‖cyclicAssoc x y z‖ = 1 := by
  unfold cyclicAssoc
  split_ifs <;> simp

/-- The associativity scalars of the cyclic type are normalised. -/
theorem cyclicAssoc_zero_mid (x z : ZMod 4) : cyclicAssoc x 0 z = 1 := by
  have h : ¬(Odd x.val ∧ 4 ≤ (0 : ZMod 4).val + z.val) := by
    rintro ⟨-, h⟩
    have := ZMod.val_lt z
    rw [ZMod.val_zero] at h
    omega
  exact if_neg h

/-- The braiding scalars of the cyclic type have absolute value one. -/
theorem norm_cyclicBraid (hκ : κ ^ 4 = -1) (x y : ZMod 4) : ‖cyclicBraid κ x y‖ = 1 := by
  rw [cyclicBraid, Complex.norm_pow,
    Complex.norm_eq_one_of_pow_eq_one (pow_eight_of_pow_four hκ) (by norm_num), one_pow]

/-- The first hexagon equation for the exponents of the cyclic type. -/
theorem cyclicExp_hexagon (s t u : ZMod 4) :
    cyclicAssocExp s t u + cyclicBraidExp s (t + u) + cyclicAssocExp t u s =
      cyclicBraidExp s t + cyclicAssocExp t s u + cyclicBraidExp s u := by
  revert s t u
  decide +kernel

/-- The second hexagon equation for the exponents of the cyclic type. -/
theorem cyclicExp_hexagon_inv (s t u : ZMod 4) :
    cyclicAssocExp s t u + -cyclicBraidExp (t + u) s + cyclicAssocExp t u s =
      -cyclicBraidExp t s + cyclicAssocExp t s u + -cyclicBraidExp u s := by
  revert s t u
  decide +kernel

/-- The associativity scalars of the cyclic type form a 3-cocycle. -/
theorem cyclicAssoc_cocycle (s t u w : ZMod 4) :
    cyclicAssoc (s + t) u w * cyclicAssoc s t (u + w) =
      cyclicAssoc s t u * cyclicAssoc s (t + u) w * cyclicAssoc t u w := by
  have key : ∀ x y z : ZMod 4, cyclicAssoc x y z =
      rootPow (-1 : ℂ) (if Odd x.val ∧ 4 ≤ y.val + z.val then (1 : ZMod 2) else 0) := by
    intro x y z
    unfold cyclicAssoc
    split_ifs
    · rw [rootPow, ZMod.val_one, pow_one]
    · rw [rootPow_zero]
  have h2 : (-1 : ℂ) ^ 2 = 1 := by norm_num
  simp only [key, ← rootPow_add h2]
  congr 1
  revert s t u w
  decide +kernel

/-- The square of a complex number with `κ ^ 4 = -1` is not `1`. -/
theorem sq_ne_one_of_pow_four (hκ : κ ^ 4 = -1) : κ ^ 2 ≠ 1 := by
  intro h
  rw [show κ ^ 4 = (κ ^ 2) ^ 2 by ring, h] at hκ
  norm_num at hκ

/-- The double braiding of the cyclic type is non-degenerate: every label other than `0` has a
double braiding scalar different from `1` with the label `1`. -/
theorem cyclicBraid_nondegenerate (hκ : κ ^ 4 = -1) (s : ZMod 4) (hs : s ≠ 0) :
    cyclicBraid κ s 1 * cyclicBraid κ 1 s ≠ 1 := by
  have h2 := sq_ne_one_of_pow_four hκ
  unfold cyclicBraid
  rw [← pow_add]
  fin_cases s
  · exact absurd rfl hs
  · exact h2
  · change κ ^ 4 ≠ 1
    rw [hκ]
    norm_num
  · change κ ^ 6 ≠ 1
    intro h
    apply h2
    have h4 : κ ^ 6 = -κ ^ 2 := by rw [show κ ^ 6 = κ ^ 4 * κ ^ 2 by ring, hκ]; ring
    have h5 : κ ^ 2 = -1 := by rw [h4] at h; linear_combination -h
    rw [show κ ^ 4 = (κ ^ 2) ^ 2 by ring, h5] at hκ
    norm_num at hκ

/-- In the cyclic type the label `2` is a fermion: its braiding scalar with itself is `-1`. -/
theorem cyclicBraid_two_two (hκ : κ ^ 4 = -1) : cyclicBraid κ 2 2 = -1 :=
  hκ

/-- In the cyclic type the odd labels have double braiding scalar `-1` with the label `2`. -/
theorem cyclicBraid_fermion (hκ : κ ^ 4 = -1) (s : ZMod 4) (hs : s ≠ 0) (hs' : s ≠ 2) :
    cyclicBraid κ s 2 * cyclicBraid κ 2 s = -1 := by
  unfold cyclicBraid
  rw [← pow_add]
  fin_cases s
  · exact absurd rfl hs
  · exact hκ
  · exact absurd rfl hs'
  · change κ ^ 12 = -1
    rw [show κ ^ 12 = (κ ^ 4) ^ 3 by ring, hκ]
    norm_num

end TensorCat.Sixteen
