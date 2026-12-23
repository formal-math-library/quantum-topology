/-
First values of the root vectors of a word.
-/
import Canon.QuantumGroup.RootVector
import Canon.Lemmas.QuantumGroup.DividedPower

/-!
# First values of root vectors

The root vector of the first letter of a word is the generator of that letter, and the root
vector of the second letter is the value of the braid operator of the first letter on the
generator of the second.  This file computes these values when the two letters are equal, when
their Cartan integer is `0` and when it is `-1`.
-/

namespace QuantumGroup

variable {I : Type*} [DecidableEq I] {k : Type*} [CommRing k] {B : Type*} [Ring B] [Algebra k B]
variable (v : kˣ) (C : CartanDatum I) (e f g ginv : I → B)

/-- The root vector `E_γ` of the first letter `i` of a word is `e i`. -/
theorem rootVectorE_cons_zero (i : I) (w : List I) :
    rootVectorE v C e f g ginv (i :: w) ⟨0, Nat.succ_pos _⟩ = e i := by
  simp [rootVectorE]

/-- The root vector `F_γ` of the first letter `i` of a word is `f i`. -/
theorem rootVectorF_cons_zero (i : I) (w : List I) :
    rootVectorF v C e f g ginv (i :: w) ⟨0, Nat.succ_pos _⟩ = f i := by
  simp [rootVectorF]

/-- The second root vector `E_γ` of the word `[i, i]` is the image `-F_i K_i` of `T_i (E_i)`. -/
theorem rootVectorE_pair_self (i : I) :
    rootVectorE v C e f g ginv [i, i] (1 : Fin 2) = -(f i * g i) := by
  simp [rootVectorE, braidSubst]

/-- The second root vector `F_γ` of the word `[i, i]` is the image `-K_i⁻¹ E_i` of
`T_i (F_i)`. -/
theorem rootVectorF_pair_self (i : I) :
    rootVectorF v C e f g ginv [i, i] (1 : Fin 2) = -(ginv i * e i) := by
  simp [rootVectorF, braidSubst]

variable {C}

/-- When `a i j = 0` the second root vector `E_γ` of the word `[i, j]` is `e j`. -/
theorem rootVectorE_pair_of_cartan_eq_zero {i j : I} (hij : j ≠ i) (h : C.cartan i j = 0) :
    rootVectorE v C e f g ginv [i, j] (1 : Fin 2) = e j := by
  simp [rootVectorE, braidSubst, hij, h, dividedPower_zero]

/-- When `a i j = 0` the second root vector `F_γ` of the word `[i, j]` is `f j`. -/
theorem rootVectorF_pair_of_cartan_eq_zero {i j : I} (hij : j ≠ i) (h : C.cartan i j = 0) :
    rootVectorF v C e f g ginv [i, j] (1 : Fin 2) = f j := by
  simp [rootVectorF, braidSubst, hij, h, dividedPower_zero]

/-- When `a i j = -1` the second root vector `E_γ` of the word `[i, j]` is
`E_i E_j - v_i⁻¹ E_j E_i`. -/
theorem rootVectorE_pair_of_cartan_eq_neg_one {i j : I} (hij : j ≠ i)
    (h : C.cartan i j = -1) :
    rootVectorE v C e f g ginv [i, j] (1 : Fin 2) =
      e i * e j - (((v ^ C.d i)⁻¹ : kˣ) : k) • (e j * e i) := by
  rw [sub_eq_add_neg]
  simp [rootVectorE, braidSubst, hij, h, Finset.sum_range_succ, dividedPower_zero,
    dividedPower_one]

/-- When `a i j = -1` the second root vector `F_γ` of the word `[i, j]` is
`F_j F_i - v_i F_i F_j`. -/
theorem rootVectorF_pair_of_cartan_eq_neg_one {i j : I} (hij : j ≠ i)
    (h : C.cartan i j = -1) :
    rootVectorF v C e f g ginv [i, j] (1 : Fin 2) =
      f j * f i - ((v ^ C.d i : kˣ) : k) • (f i * f j) := by
  rw [sub_eq_add_neg]
  simp [rootVectorF, braidSubst, hij, h, Finset.sum_range_succ, dividedPower_zero,
    dividedPower_one]

end QuantumGroup
