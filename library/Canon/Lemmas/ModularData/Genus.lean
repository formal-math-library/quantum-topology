import Canon.Lemmas.ModularData.SMatrix

/-!
# The unit multiplicity in powers of the handle class

We keep the data of `Canon.Lemmas.ModularData.SMatrix`: structure constants
`N : I → I → I → ℕ`, a duality `dual`, a unit label `one`, a matrix `S` and a function `d`.
A function `m : I → ℕ` is thought of as the class `∑ x, m x • x` of an object.  The classes
multiply by `classMul N`, and `handleClass N dual` is the class of `∑ i, i * dual i`.

For an invertible `S` satisfying formula (8.49) of Etingof–Gelaki–Nikshych–Ostrik we compute the
multiplicity of the unit label in the `g`-th power of the handle class:
it is `∑ j, (D / d j) ^ (2 * g - 2)` whenever `D ^ 2 = ∑ x, d x ^ 2`
(`classPow_handleClass_apply_one`).  This is the numerical content of the genus `g` Verlinde
formula.  Associativity of `classMul` is not used: the functions `x ↦ S j x / d j` are
multiplicative for `N`, so their linear extensions `charEval S d j` turn `classMul` into the
product of `k`.
-/

namespace ModularData

open Finset Matrix

variable {I k : Type*} [Fintype I] [DecidableEq I] [Field k]
variable {N : I → I → I → ℕ} {dual : I → I} {one : I} {S : Matrix I I k} {d : I → k}

/-- The product of two multiplicity functions for the structure constants `N`: the multiplicity
of `z` in `(∑ x, m x • x) * (∑ y, m' y • y)`. -/
def classMul (N : I → I → I → ℕ) (m m' : I → ℕ) : I → ℕ :=
  fun z => ∑ x, ∑ y, m x * m' y * N x y z

/-- The multiplicity function of `∑ i, i * dual i`. -/
def handleClass (N : I → I → I → ℕ) (dual : I → I) : I → ℕ :=
  fun z => ∑ i, N i (dual i) z

/-- The multiplicity function of a power, bracketed to the left:
`classPow N one h 0` is the class of the unit label and
`classPow N one h (g + 1) = classMul N (classPow N one h g) h`. -/
def classPow (N : I → I → I → ℕ) (one : I) (h : I → ℕ) : ℕ → I → ℕ
  | 0 => Pi.single one 1
  | g + 1 => classMul N (classPow N one h g) h

/-- The multiplicity function of a power, bracketed to the right:
`classPowLeft N one h 0` is the class of the unit label and
`classPowLeft N one h (g + 1) = classMul N h (classPowLeft N one h g)`. -/
def classPowLeft (N : I → I → I → ℕ) (one : I) (h : I → ℕ) : ℕ → I → ℕ
  | 0 => Pi.single one 1
  | g + 1 => classMul N h (classPowLeft N one h g)

omit [DecidableEq I] in
/-- The value at the class `m` of the linear extension of `x ↦ S j x / d j`. -/
def charEval (S : Matrix I I k) (d : I → k) (j : I) (m : I → ℕ) : k :=
  ∑ x, (m x : k) * (S j x / d j)

omit [DecidableEq I] in
/-- The linear extension of `x ↦ S j x / d j` is multiplicative for `classMul`. -/
theorem charEval_classMul
    (hS : ∀ x y z, S x y * S x z = d x * ∑ w, (N y z w : k) * S x w)
    (hd : ∀ x, d x ≠ 0) (j : I) (m m' : I → ℕ) :
    charEval S d j (classMul N m m') = charEval S d j m * charEval S d j m' := by
  unfold charEval classMul
  rw [Finset.sum_mul_sum]
  simp only [Nat.cast_sum, Nat.cast_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun y _ => ?_
  have h := div_mul_div_eq_sum hS hd j x y
  calc ∑ z, (m x : k) * (m' y : k) * (N x y z : k) * (S j z / d j)
      = (m x : k) * (m' y : k) * ∑ z, (N x y z : k) * (S j z / d j) := by
        rw [mul_sum]
        exact sum_congr rfl fun z _ => by ring
    _ = (m x : k) * (S j x / d j) * ((m' y : k) * (S j y / d j)) := by
        rw [← h]
        ring

/-- The linear extension of `x ↦ S j x / d j` takes the value `1` at the class of the unit. -/
theorem charEval_single_one (hone : ∀ x, S x one = d x) (hd : ∀ x, d x ≠ 0) (j : I) :
    charEval S d j (Pi.single one 1) = 1 := by
  unfold charEval
  rw [Finset.sum_eq_single one]
  · rw [Pi.single_eq_same, Nat.cast_one, one_mul, hone, div_self (hd j)]
  · intro x _ hx
    rw [Pi.single_eq_of_ne hx, Nat.cast_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ one) h

/-- For invertible `S`, the linear extension of `x ↦ S j x / d j` takes the value
`(∑ x, d x ^ 2) / d j ^ 2` at the handle class. -/
theorem charEval_handleClass (hdet : IsUnit S.det)
    (hdual : Function.Involutive dual)
    (hN1 : ∀ y, N y (dual y) one = 1)
    (hfrob : ∀ x y z, N x y z = N z (dual y) x)
    (hcomm : ∀ x y z, N x y z = N y x z)
    (hS : ∀ x y z, S x y * S x z = d x * ∑ w, (N y z w : k) * S x w)
    (hsymm : ∀ x y, S x y = S y x) (hone : ∀ x, S x one = d x)
    (hSdual : ∀ x y, S (dual x) (dual y) = S x y)
    (hd : ∀ x, d x ≠ 0) (hddual : ∀ x, d (dual x) = d x) (hd1 : d one = 1) (j : I) :
    charEval S d j (handleClass N dual) = (∑ x, d x ^ 2) / d j ^ 2 := by
  have hSS := S_mul_S_apply hdet hdual hN1 hfrob hcomm hS hsymm hone hSdual hd hddual hd1
    j (dual j)
  rw [Matrix.mul_apply, if_pos (hdual j).symm] at hSS
  unfold charEval handleClass
  calc ∑ z, ((∑ i, N i (dual i) z : ℕ) : k) * (S j z / d j)
      = ∑ i, ∑ z, (N i (dual i) z : k) * (S j z / d j) := by
        simp only [Nat.cast_sum, Finset.sum_mul]
        exact Finset.sum_comm
    _ = ∑ i, S j i / d j * (S j (dual i) / d j) := by
        refine sum_congr rfl fun i _ => ?_
        rw [div_mul_div_eq_sum hS hd j i (dual i)]
    _ = (∑ i, S j i * S i (dual j)) / d j ^ 2 := by
        rw [Finset.sum_div]
        refine sum_congr rfl fun i _ => ?_
        have h1 : S j (dual i) = S i (dual j) := by
          rw [hsymm j (dual i), ← hSdual i (dual j), hdual j]
        rw [h1, div_mul_div_comm, sq]
    _ = (∑ x, d x ^ 2) / d j ^ 2 := by rw [hSS]

/-- For invertible `S`, the multiplicity of the unit label in a class `m` is recovered from the
values at `m` of the linear extensions of the functions `x ↦ S j x / d j`. -/
theorem sum_dim_sq_mul_charEval (hdet : IsUnit S.det)
    (hdual : Function.Involutive dual)
    (hfrob : ∀ x y z, N x y z = N z (dual y) x)
    (hcomm : ∀ x y z, N x y z = N y x z)
    (hS : ∀ x y z, S x y * S x z = d x * ∑ w, (N y z w : k) * S x w)
    (hsymm : ∀ x y, S x y = S y x) (hone : ∀ x, S x one = d x)
    (hd : ∀ x, d x ≠ 0) (hddual : ∀ x, d (dual x) = d x) (hd1 : d one = 1) (m : I → ℕ) :
    ∑ j, d j ^ 2 * charEval S d j m = (∑ x, d x ^ 2) * (m one : k) := by
  unfold charEval
  calc ∑ j, d j ^ 2 * ∑ x, (m x : k) * (S j x / d j)
      = ∑ x, (m x : k) * ∑ j, d j * S j x := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine sum_congr rfl fun x _ => sum_congr rfl fun j _ => ?_
        have hj := hd j
        field_simp
    _ = ∑ x, (m x : k) * if x = one then ∑ y, d y ^ 2 else 0 := by
        refine sum_congr rfl fun x _ => ?_
        rw [sum_dim_mul_S hdet hdual hfrob hcomm hS hsymm hone hd hddual hd1 x]
    _ = (∑ x, d x ^ 2) * (m one : k) := by
        simp [mul_comm]

/-- For invertible `S`: if the linear extensions of the functions `x ↦ S j x / d j` take at the
class `m` the values `((∑ x, d x ^ 2) / d j ^ 2) ^ g`, then the multiplicity of the unit label in
`m` is `∑ j, ((∑ x, d x ^ 2) / d j ^ 2) ^ (g - 1)`. -/
theorem natCast_apply_one_of_charEval (hdet : IsUnit S.det)
    (hdual : Function.Involutive dual)
    (hN1 : ∀ y, N y (dual y) one = 1)
    (hfrob : ∀ x y z, N x y z = N z (dual y) x)
    (hcomm : ∀ x y z, N x y z = N y x z)
    (hS : ∀ x y z, S x y * S x z = d x * ∑ w, (N y z w : k) * S x w)
    (hsymm : ∀ x y, S x y = S y x) (hone : ∀ x, S x one = d x)
    (hSdual : ∀ x y, S (dual x) (dual y) = S x y)
    (hd : ∀ x, d x ≠ 0) (hddual : ∀ x, d (dual x) = d x) (hd1 : d one = 1)
    (g : ℕ) (m : I → ℕ)
    (hm : ∀ j, charEval S d j m = ((∑ x, d x ^ 2) / d j ^ 2) ^ g) :
    (m one : k) = ∑ j, ((∑ x, d x ^ 2) / d j ^ 2) ^ ((g : ℤ) - 1) := by
  have hD := sum_dim_sq_ne_zero hdet hdual hN1 hfrob hcomm hS hsymm hone hSdual hd hddual hd1
  have h := sum_dim_sq_mul_charEval hdet hdual hfrob hcomm hS hsymm hone hd hddual hd1 m
  rw [← mul_right_inj' hD, ← h, Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have hj : d j ^ 2 ≠ 0 := pow_ne_zero 2 (hd j)
  rw [hm j, zpow_sub_one₀ (div_ne_zero hD hj), zpow_natCast, inv_div]
  field_simp

/-- The same multiplicity in terms of a square root `D` of `∑ x, d x ^ 2`. -/
theorem natCast_apply_one_of_charEval_of_sq (hdet : IsUnit S.det)
    (hdual : Function.Involutive dual)
    (hN1 : ∀ y, N y (dual y) one = 1)
    (hfrob : ∀ x y z, N x y z = N z (dual y) x)
    (hcomm : ∀ x y z, N x y z = N y x z)
    (hS : ∀ x y z, S x y * S x z = d x * ∑ w, (N y z w : k) * S x w)
    (hsymm : ∀ x y, S x y = S y x) (hone : ∀ x, S x one = d x)
    (hSdual : ∀ x y, S (dual x) (dual y) = S x y)
    (hd : ∀ x, d x ≠ 0) (hddual : ∀ x, d (dual x) = d x) (hd1 : d one = 1)
    {D : k} (hD : D ^ 2 = ∑ x, d x ^ 2) (g : ℕ) (m : I → ℕ)
    (hm : ∀ j, charEval S d j m = ((∑ x, d x ^ 2) / d j ^ 2) ^ g) :
    (m one : k) = ∑ j, (D / d j) ^ (2 * (g : ℤ) - 2) := by
  rw [natCast_apply_one_of_charEval hdet hdual hN1 hfrob hcomm hS hsymm hone hSdual hd hddual hd1
    g m hm]
  refine sum_congr rfl fun j _ => ?_
  rw [← hD, ← div_pow, ← zpow_natCast (D / d j) 2, ← zpow_mul]
  congr 1
  push_cast
  ring

omit [Fintype I] [DecidableEq I] in
/-- The exponent `2 * g - 2` of `D / d j` is the exponent `2 - 2 * g` of the entry `d j / D` of
the unit row of the normalised matrix `D⁻¹ • S`. -/
theorem div_zpow_eq_div_zpow (D : k) (j : I) (g : ℕ) :
    (D / d j) ^ (2 * (g : ℤ) - 2) = (d j / D) ^ (2 - 2 * (g : ℤ)) := by
  rw [← neg_sub (2 * (g : ℤ)) 2, zpow_neg, ← inv_zpow, inv_div]

/-- The values of the linear extensions of `x ↦ S j x / d j` at the powers of the handle
class. -/
theorem charEval_classPow_handleClass (hdet : IsUnit S.det)
    (hdual : Function.Involutive dual)
    (hN1 : ∀ y, N y (dual y) one = 1)
    (hfrob : ∀ x y z, N x y z = N z (dual y) x)
    (hcomm : ∀ x y z, N x y z = N y x z)
    (hS : ∀ x y z, S x y * S x z = d x * ∑ w, (N y z w : k) * S x w)
    (hsymm : ∀ x y, S x y = S y x) (hone : ∀ x, S x one = d x)
    (hSdual : ∀ x y, S (dual x) (dual y) = S x y)
    (hd : ∀ x, d x ≠ 0) (hddual : ∀ x, d (dual x) = d x) (hd1 : d one = 1) (j : I) (g : ℕ) :
    charEval S d j (classPow N one (handleClass N dual) g) = ((∑ x, d x ^ 2) / d j ^ 2) ^ g := by
  induction g with
  | zero => rw [pow_zero]; exact charEval_single_one hone hd j
  | succ g ih =>
    rw [classPow, charEval_classMul hS hd, ih,
      charEval_handleClass hdet hdual hN1 hfrob hcomm hS hsymm hone hSdual hd hddual hd1]
    exact (pow_succ _ g).symm

/-- The values of the linear extensions of `x ↦ S j x / d j` at the powers of the handle
class, bracketed to the right. -/
theorem charEval_classPowLeft_handleClass (hdet : IsUnit S.det)
    (hdual : Function.Involutive dual)
    (hN1 : ∀ y, N y (dual y) one = 1)
    (hfrob : ∀ x y z, N x y z = N z (dual y) x)
    (hcomm : ∀ x y z, N x y z = N y x z)
    (hS : ∀ x y z, S x y * S x z = d x * ∑ w, (N y z w : k) * S x w)
    (hsymm : ∀ x y, S x y = S y x) (hone : ∀ x, S x one = d x)
    (hSdual : ∀ x y, S (dual x) (dual y) = S x y)
    (hd : ∀ x, d x ≠ 0) (hddual : ∀ x, d (dual x) = d x) (hd1 : d one = 1) (j : I) (g : ℕ) :
    charEval S d j (classPowLeft N one (handleClass N dual) g)
      = ((∑ x, d x ^ 2) / d j ^ 2) ^ g := by
  induction g with
  | zero => rw [pow_zero]; exact charEval_single_one hone hd j
  | succ g ih =>
    rw [classPowLeft, charEval_classMul hS hd, ih,
      charEval_handleClass hdet hdual hN1 hfrob hcomm hS hsymm hone hSdual hd hddual hd1]
    exact (pow_succ' _ g).symm

/-- The numerical genus `g` Verlinde formula: for invertible `S` and `D ^ 2 = ∑ x, d x ^ 2`, the
multiplicity of the unit label in the `g`-th power of the handle class is
`∑ j, (D / d j) ^ (2 * g - 2)`. -/
theorem classPow_handleClass_apply_one (hdet : IsUnit S.det)
    (hdual : Function.Involutive dual)
    (hN1 : ∀ y, N y (dual y) one = 1)
    (hfrob : ∀ x y z, N x y z = N z (dual y) x)
    (hcomm : ∀ x y z, N x y z = N y x z)
    (hS : ∀ x y z, S x y * S x z = d x * ∑ w, (N y z w : k) * S x w)
    (hsymm : ∀ x y, S x y = S y x) (hone : ∀ x, S x one = d x)
    (hSdual : ∀ x y, S (dual x) (dual y) = S x y)
    (hd : ∀ x, d x ≠ 0) (hddual : ∀ x, d (dual x) = d x) (hd1 : d one = 1)
    {D : k} (hD : D ^ 2 = ∑ x, d x ^ 2) (g : ℕ) :
    (classPow N one (handleClass N dual) g one : k) = ∑ j, (D / d j) ^ (2 * (g : ℤ) - 2) :=
  natCast_apply_one_of_charEval_of_sq hdet hdual hN1 hfrob hcomm hS hsymm hone hSdual hd hddual
    hd1 hD g _ fun j =>
      charEval_classPow_handleClass hdet hdual hN1 hfrob hcomm hS hsymm hone hSdual hd hddual hd1
        j g

/-- The numerical genus `g` Verlinde formula for powers bracketed to the right. -/
theorem classPowLeft_handleClass_apply_one (hdet : IsUnit S.det)
    (hdual : Function.Involutive dual)
    (hN1 : ∀ y, N y (dual y) one = 1)
    (hfrob : ∀ x y z, N x y z = N z (dual y) x)
    (hcomm : ∀ x y z, N x y z = N y x z)
    (hS : ∀ x y z, S x y * S x z = d x * ∑ w, (N y z w : k) * S x w)
    (hsymm : ∀ x y, S x y = S y x) (hone : ∀ x, S x one = d x)
    (hSdual : ∀ x y, S (dual x) (dual y) = S x y)
    (hd : ∀ x, d x ≠ 0) (hddual : ∀ x, d (dual x) = d x) (hd1 : d one = 1)
    {D : k} (hD : D ^ 2 = ∑ x, d x ^ 2) (g : ℕ) :
    (classPowLeft N one (handleClass N dual) g one : k) = ∑ j, (D / d j) ^ (2 * (g : ℤ) - 2) :=
  natCast_apply_one_of_charEval_of_sq hdet hdual hN1 hfrob hcomm hS hsymm hone hSdual hd hddual
    hd1 hD g _ fun j =>
      charEval_classPowLeft_handleClass hdet hdual hN1 hfrob hcomm hS hsymm hone hSdual hd hddual
        hd1 j g

end ModularData
