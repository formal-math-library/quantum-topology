/-
Orthogonal coordinates for the Cartan datum of type `B_n`.
-/
import Canon.Lemmas.RootSystem.FiniteTypeExamples
import Canon.Lemmas.RootSystem.FiniteType
import Canon.Lemmas.RootSystem.RootNormTable

/-!
# Orthogonal coordinates in type `B_n`

The root lattice of `so(2n + 1)` is `ℤ ^ n` in the basis `ε`, the simple roots being
`ε_i - ε_(i+1)` and `ε_(n-1)`.  Twice the coordinates of a weight in this basis are integers.

* `CartanDatum.FiniteTypes.epsCoord`: the coordinates of an element of the root lattice.
* `CartanDatum.FiniteTypes.epsRoot`: the element with given coordinates; the two are inverse
  (`epsCoord_epsRoot`, `epsRoot_epsCoord`).
* `CartanDatum.FiniteTypes.weightCoord`: twice the coordinates of a weight, `L_a`; so
  `L_a - L_(a+1) = 2 x_a` and the last one is the last coordinate of `x`.
* `CartanDatum.FiniteTypes.form_typeB`: `(β, x) = ∑ a, ε_a(β) L_a(x)`, with short roots of
  square length `2`.
* `CartanDatum.FiniteTypes.rootNorm_typeB`: `(β, β) = 2 ∑ a, ε_a(β) ^ 2`.
* `CartanDatum.FiniteTypes.eq_typeB_of_cartan_eq_C`: a datum on Mathlib's `CartanMatrix.C` with
  last symmetrizer `1` is `typeB`.
-/

namespace QuantumGroup

namespace CartanDatum

namespace FiniteTypes

variable {n : ℕ}

/-- The coordinate `a` in the basis `ε` of an element of the root lattice of type `B_n`. -/
def epsCoord (β : Fin n → ℤ) (a : Fin n) : ℤ :=
  ∑ i, coordB n a i * β i

/-- The element of the root lattice of type `B_n` with given coordinates in the basis `ε`: its
coefficients are the partial sums of the coordinates. -/
def epsRoot (v : Fin n → ℤ) (i : Fin n) : ℤ :=
  ∑ a, if a ≤ i then v a else 0

/-- Twice the coordinate `a` in the basis `ε` of a weight of type `B_n`:
`2 (x_a + ⋯ + x_(n-2)) + x_(n-1)`. -/
def weightCoord (x : Fin n → ℤ) (a : Fin n) : ℤ :=
  ∑ i, if a ≤ i then ((typeB n).d i : ℤ) * x i else 0

/-- The last symmetrizer of type `B_n` is `1`, the others are `2`. -/
theorem d_typeB (i : Fin n) : (typeB n).d i = if i.val + 1 = n then 1 else 2 :=
  rfl

/-- The simple roots from the index `a` on add up to the vector `ε_a`. -/
theorem sum_ite_le_coordB (a b : Fin n) :
    ∑ i : Fin n, (if a ≤ i then coordB n b i else 0) = if a = b then 1 else 0 := by
  have h : ∀ i : Fin n, (if a ≤ i then coordB n b i else 0) =
      (if i = b then (if a ≤ b then 1 else 0) else 0) -
        if i.val + 1 = b.val then (if a < b then 1 else 0) else 0 := by
    intro i
    simp only [coordB, stdVec, Fin.ext_iff, Fin.le_def, Fin.lt_def]
    split_ifs <;> omega
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    if_pos (Finset.mem_univ _)]
  rcases Nat.eq_zero_or_pos b.val with hb | hb
  · rw [Finset.sum_eq_zero fun i _ => if_neg (by omega)]
    simp only [Fin.ext_iff, Fin.le_def]
    split_ifs <;> omega
  · rw [Finset.sum_eq_single (⟨b.val - 1, by omega⟩ : Fin n)
      (fun i _ hi => if_neg fun h => hi (Fin.ext (show i.val = b.val - 1 by omega))) (by simp),
      if_pos (show b.val - 1 + 1 = b.val by omega)]
    simp only [Fin.ext_iff, Fin.le_def, Fin.lt_def]
    split_ifs <;> omega

/-- The vectors `ε` up to the index `i` pair with the simple root `α_j` to `1` for `j = i` and to
`0` otherwise. -/
theorem sum_coordB_ite_le (i j : Fin n) :
    ∑ a : Fin n, (if a ≤ i then coordB n a j else 0) = if j = i then 1 else 0 := by
  have h : ∀ a : Fin n, (if a ≤ i then coordB n a j else 0) =
      (if a = j then (if j ≤ i then 1 else 0) else 0) -
        if a.val = j.val + 1 then (if j.val + 1 ≤ i.val then 1 else 0) else 0 := by
    intro a
    simp only [coordB, stdVec, Fin.ext_iff, Fin.le_def]
    split_ifs <;> omega
  rw [Finset.sum_congr rfl fun a _ => h a, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    if_pos (Finset.mem_univ _)]
  by_cases hj : j.val + 1 < n
  · rw [Finset.sum_eq_single (⟨j.val + 1, hj⟩ : Fin n)
      (fun a _ ha => if_neg fun h => ha (Fin.ext h)) (by simp), if_pos rfl]
    simp only [Fin.ext_iff, Fin.le_def]
    split_ifs <;> omega
  · rw [Finset.sum_eq_zero fun a _ => if_neg (by omega)]
    have := i.2
    simp only [Fin.ext_iff, Fin.le_def]
    split_ifs <;> omega

/-- The coordinates of the element with coordinates `v` are `v`. -/
theorem epsCoord_epsRoot (v : Fin n → ℤ) : epsCoord (epsRoot v) = v := by
  funext b
  simp only [epsCoord, epsRoot, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  calc ∑ a, ∑ i, (if a ≤ i then coordB n b i * v a else 0)
      = ∑ a, (∑ i, if a ≤ i then coordB n b i else 0) * v a := by
        simp only [Finset.sum_mul, ite_mul, zero_mul]
    _ = v b := by simp [sum_ite_le_coordB]

/-- The element with the coordinates of `β` is `β`. -/
theorem epsRoot_epsCoord (β : Fin n → ℤ) : epsRoot (epsCoord β) = β := by
  funext i
  simp only [epsCoord, epsRoot, ← Finset.sum_filter]
  rw [Finset.sum_comm]
  calc ∑ j, ∑ a ∈ Finset.univ.filter (· ≤ i), coordB n a j * β j
      = ∑ j, (∑ a, if a ≤ i then coordB n a j else 0) * β j := by
        simp only [← Finset.sum_filter, Finset.sum_mul]
    _ = β i := by simp [sum_coordB_ite_le]

/-- An element of the root lattice of type `B_n` is determined by its coordinates. -/
theorem epsCoord_injective : Function.Injective (epsCoord (n := n)) :=
  Function.LeftInverse.injective epsRoot_epsCoord

/-- `(β, x) = ∑ a, ε_a(β) L_a(x)` in type `B_n`. -/
theorem form_typeB (β x : Fin n → ℤ) :
    (typeB n).form β x = ∑ a, epsCoord β a * weightCoord x a := by
  simp only [form, epsCoord, weightCoord, Finset.mul_sum, Finset.sum_mul, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : ∀ a, (if a ≤ i then ∑ j, coordB n a j * β j * (((typeB n).d i : ℤ) * x i) else 0) =
      ∑ j, (if a ≤ i then coordB n a j else 0) * (β j * (((typeB n).d i : ℤ) * x i)) :=
    fun a => by
      split_ifs
      · exact Finset.sum_congr rfl fun j _ => by ring
      · simp
  rw [Finset.sum_congr rfl fun a _ => h a, Finset.sum_comm]
  simp only [← Finset.sum_mul, sum_coordB_ite_le]
  simp

/-- Twice the coordinates of the weight of an element of the root lattice. -/
theorem weightCoord_toWeight (β : Fin n → ℤ) (a : Fin n) :
    weightCoord ((typeB n).toWeight β) a = 2 * epsCoord β a := by
  have hpair : ∀ i j, ((typeB n).d i : ℤ) * (typeB n).cartan i j =
      2 * ∑ b, coordB n b i * coordB n b j := coordB_form n
  simp only [weightCoord, toWeight_apply, Finset.mul_sum, epsCoord]
  have h : ∀ i, (if a ≤ i then ∑ j, ((typeB n).d i : ℤ) * (β j * (typeB n).cartan i j) else 0) =
      ∑ j, ∑ b, (if a ≤ i then coordB n b i else 0) * (2 * (coordB n b j * β j)) := by
    intro i
    have hj : ∀ j, ((typeB n).d i : ℤ) * (β j * (typeB n).cartan i j) =
        ∑ b, coordB n b i * (2 * (coordB n b j * β j)) := fun j => by
      rw [mul_left_comm, hpair, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    split_ifs
    · exact Finset.sum_congr rfl fun j _ => hj j
    · simp
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, sum_ite_le_coordB]
  simp

/-- `(β, β) = 2 ∑ a, ε_a(β) ^ 2` in type `B_n`. -/
theorem rootNorm_typeB (β : Fin n → ℤ) :
    (typeB n).rootNorm β = 2 * ∑ a, epsCoord β a ^ 2 := by
  rw [rootNorm, form_typeB, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [weightCoord_toWeight]; ring

/-- Twice the coordinates of a weight are additive. -/
theorem weightCoord_add (x y : Fin n → ℤ) (a : Fin n) :
    weightCoord (x + y) a = weightCoord x a + weightCoord y a := by
  simp only [weightCoord, ← Finset.sum_add_distrib, Pi.add_apply]
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring

/-- Twice the coordinates of a weight commute with signs. -/
theorem weightCoord_neg (x : Fin n → ℤ) (a : Fin n) :
    weightCoord (-x) a = -weightCoord x a := by
  simp only [weightCoord, ← Finset.sum_neg_distrib, Pi.neg_apply]
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring

/-- `L_a - L_(a+1) = 2 x_a`. -/
theorem weightCoord_eq_add (x : Fin n → ℤ) (a b : Fin n) (hab : a.val + 1 = b.val) :
    weightCoord x a = 2 * x a + weightCoord x b := by
  have h : ∀ i, (if a ≤ i then ((typeB n).d i : ℤ) * x i else 0) =
      (if i = a then 2 * x a else 0) + if b ≤ i then ((typeB n).d i : ℤ) * x i else 0 := by
    intro i
    have := b.2
    by_cases hi : i = a
    · subst hi
      rw [if_pos le_rfl, if_pos rfl, if_neg (by rw [Fin.le_def]; omega), d_typeB,
        if_neg (by omega)]
      simp
    · have : a ≤ i ↔ b ≤ i := by
        have : i.val ≠ a.val := fun e => hi (Fin.ext e)
        simp only [Fin.le_def]
        omega
      rw [if_neg hi, zero_add]
      simp only [this]
  rw [weightCoord, Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib,
    Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
  rfl

/-- The last `L_a` is the last coordinate of the weight. -/
theorem weightCoord_last (x : Fin n → ℤ) (a : Fin n) (ha : a.val + 1 = n) :
    weightCoord x a = x a := by
  rw [weightCoord, Finset.sum_eq_single a (fun i _ hi => if_neg ?_) (by simp), if_pos le_rfl,
    d_typeB, if_pos ha]
  · simp
  · intro h
    rw [Fin.le_def] at h
    have := i.2
    exact hi (Fin.ext (by omega))

/-- A weight of type `B_n` is determined by its coordinates in the basis `ε`. -/
theorem weightCoord_injective : Function.Injective (weightCoord (n := n)) := by
  intro x y h
  funext a
  by_cases ha : a.val + 1 = n
  · have := congrFun h a
    rwa [weightCoord_last x a ha, weightCoord_last y a ha] at this
  · have h1 := congrFun h a
    have h2 := congrFun h (⟨a.val + 1, by omega⟩ : Fin n)
    rw [weightCoord_eq_add x a ⟨a.val + 1, by omega⟩ rfl,
      weightCoord_eq_add y a ⟨a.val + 1, by omega⟩ rfl] at h1
    omega

/-- A Cartan datum on Mathlib's matrix `CartanMatrix.C` whose last symmetrizer is `1` is the
datum of type `B`. -/
theorem eq_typeB_of_cartan_eq_C {C : CartanDatum (Fin (n + 2))}
    (h : C.cartan = CartanMatrix.C (n + 2)) (hd : C.d (Fin.last (n + 1)) = 1) :
    C = typeB (n + 2) := by
  obtain ⟨A, d, h1, h2, h3, h4⟩ := C
  have hA : A = (typeB (n + 2)).cartan := by
    funext i j
    have := congrFun (congrFun h i) j
    simp only at this
    rw [this]
    simp only [typeB, Matrix.transpose_apply, CartanMatrix.B, CartanMatrix.C, Matrix.of_apply,
      Fin.ext_iff]
    split_ifs <;> first | rfl | omega
  have hd' : d = (typeB (n + 2)).d := by
    funext i
    have := d_eq_of_cartan_eq_C (C := ⟨A, d, h1, h2, h3, h4⟩) h i
    simp only at this hd
    rw [this, d_typeB, hd]
  subst hA hd'
  rfl

/-- The Cartan matrix of type `B_n` is Mathlib's `CartanMatrix.C`. -/
theorem cartan_typeB : (typeB (n + 2)).cartan = CartanMatrix.C (n + 2) := by
  funext i j
  simp only [typeB, Matrix.transpose_apply, CartanMatrix.B, CartanMatrix.C, Matrix.of_apply,
    Fin.ext_iff]
  split_ifs <;> first | rfl | omega

end FiniteTypes

end CartanDatum

end QuantumGroup
