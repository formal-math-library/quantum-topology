/-
Quadratic relations between the values of the quantum trace on the corner arcs of a triangle.
-/
import Canon.QuantumTrace.Trace
import Canon.Lemmas.Skein.ChekhovFock

/-!
# The corner values of a triangle satisfy the relations of the stated skein algebra

For one triangle with three different sides the Elementary Cases of Bonahon and Wong prescribe
twelve elements of the Chekhov–Fock algebra, `Skein.IsQuantumTrace.cornerValue w side f k ε ε'`:
the values of the arcs `α_k(ε, ε')` that go from the side `k + 1`, with state `ε`, to the side
`k`, with state `ε'`.  Lê presents the stated skein algebra of the ideal triangle by these
twelve arcs and five families of quadratic relations (*Triangular decomposition of skein
algebras*, Theorem 4.6, relations (41)–(45)).  This file proves that the corner values satisfy
these relations, at `q = w⁻²` and `q^(1/2) = w⁻¹`, with the two factors of every product
exchanged: the quantum trace reverses the order of stacking.  Hence the corner values define an
algebra map on the opposite of the presented algebra (Lê, Proposition 5.1).

The relations are first proved in any algebra with a family of elements indexed by the weights
`Fin 3 → ℤ` of the three sides that multiplies like the Weyl ordered monomials of one triangle
(`Skein.IsQuantumTrace.cornerModel`), by evaluating all cases; the monomials of the
Chekhov–Fock algebra of a triangle with three different sides are such a family.

## Main definitions

* `Skein.IsQuantumTrace.cupValue w ε ε'`: Lê's constants `C^ε_ε'`, the values of the trivial
  arcs whose higher end comes last along the boundary.

## Main results

* `Skein.IsQuantumTrace.cupValue_eq`: the constants `cupValue` are `-w⁶` times the values
  `returnValue` of the Elementary Cases.
* `Skein.IsQuantumTrace.cornerValue_mem_balanced`: the corner values are balanced.
* `Skein.IsQuantumTrace.cornerValue_mul_cornerValue_succ` (41),
  `Skein.IsQuantumTrace.cornerValue_one_mul_cornerValue_neg_one` (42),
  `Skein.IsQuantumTrace.cornerValue_mul_one_mul_cornerValue_neg_one` (43),
  `Skein.IsQuantumTrace.cornerValue_succ_mul_cornerValue` (44),
  `Skein.IsQuantumTrace.cornerValue_add_two_mul_cornerValue` (45): the five families of
  relations.
-/

noncomputable section

namespace Skein

namespace IsQuantumTrace

variable {R : Type*} [CommRing R]

/-! ### The constants of the trivial arcs -/

/-- Lê's constants `C^ε_ε'` at `q^(1/2) = w⁻¹`: the value of a trivial arc at the boundary
whose higher end, of state `ε`, comes after its lower end, of state `ε'`, along the boundary.
It is `0` if `ε = ε'`, `w = q^(-1/2)` if `(ε, ε') = (+, -)` and `-w⁵ = -q^(-5/2)` if
`(ε, ε') = (-, +)`. -/
def cupValue (w : Rˣ) (ε ε' : ℤˣ) : R :=
  if ε = ε' then 0 else if ε = 1 then (w : R) else -((w ^ 5 : Rˣ) : R)

/-- The constants `C^ε_ε'` are `-q⁻³ = -w⁶` times the values of the Elementary Cases on the
arcs that return to their side: the two kinds of trivial arcs differ by a half twist. -/
theorem cupValue_eq (w : Rˣ) (ε ε' : ℤˣ) :
    cupValue w ε ε' = -((w ^ 6 : Rˣ) : R) * returnValue w ε ε' := by
  have h1 : ((w ^ 6 : Rˣ) : R) * ((w⁻¹ ^ 5 : Rˣ) : R) = (w : R) := by
    rw [← Units.val_mul]
    congr 1
    group
  have h2 : ((w ^ 6 : Rˣ) : R) * ((w⁻¹ : Rˣ) : R) = ((w ^ 5 : Rˣ) : R) := by
    rw [← Units.val_mul]
    congr 1
    group
  rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or ε' with rfl | rfl
  · simp [cupValue, returnValue]
  · have hne : (1 : ℤˣ) ≠ -1 := by decide
    rw [cupValue, returnValue, if_neg hne, if_pos rfl, if_neg hne, if_pos rfl, neg_mul_neg, h1]
  · have hne : (-1 : ℤˣ) ≠ 1 := by decide
    rw [cupValue, returnValue, if_neg hne, if_neg hne, if_neg hne, if_neg hne, neg_mul, h2]
  · simp [cupValue, returnValue]

/-! ### A model of the triangle algebra -/

/-- The exponent form of the Chekhov–Fock algebra of one triangle, on the weights of its three
sides: the sum over the three corners of `u (k + 1) * v k - u k * v (k + 1)`. -/
def triangleForm (u v : Fin 3 → ℤ) : ℤ :=
  ∑ k : Fin 3, (u (k + 1) * v k - u k * v (k + 1))

theorem triangleForm_vec (a b c a' b' c' : ℤ) :
    triangleForm ![a, b, c] ![a', b', c'] =
      (b * a' - a * b') + (c * b' - b * c') + (a * c' - c * a') := by
  simp [triangleForm, Fin.sum_univ_three]
  ring

theorem single_zero_eq_vec (a : ℤ) : (Pi.single 0 a : Fin 3 → ℤ) = ![a, 0, 0] := by
  funext i
  fin_cases i <;> simp

theorem single_one_eq_vec (a : ℤ) : (Pi.single 1 a : Fin 3 → ℤ) = ![0, a, 0] := by
  funext i
  fin_cases i <;> simp

theorem single_two_eq_vec (a : ℤ) : (Pi.single 2 a : Fin 3 → ℤ) = ![0, 0, a] := by
  funext i
  fin_cases i <;> simp

theorem vec_zero : (![0, 0, 0] : Fin 3 → ℤ) = 0 := by
  funext i
  fin_cases i <;> simp

/-- The power `w ^ n` of a unit of the ring, with an integer exponent, as an element of the
ring. -/
def unitPow (w : Rˣ) (n : ℤ) : R :=
  ((w ^ n : Rˣ) : R)

theorem unitPow_mul (w : Rˣ) (a b : ℤ) : unitPow w a * unitPow w b = unitPow w (a + b) := by
  rw [unitPow, unitPow, unitPow, ← Units.val_mul, ← zpow_add]

theorem unitPow_zero (w : Rˣ) : unitPow w 0 = (1 : R) := by
  rw [unitPow, zpow_zero, Units.val_one]

theorem unitPow_neg_natCast (w : Rˣ) (n : ℕ) :
    unitPow w (-(n : ℤ)) = ((w⁻¹ ^ n : Rˣ) : R) := by
  rw [unitPow, zpow_neg, zpow_natCast, inv_pow]

theorem unitPow_natCast (w : Rˣ) (n : ℕ) : unitPow w (n : ℤ) = ((w ^ n : Rˣ) : R) := by
  rw [unitPow, zpow_natCast]

section Model

variable {B : Type*} [Ring B] [Algebra R B] (w : Rˣ) (m : (Fin 3 → ℤ) → B)

/-- The corner values in a model of the Chekhov–Fock algebra of one triangle: a family `m` of
elements indexed by the weights of the three sides, in the role of the Weyl ordered
monomials. -/
def cornerModel (k : Fin 3) (ε ε' : ℤˣ) : B :=
  if ε = -1 ∧ ε' = 1 then 0 else m (Pi.single (k + 1) (ε : ℤ) + Pi.single k (ε' : ℤ))

/-- Lê's constants, written with integer powers of `w`. -/
def cupModel (ε ε' : ℤˣ) : R :=
  if ε = ε' then 0 else if ε = 1 then unitPow w 1 else -unitPow w 5

variable (hm : ∀ u v, m u * m v = unitPow w (triangleForm u v) • m (u + v)) (h0 : m 0 = 1)

include hm h0 in
/-- Relation (42) in a model. -/
theorem cornerModel_one_mul_neg_one (k : Fin 3) (ε ε' : ℤˣ) :
    cornerModel m k 1 ε' * cornerModel m k (-1) ε =
      unitPow w (-4) • (cornerModel m k (-1) ε' * cornerModel m k 1 ε) -
        (unitPow w (-5) * cupModel w ε ε') • (1 : B) := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or ε' with rfl | rfl <;>
    fin_cases k
  all_goals simp [cornerModel, cupModel, hm, h0, single_zero_eq_vec, single_one_eq_vec,
    single_two_eq_vec, triangleForm_vec, vec_zero, smul_smul, unitPow_mul, unitPow_zero]

include hm h0 in
/-- Relation (43) in a model. -/
theorem cornerModel_mul_one_mul_neg_one (k : Fin 3) (ε ε' : ℤˣ) :
    cornerModel m k ε' 1 * cornerModel m k ε (-1) =
      unitPow w (-4) • (cornerModel m k ε' (-1) * cornerModel m k ε 1) -
        (unitPow w (-5) * cupModel w ε ε') • (1 : B) := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or ε' with rfl | rfl <;>
    fin_cases k
  all_goals simp [cornerModel, cupModel, hm, h0, single_zero_eq_vec, single_one_eq_vec,
    single_two_eq_vec, triangleForm_vec, vec_zero, smul_smul, unitPow_mul, unitPow_zero]

include hm in
/-- Relation (44) in a model. -/
theorem cornerModel_succ_mul (k : Fin 3) (ε ε' : ℤˣ) :
    cornerModel m (k + 1) ε' 1 * cornerModel m k (-1) ε =
      unitPow w (-4) • (cornerModel m (k + 1) ε' (-1) * cornerModel m k 1 ε) -
        unitPow w (-5) • cornerModel m (k + 2) ε ε' := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or ε' with rfl | rfl <;>
    fin_cases k
  all_goals simp [cornerModel, hm, single_zero_eq_vec, single_one_eq_vec,
    single_two_eq_vec, triangleForm_vec, smul_smul, unitPow_mul]

include hm in
/-- Relation (45) in a model. -/
theorem cornerModel_add_two_mul (k : Fin 3) (ε ε' : ℤˣ) :
    cornerModel m (k + 2) 1 ε' * cornerModel m k ε (-1) =
      unitPow w (-4) • (cornerModel m (k + 2) (-1) ε' * cornerModel m k ε 1) +
        unitPow w 1 • cornerModel m (k + 1) ε' ε := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or ε' with rfl | rfl <;>
    fin_cases k
  all_goals simp [cornerModel, hm, single_zero_eq_vec, single_one_eq_vec,
    single_two_eq_vec, triangleForm_vec, smul_smul, unitPow_mul]

include hm in
/-- Relation (41) in a model. -/
theorem cornerModel_mul_succ (k : Fin 3) (μ ε μ' ε' : ℤˣ) :
    cornerModel m k μ' ε' * cornerModel m (k + 1) μ ε =
      unitPow w (-2) • (cornerModel m (k + 1) μ μ' * cornerModel m k ε ε') -
        (unitPow w (-4) * cupModel w ε μ') • cornerModel m (k + 2) ε' μ := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or ε' with rfl | rfl <;>
    rcases Int.units_eq_one_or μ with rfl | rfl <;>
    rcases Int.units_eq_one_or μ' with rfl | rfl <;> fin_cases k
  all_goals simp [cornerModel, cupModel, hm, single_zero_eq_vec, single_one_eq_vec,
    single_two_eq_vec, triangleForm_vec, smul_smul, unitPow_mul]

end Model

/-! ### The Chekhov–Fock algebra of one triangle is a model -/

section Face

variable {F E : Type*} (side : F → Fin 3 → E) (f : F)

open Classical in
/-- The weight on the edges that a weight on the three sides of the face `f` defines: the sum of
the weights of the sides lying on each edge. -/
def faceWeight : (Fin 3 → ℤ) →+ (E → ℤ) where
  toFun v := ∑ i : Fin 3, Pi.single (side f i) (v i)
  map_zero' := by simp
  map_add' u v := by
    simp only [Pi.add_apply, Pi.single_add, Finset.sum_add_distrib]

open Classical in
theorem faceWeight_single (j : Fin 3) (x : ℤ) :
    faceWeight side f (Pi.single j x) = Pi.single (side f j) x := by
  change ∑ i : Fin 3, (Pi.single (side f i) ((Pi.single j x : Fin 3 → ℤ) i) : E → ℤ) = _
  rw [Finset.sum_eq_single j]
  · rw [Pi.single_eq_same]
  · intro i _ hi
    rw [Pi.single_eq_of_ne hi, Pi.single_zero]
  · intro h
    exact absurd (Finset.mem_univ j) h

theorem faceWeight_apply_side (hf : Function.Injective (side f)) (v : Fin 3 → ℤ) (j : Fin 3) :
    faceWeight side f v (side f j) = v j := by
  classical
  change (∑ i : Fin 3, (Pi.single (side f i) (v i) : E → ℤ)) (side f j) = v j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · rw [Pi.single_eq_same]
  · intro i _ hi
    rw [Pi.single_eq_of_ne (fun h => hi (hf h).symm)]
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- On the weights carried by the sides of one triangle with three different sides, the edge
form is the form of the triangle. -/
theorem edgeForm_faceWeight [Fintype F] [Subsingleton F] (hf : Function.Injective (side f))
    (u v : Fin 3 → ℤ) :
    Surface.edgeForm side (faceWeight side f u) (faceWeight side f v) = triangleForm u v := by
  rw [Surface.edgeForm_apply, Fintype.sum_subsingleton _ f, triangleForm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [faceWeight_apply_side side f hf, faceWeight_apply_side side f hf,
    faceWeight_apply_side side f hf, faceWeight_apply_side side f hf]

variable [Fintype F] (w : Rˣ)

/-- The corner values of a triangle are the corner values of the model given by the Weyl
ordered monomials of the weights of its three sides. -/
theorem cornerValue_eq_cornerModel (k : Fin 3) (ε ε' : ℤˣ) :
    cornerValue w side f k ε ε' =
      cornerModel (fun v => ChekhovFock.monomial (R := R) w side (faceWeight side f v)) k ε ε' := by
  rw [cornerValue, cornerModel, map_add, faceWeight_single, faceWeight_single]

theorem monomial_faceWeight_mul [Subsingleton F] (hf : Function.Injective (side f))
    (u v : Fin 3 → ℤ) :
    ChekhovFock.monomial (R := R) w side (faceWeight side f u) *
        ChekhovFock.monomial w side (faceWeight side f v) =
      unitPow w (triangleForm u v) • ChekhovFock.monomial w side (faceWeight side f (u + v)) := by
  rw [ChekhovFock.monomial_mul_monomial, edgeForm_faceWeight side f hf, map_add, unitPow]

theorem monomial_faceWeight_zero :
    ChekhovFock.monomial (R := R) w side (faceWeight side f 0) = 1 := by
  rw [map_zero, ChekhovFock.monomial_zero]

theorem cupModel_eq (ε ε' : ℤˣ) : cupModel w ε ε' = (cupValue w ε ε' : R) := by
  rw [cupModel, cupValue]
  have h1 : unitPow w 1 = (w : R) := by rw [unitPow, zpow_one]
  have h5 : unitPow w 5 = ((w ^ 5 : Rˣ) : R) := unitPow_natCast w 5
  rw [h1, h5]

end Face

/-! ### The relations between the corner values -/

section Relations

variable {F E : Type*} [Fintype F] [Subsingleton F] (w : Rˣ) (side : F → Fin 3 → E) (f : F)

/-- The corner values of a triangle with three different sides lie in the balanced
Chekhov–Fock algebra: the two states of an arc have an even sum. -/
theorem cornerValue_mem_balanced (hf : Function.Injective (side f)) (k : Fin 3) (ε ε' : ℤˣ) :
    cornerValue w side f k ε ε' ∈ ChekhovFock.balanced (R := R) w side := by
  rw [cornerValue_eq_cornerModel, cornerModel]
  split_ifs
  · exact Subalgebra.zero_mem _
  · refine ChekhovFock.monomial_mem_balanced w side fun f' => ?_
    obtain rfl : f' = f := Subsingleton.elim _ _
    rw [faceWeight_apply_side side f' hf, faceWeight_apply_side side f' hf,
      faceWeight_apply_side side f' hf]
    rcases Int.units_eq_one_or ε with rfl | rfl <;>
      rcases Int.units_eq_one_or ε' with rfl | rfl <;> fin_cases k <;> decide

/-- **Relation (41) of Lê's presentation**, the exchange of two arcs at consecutive corners,
for the corner values, with the factors in the order of the quantum trace:
`α_k(μ', ε') * α_(k+1)(μ, ε) = q • α_(k+1)(μ, μ') * α_k(ε, ε') - q² C^ε_μ' • α_(k+2)(ε', μ)`
at `q = w⁻²`. -/
theorem cornerValue_mul_cornerValue_succ (hf : Function.Injective (side f)) (k : Fin 3)
    (μ ε μ' ε' : ℤˣ) :
    cornerValue w side f k μ' ε' * cornerValue w side f (k + 1) μ ε =
      ((w⁻¹ ^ 2 : Rˣ) : R) • (cornerValue w side f (k + 1) μ μ' * cornerValue w side f k ε ε') -
        (((w⁻¹ ^ 4 : Rˣ) : R) * cupValue w ε μ') • cornerValue w side f (k + 2) ε' μ := by
  simp only [cornerValue_eq_cornerModel]
  rw [← unitPow_neg_natCast w 2, ← unitPow_neg_natCast w 4, ← cupModel_eq]
  exact cornerModel_mul_succ w _ (monomial_faceWeight_mul side f w hf) k μ ε μ' ε'

/-- **Relation (42) of Lê's presentation** for the corner values, with the factors in the order
of the quantum trace:
`α_k(+, ε') * α_k(-, ε) = q² • α_k(-, ε') * α_k(+, ε) - q^(5/2) C^ε_ε'` at `q^(1/2) = w⁻¹`. -/
theorem cornerValue_one_mul_cornerValue_neg_one (hf : Function.Injective (side f)) (k : Fin 3)
    (ε ε' : ℤˣ) :
    cornerValue w side f k 1 ε' * cornerValue w side f k (-1) ε =
      ((w⁻¹ ^ 4 : Rˣ) : R) • (cornerValue w side f k (-1) ε' * cornerValue w side f k 1 ε) -
        algebraMap R (ChekhovFock R w side) (((w⁻¹ ^ 5 : Rˣ) : R) * cupValue w ε ε') := by
  simp only [cornerValue_eq_cornerModel]
  rw [← unitPow_neg_natCast w 4, ← unitPow_neg_natCast w 5, ← cupModel_eq,
    Algebra.algebraMap_eq_smul_one]
  exact cornerModel_one_mul_neg_one w _ (monomial_faceWeight_mul side f w hf)
    (monomial_faceWeight_zero side f w) k ε ε'

/-- **Relation (43) of Lê's presentation** for the corner values, with the factors in the order
of the quantum trace:
`α_k(ε', +) * α_k(ε, -) = q² • α_k(ε', -) * α_k(ε, +) - q^(5/2) C^ε_ε'` at `q^(1/2) = w⁻¹`. -/
theorem cornerValue_mul_one_mul_cornerValue_neg_one (hf : Function.Injective (side f))
    (k : Fin 3) (ε ε' : ℤˣ) :
    cornerValue w side f k ε' 1 * cornerValue w side f k ε (-1) =
      ((w⁻¹ ^ 4 : Rˣ) : R) • (cornerValue w side f k ε' (-1) * cornerValue w side f k ε 1) -
        algebraMap R (ChekhovFock R w side) (((w⁻¹ ^ 5 : Rˣ) : R) * cupValue w ε ε') := by
  simp only [cornerValue_eq_cornerModel]
  rw [← unitPow_neg_natCast w 4, ← unitPow_neg_natCast w 5, ← cupModel_eq,
    Algebra.algebraMap_eq_smul_one]
  exact cornerModel_mul_one_mul_neg_one w _ (monomial_faceWeight_mul side f w hf)
    (monomial_faceWeight_zero side f w) k ε ε'

/-- **Relation (44) of Lê's presentation** for the corner values, with the factors in the order
of the quantum trace:
`α_(k+1)(ε', +) * α_k(-, ε) = q² • α_(k+1)(ε', -) * α_k(+, ε) - q^(5/2) • α_(k+2)(ε, ε')` at
`q^(1/2) = w⁻¹`. -/
theorem cornerValue_succ_mul_cornerValue (hf : Function.Injective (side f)) (k : Fin 3)
    (ε ε' : ℤˣ) :
    cornerValue w side f (k + 1) ε' 1 * cornerValue w side f k (-1) ε =
      ((w⁻¹ ^ 4 : Rˣ) : R) •
          (cornerValue w side f (k + 1) ε' (-1) * cornerValue w side f k 1 ε) -
        ((w⁻¹ ^ 5 : Rˣ) : R) • cornerValue w side f (k + 2) ε ε' := by
  simp only [cornerValue_eq_cornerModel]
  rw [← unitPow_neg_natCast w 4, ← unitPow_neg_natCast w 5]
  exact cornerModel_succ_mul w _ (monomial_faceWeight_mul side f w hf) k ε ε'

/-- **Relation (45) of Lê's presentation** for the corner values, with the factors in the order
of the quantum trace:
`α_(k+2)(+, ε') * α_k(ε, -) = q² • α_(k+2)(-, ε') * α_k(ε, +) + q^(-1/2) • α_(k+1)(ε', ε)` at
`q^(1/2) = w⁻¹`. -/
theorem cornerValue_add_two_mul_cornerValue (hf : Function.Injective (side f)) (k : Fin 3)
    (ε ε' : ℤˣ) :
    cornerValue w side f (k + 2) 1 ε' * cornerValue w side f k ε (-1) =
      ((w⁻¹ ^ 4 : Rˣ) : R) •
          (cornerValue w side f (k + 2) (-1) ε' * cornerValue w side f k ε 1) +
        (w : R) • cornerValue w side f (k + 1) ε' ε := by
  simp only [cornerValue_eq_cornerModel]
  have h1 : unitPow w 1 = (w : R) := by rw [unitPow, zpow_one]
  rw [← unitPow_neg_natCast w 4, ← h1]
  exact cornerModel_add_two_mul w _ (monomial_faceWeight_mul side f w hf) k ε ε'

end Relations

end IsQuantumTrace

end Skein
