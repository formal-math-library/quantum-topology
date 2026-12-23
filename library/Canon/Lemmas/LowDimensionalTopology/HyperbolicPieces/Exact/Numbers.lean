/-
Exact real numbers over one algebraic number, with certified lists of equations and inequalities.
-/
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Exact.Signs

/-!
# Exact numbers

An exact number is a list of coefficients over a denominator, read at an algebraic number.  The
field operations other than division are computed.  A list of numbers that should vanish and a
list of numbers that should be positive are certified together by one interval and one multiple
for each equation.

## Main definitions

* `LowDimensionalTopology.Exact.Num`, `LowDimensionalTopology.Exact.numVal`, `LowDimensionalTopology.Exact.Obligations`,
  `LowDimensionalTopology.Exact.Holds`, `LowDimensionalTopology.Exact.obligationTest`.

## Main results

* `LowDimensionalTopology.Exact.exists_holds_of_obligationTest`, `LowDimensionalTopology.Exact.exists_obligationTest`.
-/

namespace LowDimensionalTopology.Exact

/-- Coefficients of the numerator and the denominator less one. -/
abbrev Num : Type := List ℤ × ℕ

/-- The value of an exact number. -/
noncomputable def numVal (θ : ℝ) (x : Num) : ℝ :=
  polyVal x.1 θ / (x.2 + 1)

/-- A rational constant. -/
def numConst (a : ℤ) (d : ℕ) : Num :=
  ([a], d)

/-- The sum. -/
def numAdd (x y : Num) : Num :=
  (polyAdd (polyScale (y.2 + 1) x.1) (polyScale (x.2 + 1) y.1), (x.2 + 1) * (y.2 + 1) - 1)

/-- The negative. -/
def numNeg (x : Num) : Num :=
  (polyScale (-1) x.1, x.2)

/-- The difference. -/
def numSub (x y : Num) : Num :=
  numAdd x (numNeg y)

/-- The product. -/
def numMul (x y : Num) : Num :=
  (polyMul x.1 y.1, (x.2 + 1) * (y.2 + 1) - 1)

/-- A denominator is never zero. -/
theorem den_pred_add_one (a b : ℕ) :
    ((((a + 1) * (b + 1) - 1 : ℕ) : ℝ) + 1) = ((a : ℝ) + 1) * ((b : ℝ) + 1) := by
  rw [Nat.cast_sub (Nat.mul_pos a.succ_pos b.succ_pos)]
  push_cast
  ring

variable (θ : ℝ)

/-- The value of a constant. -/
@[simp] theorem numVal_const (a : ℤ) (d : ℕ) : numVal θ (numConst a d) = a / (d + 1) := by
  simp [numVal, numConst, polyVal]

/-- The value of a sum. -/
@[simp] theorem numVal_add (x y : Num) : numVal θ (numAdd x y) = numVal θ x + numVal θ y := by
  simp only [numVal, numAdd, den_pred_add_one, polyVal_polyAdd, polyVal_polyScale]
  push_cast
  field_simp

/-- The value of a negative. -/
@[simp] theorem numVal_neg (x : Num) : numVal θ (numNeg x) = -numVal θ x := by
  simp [numVal, numNeg, polyVal_polyScale, neg_div]

/-- The value of a difference. -/
@[simp] theorem numVal_sub (x y : Num) : numVal θ (numSub x y) = numVal θ x - numVal θ y := by
  simp [numSub, sub_eq_add_neg]

/-- The value of a product. -/
@[simp] theorem numVal_mul (x y : Num) : numVal θ (numMul x y) = numVal θ x * numVal θ y := by
  simp only [numVal, numMul, den_pred_add_one, polyVal_polyMul, div_mul_div_comm]

/-- A number vanishes with its numerator. -/
theorem numVal_eq_zero_iff {x : Num} : numVal θ x = 0 ↔ polyVal x.1 θ = 0 := by
  rw [numVal, div_eq_zero_iff, or_iff_left (Nat.cast_add_one_ne_zero _)]

/-- A number has the sign of its numerator. -/
theorem numVal_pos_iff {x : Num} : 0 < numVal θ x ↔ 0 < polyVal x.1 θ := by
  rw [numVal, lt_div_iff₀ (by positivity), zero_mul]

/-- The numbers that should vanish and those that should be positive. -/
abbrev Obligations : Type := List Num × List Num

/-- The obligations hold at a number. -/
def Holds (O : Obligations) : Prop :=
  (∀ x ∈ O.1, numVal θ x = 0) ∧ ∀ x ∈ O.2, 0 < numVal θ x

/-- The polynomial, the interval and the multiples. -/
abbrev RootCert : Type := (List ℤ × Ends) × List (ℤ × List ℤ)

/-- The test of obligations. -/
def obligationTest (O : Obligations) (c : RootCert) : Bool :=
  rootTest c.1.1 c.1.2 &&
    (((List.range O.1.length).all fun i =>
      zeroTest c.1.1 (O.1.getD i ([], 0)).1 (c.2.getD i (0, []))) &&
      O.2.all fun x => posTest c.1.2 x.1)

/-- **Certified obligations hold at a real number.** -/
theorem exists_holds_of_obligationTest {O : Obligations} {c : RootCert}
    (h : obligationTest O c = true) : ∃ θ, InEnds c.1.2 θ ∧ Holds θ O := by
  simp only [obligationTest, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨θ, hθ, h0⟩ := exists_root_of_rootTest h.1
  refine ⟨θ, hθ, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have := polyVal_eq_zero_of_zeroTest (h.2.1 i hi) h0
    rw [List.getD_eq_getElem _ _ hi] at this
    exact (numVal_eq_zero_iff θ).2 this
  · exact (numVal_pos_iff θ).2 (polyVal_pos_of_posTest (h.2.2 x hx) hθ)

variable {θ}

/-- **True obligations at an algebraic number are certified.** -/
theorem exists_obligationTest {O : Obligations} (hθ : IsAlgebraic ℚ θ) (h : Holds θ O) :
    ∃ c, obligationTest O c = true := by
  obtain ⟨p, -, hzero, hpos⟩ := exists_exact_of_isAlgebraic hθ
  have hz : ∀ i : Fin O.1.length, ∃ c, zeroTest p O.1[i].1 c = true := fun i =>
    hzero _ ((numVal_eq_zero_iff θ).1 (h.1 _ (List.getElem_mem i.2)))
  choose c hc using hz
  obtain ⟨I, hI, -, hpI, -⟩ := hpos (O.2.map Prod.fst) (fun q hq => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hq
    exact (numVal_pos_iff θ).1 (h.2 x hx)) 1 one_pos
  refine ⟨((p, I), List.ofFn c), ?_⟩
  simp only [obligationTest, hI, Bool.true_and, Bool.and_eq_true, List.all_eq_true, List.mem_range]
  refine ⟨fun i hi => ?_, fun x hx => hpI _ (List.mem_map.2 ⟨x, hx, rfl⟩)⟩
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_ofFn]
  exact hc ⟨i, hi⟩

section Computability

open Primrec

/-- Products of denominators are primitive recursive. -/
theorem primrec_denMul : Primrec₂ fun a b : ℕ => (a + 1) * (b + 1) - 1 :=
  (Primrec.nat_sub.comp (Primrec.nat_mul.comp (Primrec.succ.comp fst) (Primrec.succ.comp snd))
    (Primrec.const 1)).to₂

/-- A denominator as an integer is primitive recursive. -/
theorem primrec_denCast : Primrec fun x : Num => (x.2 : ℤ) + 1 :=
  int_add.comp (StandardForms.JonesTail.primrec_int_natCast.comp snd) (Primrec.const 1)

/-- Sums are primitive recursive. -/
theorem primrec_numAdd : Primrec₂ numAdd :=
  (Primrec.pair
    (primrec_polyAdd.comp (primrec_polyScale.comp (primrec_denCast.comp snd) (fst.comp fst))
      (primrec_polyScale.comp (primrec_denCast.comp fst) (fst.comp snd)))
    (primrec_denMul.comp (snd.comp fst) (snd.comp snd))).to₂

/-- Negatives are primitive recursive. -/
theorem primrec_numNeg : Primrec numNeg :=
  Primrec.pair (primrec_polyScale.comp (Primrec.const (-1)) fst) snd

/-- Differences are primitive recursive. -/
theorem primrec_numSub : Primrec₂ numSub :=
  (primrec_numAdd.comp fst (primrec_numNeg.comp snd)).to₂

/-- Products are primitive recursive. -/
theorem primrec_numMul : Primrec₂ numMul :=
  (Primrec.pair (primrec_polyMul.comp (fst.comp fst) (fst.comp snd))
    (primrec_denMul.comp (snd.comp fst) (snd.comp snd))).to₂

/-- The test of obligations is primitive recursive. -/
theorem primrec_obligationTest : Primrec₂ obligationTest :=
  (Primrec.and.comp (primrec_rootTest.comp (fst.comp (fst.comp snd)) (snd.comp (fst.comp snd)))
    (Primrec.and.comp
      (NormalSurfaces.Conjugacy.primrec_all_range (list_length.comp (fst.comp fst))
        (primrec_zeroTest.comp (Primrec.pair
          (Primrec.pair (fst.comp (fst.comp (snd.comp fst)))
            (fst.comp ((list_getD ([], 0)).comp (fst.comp (fst.comp fst)) snd)))
          ((list_getD (0, [])).comp (snd.comp (snd.comp fst)) snd))).to₂)
      (NormalSurfaces.Conjugacy.primrec_all_list (snd.comp fst)
        (primrec_posTest.comp (snd.comp (fst.comp (snd.comp fst))) (fst.comp snd)).to₂))).to₂

end Computability

end LowDimensionalTopology.Exact
