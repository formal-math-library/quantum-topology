import Canon.Lemmas.Soergel.Singular.Homotopy
import Canon.Soergel.Singular.Crossing

/-!
# The two crossing complexes as one family

The complexes of a positive and of a negative crossing have the same module and the same
actions; they are treated at once as a family over the sign, which gives back both
(`Soergel.Singular.signedCrossing_eq_ite`).  For a strand of
colour one there are two terms, and everything is read on their elements.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Soergel.Singular.single_mem_signedCrossing`, `Soergel.Singular.sign_crossingSingle`.
* `Soergel.Singular.d_crossingSingle_zero`, `Soergel.Singular.d_crossingSingle_one`.
-/

noncomputable section

namespace Soergel.Singular

open GradedBimoduleComplex

variable (k : Type) [CommRing k] (a b : ℕ)

/-- The homological degree of `M_i`. -/
def termDegree (e : Bool) (i : ℕ) : ℤ := if e then -(i : ℤ) else i

/-- The shift of the internal degree of `M_i`. -/
def termShift (e : Bool) (i : ℕ) : ℤ :=
  if e then (a * b : ℤ) - (i : ℤ) * i - i else (a * b : ℤ) - (i : ℤ) * i + i

/-- The positive crossing for `true`, the negative one for `false`. -/
def signedCrossing (e : Bool) : GradedBimoduleComplex k (pairWeight a b) (pairWeight b a) where
  carrier := CrossingModule k a b
  xl x := crossingMul k a b fun i => leftValue k a b i x
  xr x := crossingMul k a b fun i => rightValue k a b i x
  xl_comm x y := crossingMul_comm k a b _ _
  xr_comm x y := crossingMul_comm k a b _ _
  xl_xr_comm x y := crossingMul_comm k a b _ _
  piece := crossingPiece k a b (fun i => termDegree e i) (fun i => termShift a b e i)
  isInternal := isInternal_crossingPiece k a b _ _
  xl_mem x _ _ _ hm := crossingMul_mem k a b _ _ (fun i => leftValue_mem k a b (by omega) x) hm
  xr_mem x _ _ _ hm := crossingMul_mem k a b _ _ (fun i => rightValue_mem k a b (by omega) x) hm
  d := bif e then positiveD k a b else negativeD k a b
  d_xl := by cases e; exacts [(negativeCrossing k a b).d_xl, (positiveCrossing k a b).d_xl]
  d_xr := by cases e; exacts [(negativeCrossing k a b).d_xr, (positiveCrossing k a b).d_xr]
  d_mem := by cases e; exacts [(negativeCrossing k a b).d_mem, (positiveCrossing k a b).d_mem]
  d_comp_d := by
    cases e
    exacts [(negativeCrossing k a b).d_comp_d, (positiveCrossing k a b).d_comp_d]

/-- The family gives back the positive and the negative crossing. -/
theorem signedCrossing_eq_ite (e : Bool) :
    signedCrossing k a b e = if e then positiveCrossing k a b else negativeCrossing k a b := by
  cases e <;> rfl

variable (e : Bool)

/-- An element of `M_i` in the complex. -/
def crossingSingle (i : Fin (min a b + 1)) :
    SquareRing k a b i →ₗ[k] (signedCrossing k a b e).carrier :=
  LinearMap.single k (fun i : Fin (min a b + 1) => SquareRing k a b i) i

/-- The component of an element in `M_i`. -/
def crossingProj (i : Fin (min a b + 1)) :
    (signedCrossing k a b e).carrier →ₗ[k] SquareRing k a b i :=
  LinearMap.proj (φ := fun i : Fin (min a b + 1) => SquareRing k a b i) i

variable {k a b e}

theorem crossingProj_crossingSingle (i : Fin (min a b + 1)) (y : SquareRing k a b i) :
    crossingProj k a b e i (crossingSingle k a b e i y) = y :=
  Pi.single_eq_same (M := fun i : Fin (min a b + 1) => SquareRing k a b i) i y

theorem crossingProj_crossingSingle_of_ne {i j : Fin (min a b + 1)} (h : i ≠ j)
    (y : SquareRing k a b j) : crossingProj k a b e i (crossingSingle k a b e j y) = 0 :=
  Pi.single_eq_of_ne (M := fun i : Fin (min a b + 1) => SquareRing k a b i) h y

theorem sum_crossingSingle (m : (signedCrossing k a b e).carrier) :
    ∑ i, crossingSingle k a b e i (crossingProj k a b e i m) = m :=
  Finset.univ_sum_single (M := fun i : Fin (min a b + 1) => SquareRing k a b i) m

theorem crossingSingle_apply_same (i : Fin (min a b + 1)) (y : SquareRing k a b i) :
    crossingSingle k a b e i y i = y :=
  crossingProj_crossingSingle (e := e) i y

theorem crossingSingle_apply_of_ne {i j : Fin (min a b + 1)} (h : i ≠ j) (y : SquareRing k a b j) :
    crossingSingle k a b e j y i = 0 :=
  crossingProj_crossingSingle_of_ne (e := e) h y

/-- Multiplication by values is componentwise. -/
theorem crossingMul_single (v : ∀ i : Fin (min a b + 1), SquareRing k a b i)
    (i : Fin (min a b + 1)) (y : SquareRing k a b i) :
    crossingMul k a b v (crossingSingle k a b e i y) = crossingSingle k a b e i (v i * y) := by
  funext j
  show v j * crossingSingle k a b e i y j = _
  rcases eq_or_ne j i with rfl | h
  · rw [crossingSingle_apply_same, crossingSingle_apply_same]
  · rw [crossingSingle_apply_of_ne h, crossingSingle_apply_of_ne h, mul_zero]

theorem xl_crossingSingle (x : Fin a ⊕ Fin b) (i : Fin (min a b + 1)) (y : SquareRing k a b i) :
    (signedCrossing k a b e).xl x (crossingSingle k a b e i y) =
      crossingSingle k a b e i (leftValue k a b i x * y) :=
  crossingMul_single _ i y

theorem xr_crossingSingle (x : Fin b ⊕ Fin a) (i : Fin (min a b + 1)) (y : SquareRing k a b i) :
    (signedCrossing k a b e).xr x (crossingSingle k a b e i y) =
      crossingSingle k a b e i (rightValue k a b i x * y) :=
  crossingMul_single _ i y

/-- An element of `M_i` lies in the homological degree of `M_i`. -/
theorem single_mem_signedCrossing (i : Fin (min a b + 1)) {d : ℤ} {y : SquareRing k a b i}
    (hy : y ∈ squarePiece k a b i d) :
    crossingSingle k a b e i y ∈
      (signedCrossing k a b e).piece (d - termShift a b e i) (termDegree e i) := by
  refine Internal.mem_placedPiece.mpr fun j => ?_
  rcases eq_or_ne j i with rfl | h
  · refine ⟨fun _ => ?_, fun hh => absurd rfl hh⟩
    rw [crossingSingle_apply_same]
    exact mem_of_eq hy (by ring)
  · have hz : crossingSingle k a b e i y j = 0 :=
      crossingSingle_apply_of_ne h y
    exact ⟨fun _ => hz ▸ zero_mem _, fun _ => hz⟩

/-- The sign on an element of `M_i`. -/
theorem sign_crossingSingle (i : Fin (min a b + 1)) (y : SquareRing k a b i) :
    (signedCrossing k a b e).sign (crossingSingle k a b e i y) =
      ((((termDegree e i).negOnePow : ℤˣ) : ℤ) : k) • crossingSingle k a b e i y := by
  refine Internal.induction_of_isInternal (squarePiece k a b i)
    (isInternal_squarePiece k a b i (by omega) (by omega))
    (motive := fun y => (signedCrossing k a b e).sign (crossingSingle k a b e i y) =
      ((((termDegree e i).negOnePow : ℤˣ) : ℤ) : k) • crossingSingle k a b e i y)
    (by simp) (fun d x hx => ?_) (fun x z hx hz => by simp only [map_add, smul_add, hx, hz]) y
  rw [(signedCrossing k a b e).sign_of_mem (single_mem_signedCrossing i hx)]

/-! ### A strand of colour one -/

variable {n : ℕ}

/-- The index of `M_0`. -/
def termZero (n : ℕ) : Fin (min n 1 + 1) := ⟨0, Nat.succ_pos _⟩

/-- The index of `M_1`. -/
def termOne {n : ℕ} (hn : 1 ≤ n) : Fin (min n 1 + 1) := ⟨1, by omega⟩

theorem eq_termZero_or_termOne (hn : 1 ≤ n) (i : Fin (min n 1 + 1)) :
    i = termZero n ∨ i = termOne hn := by
  rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext (show (i : ℕ) = 1 by omega))

theorem positiveD_termOne (hn : 1 ≤ n) (m : CrossingModule k n 1) :
    positiveD k n 1 m (termOne hn) = 0 := by
  rw [show termOne hn = Fin.last _ from Fin.ext (show (1 : ℕ) = min n 1 by omega)]
  exact positiveD_last k n 1 m

theorem d_crossingSingle_zero (hn : 1 ≤ n) (y : SquareRing k n 1 0) :
    (signedCrossing k n 1 e).d (crossingSingle k n 1 e (termZero n) y) =
      bif e then 0 else
        crossingSingle k n 1 e (termOne hn) (squareUp k (i := 0) (by omega) (by omega) y) := by
  have hne : termOne hn ≠ termZero n :=
    fun h => absurd (congrArg Fin.val h) (by simp [termOne, termZero])
  cases e
  · funext i
    rcases eq_termZero_or_termOne hn i with rfl | rfl
    · exact (negativeD_zero k n 1 _).trans (crossingSingle_apply_of_ne hne.symm _).symm
    · exact (negativeD_succ k n 1 _ ⟨0, by omega⟩).trans
        ((congrArg _ (crossingSingle_apply_same (termZero n) y)).trans
          (crossingSingle_apply_same (termOne hn) _).symm)
  · funext i
    rcases eq_termZero_or_termOne hn i with rfl | rfl
    · exact (positiveD_castSucc k n 1 _ ⟨0, by omega⟩).trans
        ((congrArg _ (crossingSingle_apply_of_ne hne y)).trans (map_zero _))
    · exact positiveD_termOne hn _

theorem d_crossingSingle_one (hn : 1 ≤ n) (y : SquareRing k n 1 1) :
    (signedCrossing k n 1 e).d (crossingSingle k n 1 e (termOne hn) y) =
      bif e then crossingSingle k n 1 e (termZero n) (squareDown k (i := 0) (by omega) (by omega) y)
      else 0 := by
  have hne : termOne hn ≠ termZero n :=
    fun h => absurd (congrArg Fin.val h) (by simp [termOne, termZero])
  cases e
  · funext i
    rcases eq_termZero_or_termOne hn i with rfl | rfl
    · exact negativeD_zero k n 1 _
    · exact (negativeD_succ k n 1 _ ⟨0, by omega⟩).trans
        ((congrArg _ (crossingSingle_apply_of_ne hne.symm y)).trans (map_zero _))
  · funext i
    rcases eq_termZero_or_termOne hn i with rfl | rfl
    · exact (positiveD_castSucc k n 1 _ ⟨0, by omega⟩).trans
        ((congrArg _ (crossingSingle_apply_same (termOne hn) y)).trans
          (crossingSingle_apply_same (termZero n) _).symm)
    · refine Eq.trans ?_ (crossingSingle_apply_of_ne hne _).symm
      exact positiveD_termOne hn _

end Soergel.Singular
