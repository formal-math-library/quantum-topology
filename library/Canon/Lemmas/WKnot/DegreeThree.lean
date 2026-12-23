import Canon.Lemmas.WKnot.ArrowSpace
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# A relation of degree three in the space of arrow diagrams

Two crossed arrows of opposite signs, each replaced by parallel copies with three arrows in
all, give four diagrams; with the coefficients of the exponential series their combination is
minus the alternating sum of the eight diagrams of the wheel with three spokes. This is the
cubic term of formula (22) of Bar-Natan and Dancso for the long w-knot with two crossings
that is not classical. The proof is an explicit combination of thirteen 6T relations and of
TC and RI relations between diagrams with three arrows.
-/

namespace WKnot

namespace ArrowSpace

/-- In the space of arrow diagrams, the cubic term of the exponentials of two crossed arrows of
opposite signs is minus the alternating sum of the eight diagrams of the wheel with three
spokes. -/
theorem cubic_crossed_eq_neg_wheelThree :
    (1 / 6 : ℚ) • of ⟨[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0, Sum.inr 1, Sum.inr 2],
          by decide⟩ -
      (1 / 2 : ℚ) • of ⟨[Sum.inl 0, Sum.inl 1, Sum.inr 2, Sum.inr 0, Sum.inr 1, Sum.inl 2],
          by decide⟩ +
      (1 / 2 : ℚ) • of ⟨[Sum.inl 0, Sum.inr 1, Sum.inr 2, Sum.inr 0, Sum.inl 1, Sum.inl 2],
          by decide⟩ -
      (1 / 6 : ℚ) • of ⟨[Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inl 0, Sum.inl 1, Sum.inl 2],
          by decide⟩ =
      -(of ⟨[Sum.inr 2, Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1, Sum.inl 2], by decide⟩ -
        of ⟨[Sum.inl 0, Sum.inr 2, Sum.inr 0, Sum.inl 1, Sum.inr 1, Sum.inl 2], by decide⟩ -
        of ⟨[Sum.inr 2, Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1, Sum.inl 2], by decide⟩ -
        of ⟨[Sum.inr 2, Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inl 2, Sum.inr 1], by decide⟩ +
        of ⟨[Sum.inl 0, Sum.inr 2, Sum.inl 1, Sum.inr 0, Sum.inr 1, Sum.inl 2], by decide⟩ +
        of ⟨[Sum.inl 0, Sum.inr 2, Sum.inr 0, Sum.inl 1, Sum.inl 2, Sum.inr 1], by decide⟩ +
        of ⟨[Sum.inr 2, Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inl 2, Sum.inr 1], by decide⟩ -
        of ⟨[Sum.inl 0, Sum.inr 2, Sum.inl 1, Sum.inr 0, Sum.inl 2, Sum.inr 1], by decide⟩) := by
  have e1 : of ⟨[Sum.inr 1, Sum.inr 2, Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inl 2], by decide⟩ =
      of ⟨[Sum.inr 1, Sum.inr 2, Sum.inr 0, Sum.inl 0, Sum.inl 1, Sum.inl 2], by decide⟩ :=
    of_eq_of_riPair (by decide)
  have e2 : of ⟨[Sum.inr 0, Sum.inr 2, Sum.inr 1, Sum.inl 0, Sum.inl 1, Sum.inl 2], by decide⟩ =
      of ⟨[Sum.inr 1, Sum.inr 2, Sum.inr 0, Sum.inl 0, Sum.inl 1, Sum.inl 2], by decide⟩ :=
    of_eq_of_tcPair (by decide)
  have e3 : of ⟨[Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inl 0, Sum.inl 1, Sum.inl 2], by decide⟩ =
      of ⟨[Sum.inr 0, Sum.inr 2, Sum.inr 1, Sum.inl 0, Sum.inl 1, Sum.inl 2], by decide⟩ :=
    of_eq_of_tcPair (by decide)
  have e4 : of ⟨[Sum.inr 1, Sum.inr 0, Sum.inr 2, Sum.inl 0, Sum.inl 1, Sum.inl 2], by decide⟩ =
      of ⟨[Sum.inr 2, Sum.inr 0, Sum.inr 1, Sum.inl 0, Sum.inl 1, Sum.inl 2], by decide⟩ :=
    of_eq_of_tcPair (by decide)
  have e5 : of ⟨[Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inl 0, Sum.inl 1, Sum.inl 2], by decide⟩ =
      of ⟨[Sum.inr 1, Sum.inr 0, Sum.inr 2, Sum.inl 0, Sum.inl 1, Sum.inl 2], by decide⟩ :=
    of_eq_of_tcPair (by decide)
  have e6 : of ⟨[Sum.inl 0, Sum.inl 1, Sum.inr 2, Sum.inr 0, Sum.inl 2, Sum.inr 1], by decide⟩ =
      of ⟨[Sum.inl 0, Sum.inl 1, Sum.inr 2, Sum.inr 1, Sum.inl 2, Sum.inr 0], by decide⟩ :=
    of_eq_of_tcPair (by decide)
  have e7 : of ⟨[Sum.inr 0, Sum.inr 1, Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 2], by decide⟩ =
      of ⟨[Sum.inr 0, Sum.inr 2, Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 1], by decide⟩ :=
    of_eq_of_tcPair (by decide)
  have e8 : of ⟨[Sum.inr 2, Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inl 2, Sum.inr 1], by decide⟩ =
      of ⟨[Sum.inr 2, Sum.inr 0, Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 1], by decide⟩ :=
    of_eq_of_riPair (by decide)
  have e9 : of ⟨[Sum.inr 2, Sum.inr 0, Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 1], by decide⟩ =
      of ⟨[Sum.inr 2, Sum.inr 1, Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0], by decide⟩ :=
    of_eq_of_tcPair (by decide)
  have e10 : of ⟨[Sum.inr 1, Sum.inr 2, Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0], by decide⟩ =
      of ⟨[Sum.inr 2, Sum.inr 1, Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0], by decide⟩ :=
    of_eq_of_tcPair (by decide)
  have e11 : of ⟨[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 2, Sum.inr 0, Sum.inr 1], by decide⟩ =
      of ⟨[Sum.inl 0, Sum.inl 1, Sum.inr 2, Sum.inl 2, Sum.inr 0, Sum.inr 1], by decide⟩ :=
    of_eq_of_riPair (by decide)
  have e12 : of ⟨[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 1, Sum.inr 0, Sum.inr 2], by decide⟩ =
      of ⟨[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 2, Sum.inr 0, Sum.inr 1], by decide⟩ :=
    of_eq_of_tcPair (by decide)
  have e13 : of ⟨[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0, Sum.inr 1, Sum.inr 2], by decide⟩ =
      of ⟨[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 1, Sum.inr 0, Sum.inr 2], by decide⟩ :=
    of_eq_of_tcPair (by decide)
  have e14 : of ⟨[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0, Sum.inr 1, Sum.inr 2], by decide⟩ =
      of ⟨[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0, Sum.inr 2, Sum.inr 1], by decide⟩ :=
    of_eq_of_tcPair (by decide)
  have e15 : of ⟨[Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 2, Sum.inr 1, Sum.inl 2], by decide⟩ =
      of ⟨[Sum.inl 0, Sum.inl 1, Sum.inr 1, Sum.inr 2, Sum.inr 0, Sum.inl 2], by decide⟩ :=
    of_eq_of_tcPair (by decide)
  have e16 : of ⟨[Sum.inl 0, Sum.inr 2, Sum.inl 1, Sum.inr 1, Sum.inl 2, Sum.inr 0], by decide⟩ =
      of ⟨[Sum.inl 0, Sum.inr 2, Sum.inr 1, Sum.inl 1, Sum.inl 2, Sum.inr 0], by decide⟩ :=
    of_eq_of_riPair (by decide)
  have e17 : of ⟨[Sum.inr 2, Sum.inl 0, Sum.inl 1, Sum.inr 1, Sum.inr 0, Sum.inl 2], by decide⟩ =
      of ⟨[Sum.inr 2, Sum.inl 0, Sum.inr 1, Sum.inl 1, Sum.inr 0, Sum.inl 2], by decide⟩ :=
    of_eq_of_riPair (by decide)
  have e18 : of ⟨[Sum.inr 2, Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1, Sum.inl 2], by decide⟩ =
      of ⟨[Sum.inr 2, Sum.inr 0, Sum.inl 0, Sum.inl 1, Sum.inr 1, Sum.inl 2], by decide⟩ :=
    of_eq_of_riPair (by decide)
  have e19 : of ⟨[Sum.inr 1, Sum.inl 0, Sum.inr 0, Sum.inr 2, Sum.inl 1, Sum.inl 2], by decide⟩ =
      of ⟨[Sum.inr 2, Sum.inl 0, Sum.inr 0, Sum.inr 1, Sum.inl 1, Sum.inl 2], by decide⟩ :=
    of_eq_of_tcPair (by decide)
  have e20 : of ⟨[Sum.inr 2, Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1, Sum.inl 2], by decide⟩ =
      of ⟨[Sum.inr 2, Sum.inl 0, Sum.inr 0, Sum.inr 1, Sum.inl 1, Sum.inl 2], by decide⟩ :=
    of_eq_of_riPair (by decide)
  have e21 : of ⟨[Sum.inr 2, Sum.inr 0, Sum.inl 0, Sum.inl 1, Sum.inr 1, Sum.inl 2], by decide⟩ =
      of ⟨[Sum.inr 2, Sum.inr 1, Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inl 2], by decide⟩ :=
    of_eq_of_tcPair (by decide)
  have e22 : of ⟨[Sum.inr 1, Sum.inl 0, Sum.inr 2, Sum.inl 1, Sum.inl 2, Sum.inr 0], by decide⟩ =
      of ⟨[Sum.inr 2, Sum.inl 0, Sum.inr 1, Sum.inl 1, Sum.inl 2, Sum.inr 0], by decide⟩ :=
    of_eq_of_tcPair (by decide)
  have e23 : of ⟨[Sum.inr 2, Sum.inl 0, Sum.inl 1, Sum.inr 1, Sum.inl 2, Sum.inr 0], by decide⟩ =
      of ⟨[Sum.inr 2, Sum.inl 0, Sum.inr 1, Sum.inl 1, Sum.inl 2, Sum.inr 0], by decide⟩ :=
    of_eq_of_riPair (by decide)
  have e24 : of ⟨[Sum.inr 2, Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inl 2, Sum.inr 1], by decide⟩ =
      of ⟨[Sum.inr 2, Sum.inl 0, Sum.inl 1, Sum.inr 1, Sum.inl 2, Sum.inr 0], by decide⟩ :=
    of_eq_of_tcPair (by decide)
  have e25 : of ⟨[Sum.inl 0, Sum.inr 2, Sum.inl 1, Sum.inr 1, Sum.inr 0, Sum.inl 2], by decide⟩ =
      of ⟨[Sum.inl 0, Sum.inr 2, Sum.inr 1, Sum.inl 1, Sum.inr 0, Sum.inl 2], by decide⟩ :=
    of_eq_of_riPair (by decide)
  have e26 : of ⟨[Sum.inl 0, Sum.inr 1, Sum.inr 0, Sum.inl 1, Sum.inl 2, Sum.inr 2], by decide⟩ =
      of ⟨[Sum.inl 0, Sum.inr 2, Sum.inr 0, Sum.inl 1, Sum.inl 2, Sum.inr 1], by decide⟩ :=
    of_eq_of_tcPair (by decide)
  have e27 : of ⟨[Sum.inl 0, Sum.inr 2, Sum.inr 0, Sum.inl 1, Sum.inr 1, Sum.inl 2], by decide⟩ =
      of ⟨[Sum.inl 0, Sum.inr 2, Sum.inr 0, Sum.inr 1, Sum.inl 1, Sum.inl 2], by decide⟩ :=
    of_eq_of_riPair (by decide)
  have e28 : of ⟨[Sum.inl 0, Sum.inr 1, Sum.inr 0, Sum.inr 2, Sum.inl 1, Sum.inl 2], by decide⟩ =
      of ⟨[Sum.inl 0, Sum.inr 2, Sum.inr 0, Sum.inr 1, Sum.inl 1, Sum.inl 2], by decide⟩ :=
    of_eq_of_tcPair (by decide)
  have e29 : of ⟨[Sum.inl 0, Sum.inr 1, Sum.inl 1, Sum.inl 2, Sum.inr 2, Sum.inr 0], by decide⟩ =
      of ⟨[Sum.inl 0, Sum.inr 2, Sum.inl 1, Sum.inl 2, Sum.inr 1, Sum.inr 0], by decide⟩ :=
    of_eq_of_tcPair (by decide)
  have e30 : of ⟨[Sum.inl 0, Sum.inr 1, Sum.inl 1, Sum.inl 2, Sum.inr 0, Sum.inr 2], by decide⟩ =
      of ⟨[Sum.inl 0, Sum.inr 2, Sum.inl 1, Sum.inl 2, Sum.inr 0, Sum.inr 1], by decide⟩ :=
    of_eq_of_tcPair (by decide)
  have e31 : of ⟨[Sum.inr 0, Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 1, Sum.inr 2], by decide⟩ =
      of ⟨[Sum.inr 1, Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0, Sum.inr 2], by decide⟩ :=
    of_eq_of_tcPair (by decide)
  have e32 : of ⟨[Sum.inr 0, Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 1, Sum.inr 2], by decide⟩ =
      of ⟨[Sum.inr 0, Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 2, Sum.inr 1], by decide⟩ :=
    of_eq_of_tcPair (by decide)
  have e33 : of ⟨[Sum.inr 0, Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 2, Sum.inr 1], by decide⟩ =
      of ⟨[Sum.inr 1, Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 2, Sum.inr 0], by decide⟩ :=
    of_eq_of_tcPair (by decide)
  have e34 : of ⟨[Sum.inr 1, Sum.inl 0, Sum.inr 2, Sum.inr 0, Sum.inl 1, Sum.inl 2], by decide⟩ =
      of ⟨[Sum.inr 2, Sum.inl 0, Sum.inr 1, Sum.inr 0, Sum.inl 1, Sum.inl 2], by decide⟩ :=
    of_eq_of_tcPair (by decide)
  have k1 := sum_sixTerms_eq_zero
    (D := ⟨[Sum.inr 1, Sum.inr 2, Sum.inl 0, Sum.inr 3,
      Sum.inr 0, Sum.inl 1, Sum.inl 2, Sum.inl 3], by decide⟩)
    (a := 2) (b := 3) (c := 0) (by decide)
  have s1 : sixTerms [Sum.inr 1, Sum.inr 2, Sum.inl 0, Sum.inr 3,
      Sum.inr 0, Sum.inl 1, Sum.inl 2, Sum.inl 3] 2 3 0 =
      [(1, ⟨[Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inl 0, Sum.inl 1, Sum.inl 2], by decide⟩),
        (1, ⟨[Sum.inr 1, Sum.inr 2, Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inl 2], by decide⟩),
        (1, ⟨[Sum.inr 1, Sum.inl 0, Sum.inr 2, Sum.inr 0, Sum.inl 1, Sum.inl 2], by decide⟩),
        (-1, ⟨[Sum.inr 0, Sum.inr 2, Sum.inr 1, Sum.inl 0, Sum.inl 1, Sum.inl 2], by decide⟩),
        (-1, ⟨[Sum.inr 1, Sum.inl 0, Sum.inr 2, Sum.inr 0, Sum.inl 1, Sum.inl 2], by decide⟩),
        (-1, ⟨[Sum.inr 1, Sum.inl 0, Sum.inr 0, Sum.inr 2, Sum.inl 1, Sum.inl 2], by decide⟩)] := by
    decide
  rw [s1] at k1
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one,
    Int.cast_neg, one_smul, neg_smul] at k1
  have k2 := sum_sixTerms_eq_zero
    (D := ⟨[Sum.inr 1, Sum.inr 2, Sum.inl 0, Sum.inl 1,
      Sum.inl 2, Sum.inl 3, Sum.inr 3, Sum.inr 0], by decide⟩)
    (a := 2) (b := 3) (c := 0) (by decide)
  have s2 : sixTerms [Sum.inr 1, Sum.inr 2, Sum.inl 0, Sum.inl 1,
      Sum.inl 2, Sum.inl 3, Sum.inr 3, Sum.inr 0] 2 3 0 =
      [(1, ⟨[Sum.inr 0, Sum.inr 1, Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 2], by decide⟩),
        (1, ⟨[Sum.inr 1, Sum.inr 2, Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0], by decide⟩),
        (1, ⟨[Sum.inr 1, Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 2, Sum.inr 0], by decide⟩),
        (-1, ⟨[Sum.inr 0, Sum.inr 2, Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 1], by decide⟩),
        (-1, ⟨[Sum.inr 1, Sum.inl 0, Sum.inr 2, Sum.inl 1, Sum.inl 2, Sum.inr 0], by decide⟩),
        (-1, ⟨[Sum.inr 1, Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0, Sum.inr 2], by decide⟩)] := by
    decide
  rw [s2] at k2
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one,
    Int.cast_neg, one_smul, neg_smul] at k2
  have k3 := sum_sixTerms_eq_zero
    (D := ⟨[Sum.inr 1, Sum.inr 3, Sum.inr 2, Sum.inl 0,
      Sum.inl 1, Sum.inl 2, Sum.inr 0, Sum.inl 3], by decide⟩)
    (a := 0) (b := 1) (c := 3) (by decide)
  have s3 : sixTerms [Sum.inr 1, Sum.inr 3, Sum.inr 2, Sum.inl 0,
      Sum.inl 1, Sum.inl 2, Sum.inr 0, Sum.inl 3] 0 1 3 =
      [(1, ⟨[Sum.inr 1, Sum.inr 2, Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0], by decide⟩),
        (1, ⟨[Sum.inr 2, Sum.inr 1, Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inl 2], by decide⟩),
        (1, ⟨[Sum.inr 0, Sum.inr 2, Sum.inr 1, Sum.inl 0, Sum.inl 1, Sum.inl 2], by decide⟩),
        (-1, ⟨[Sum.inr 0, Sum.inr 2, Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 1], by decide⟩),
        (-1, ⟨[Sum.inr 2, Sum.inr 1, Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0], by decide⟩),
        (-1, ⟨[Sum.inr 2, Sum.inr 0, Sum.inr 1, Sum.inl 0, Sum.inl 1, Sum.inl 2], by decide⟩)] := by
    decide
  rw [s3] at k3
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one,
    Int.cast_neg, one_smul, neg_smul] at k3
  have k4 := sum_sixTerms_eq_zero
    (D := ⟨[Sum.inr 1, Sum.inl 0, Sum.inr 3, Sum.inl 1,
      Sum.inl 2, Sum.inl 3, Sum.inr 2, Sum.inr 0], by decide⟩)
    (a := 1) (b := 2) (c := 0) (by decide)
  have s4 : sixTerms [Sum.inr 1, Sum.inl 0, Sum.inr 3, Sum.inl 1,
      Sum.inl 2, Sum.inl 3, Sum.inr 2, Sum.inr 0] 1 2 0 =
      [(1, ⟨[Sum.inr 0, Sum.inr 2, Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 1], by decide⟩),
        (1, ⟨[Sum.inr 1, Sum.inl 0, Sum.inr 2, Sum.inl 1, Sum.inl 2, Sum.inr 0], by decide⟩),
        (1, ⟨[Sum.inl 0, Sum.inr 2, Sum.inl 1, Sum.inl 2, Sum.inr 1, Sum.inr 0], by decide⟩),
        (-1, ⟨[Sum.inr 1, Sum.inr 2, Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0], by decide⟩),
        (-1, ⟨[Sum.inl 0, Sum.inr 1, Sum.inr 2, Sum.inl 1, Sum.inl 2, Sum.inr 0], by decide⟩),
        (-1, ⟨[Sum.inl 0, Sum.inr 2, Sum.inl 1, Sum.inl 2, Sum.inr 0, Sum.inr 1], by decide⟩)] := by
    decide
  rw [s4] at k4
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one,
    Int.cast_neg, one_smul, neg_smul] at k4
  have k5 := sum_sixTerms_eq_zero
    (D := ⟨[Sum.inl 0, Sum.inr 2, Sum.inr 3, Sum.inl 1,
      Sum.inl 2, Sum.inr 1, Sum.inl 3, Sum.inr 0], by decide⟩)
    (a := 1) (b := 2) (c := 3) (by decide)
  have s5 : sixTerms [Sum.inl 0, Sum.inr 2, Sum.inr 3, Sum.inl 1,
      Sum.inl 2, Sum.inr 1, Sum.inl 3, Sum.inr 0] 1 2 3 =
      [(1, ⟨[Sum.inl 0, Sum.inr 2, Sum.inl 1, Sum.inl 2, Sum.inr 1, Sum.inr 0], by decide⟩),
        (1, ⟨[Sum.inl 0, Sum.inr 2, Sum.inl 1, Sum.inr 1, Sum.inl 2, Sum.inr 0], by decide⟩),
        (1, ⟨[Sum.inl 0, Sum.inr 1, Sum.inr 2, Sum.inl 1, Sum.inl 2, Sum.inr 0], by decide⟩),
        (-1, ⟨[Sum.inl 0, Sum.inr 1, Sum.inl 1, Sum.inl 2, Sum.inr 2, Sum.inr 0], by decide⟩),
        (-1, ⟨[Sum.inl 0, Sum.inr 2, Sum.inl 1, Sum.inl 2, Sum.inr 1, Sum.inr 0], by decide⟩),
        (-1, ⟨[Sum.inl 0, Sum.inr 2, Sum.inr 1, Sum.inl 1, Sum.inl 2, Sum.inr 0], by decide⟩)] := by
    decide
  rw [s5] at k5
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one,
    Int.cast_neg, one_smul, neg_smul] at k5
  have k6 := sum_sixTerms_eq_zero
    (D := ⟨[Sum.inl 0, Sum.inr 2, Sum.inl 1, Sum.inl 2,
      Sum.inl 3, Sum.inr 0, Sum.inr 3, Sum.inr 1], by decide⟩)
    (a := 2) (b := 3) (c := 1) (by decide)
  have s6 : sixTerms [Sum.inl 0, Sum.inr 2, Sum.inl 1, Sum.inl 2,
      Sum.inl 3, Sum.inr 0, Sum.inr 3, Sum.inr 1] 2 3 1 =
      [(1, ⟨[Sum.inl 0, Sum.inr 1, Sum.inl 1, Sum.inl 2, Sum.inr 0, Sum.inr 2], by decide⟩),
        (1, ⟨[Sum.inl 0, Sum.inr 2, Sum.inl 1, Sum.inl 2, Sum.inr 0, Sum.inr 1], by decide⟩),
        (1, ⟨[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0, Sum.inr 2, Sum.inr 1], by decide⟩),
        (-1, ⟨[Sum.inl 0, Sum.inr 2, Sum.inl 1, Sum.inl 2, Sum.inr 0, Sum.inr 1], by decide⟩),
        (-1, ⟨[Sum.inl 0, Sum.inl 1, Sum.inr 2, Sum.inl 2, Sum.inr 0, Sum.inr 1], by decide⟩),
        (-1, ⟨[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0, Sum.inr 1, Sum.inr 2], by decide⟩)] := by
    decide
  rw [s6] at k6
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one,
    Int.cast_neg, one_smul, neg_smul] at k6
  have k7 := sum_sixTerms_eq_zero
    (D := ⟨[Sum.inl 0, Sum.inr 2, Sum.inr 3, Sum.inr 0,
      Sum.inl 1, Sum.inl 2, Sum.inr 1, Sum.inl 3], by decide⟩)
    (a := 1) (b := 2) (c := 3) (by decide)
  have s7 : sixTerms [Sum.inl 0, Sum.inr 2, Sum.inr 3, Sum.inr 0,
      Sum.inl 1, Sum.inl 2, Sum.inr 1, Sum.inl 3] 1 2 3 =
      [(1, ⟨[Sum.inl 0, Sum.inr 2, Sum.inr 0, Sum.inl 1, Sum.inl 2, Sum.inr 1], by decide⟩),
        (1, ⟨[Sum.inl 0, Sum.inr 2, Sum.inr 0, Sum.inl 1, Sum.inr 1, Sum.inl 2], by decide⟩),
        (1, ⟨[Sum.inl 0, Sum.inr 1, Sum.inr 2, Sum.inr 0, Sum.inl 1, Sum.inl 2], by decide⟩),
        (-1, ⟨[Sum.inl 0, Sum.inr 1, Sum.inr 0, Sum.inl 1, Sum.inl 2, Sum.inr 2], by decide⟩),
        (-1, ⟨[Sum.inl 0, Sum.inr 2, Sum.inr 0, Sum.inl 1, Sum.inl 2, Sum.inr 1], by decide⟩),
        (-1, ⟨[Sum.inl 0, Sum.inr 2, Sum.inr 1, Sum.inr 0, Sum.inl 1, Sum.inl 2], by decide⟩)] := by
    decide
  rw [s7] at k7
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one,
    Int.cast_neg, one_smul, neg_smul] at k7
  have k8 := sum_sixTerms_eq_zero
    (D := ⟨[Sum.inl 0, Sum.inl 1, Sum.inr 3, Sum.inr 0,
      Sum.inl 2, Sum.inl 3, Sum.inr 1, Sum.inr 2], by decide⟩)
    (a := 0) (b := 1) (c := 2) (by decide)
  have s8 : sixTerms [Sum.inl 0, Sum.inl 1, Sum.inr 3, Sum.inr 0,
      Sum.inl 2, Sum.inl 3, Sum.inr 1, Sum.inr 2] 0 1 2 =
      [(1, ⟨[Sum.inl 0, Sum.inl 1, Sum.inr 2, Sum.inr 0, Sum.inl 2, Sum.inr 1], by decide⟩),
        (1, ⟨[Sum.inl 0, Sum.inr 2, Sum.inr 0, Sum.inl 1, Sum.inl 2, Sum.inr 1], by decide⟩),
        (1, ⟨[Sum.inl 0, Sum.inr 2, Sum.inl 1, Sum.inl 2, Sum.inr 0, Sum.inr 1], by decide⟩),
        (-1, ⟨[Sum.inl 0, Sum.inl 1, Sum.inr 2, Sum.inr 1, Sum.inl 2, Sum.inr 0], by decide⟩),
        (-1, ⟨[Sum.inl 0, Sum.inr 2, Sum.inl 1, Sum.inr 0, Sum.inl 2, Sum.inr 1], by decide⟩),
        (-1, ⟨[Sum.inl 0, Sum.inr 2, Sum.inl 1, Sum.inl 2, Sum.inr 1, Sum.inr 0], by decide⟩)] := by
    decide
  rw [s8] at k8
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one,
    Int.cast_neg, one_smul, neg_smul] at k8
  have k9 := sum_sixTerms_eq_zero
    (D := ⟨[Sum.inl 0, Sum.inl 1, Sum.inr 2, Sum.inr 1,
      Sum.inr 3, Sum.inl 2, Sum.inr 0, Sum.inl 3], by decide⟩)
    (a := 0) (b := 1) (c := 3) (by decide)
  have s9 : sixTerms [Sum.inl 0, Sum.inl 1, Sum.inr 2, Sum.inr 1,
      Sum.inr 3, Sum.inl 2, Sum.inr 0, Sum.inl 3] 0 1 3 =
      [(1, ⟨[Sum.inl 0, Sum.inl 1, Sum.inr 2, Sum.inr 1, Sum.inl 2, Sum.inr 0], by decide⟩),
        (1, ⟨[Sum.inl 0, Sum.inr 1, Sum.inr 2, Sum.inl 1, Sum.inr 0, Sum.inl 2], by decide⟩),
        (1, ⟨[Sum.inl 0, Sum.inr 1, Sum.inr 0, Sum.inr 2, Sum.inl 1, Sum.inl 2], by decide⟩),
        (-1, ⟨[Sum.inl 0, Sum.inl 1, Sum.inr 2, Sum.inr 0, Sum.inl 2, Sum.inr 1], by decide⟩),
        (-1, ⟨[Sum.inl 0, Sum.inr 1, Sum.inr 2, Sum.inl 1, Sum.inl 2, Sum.inr 0], by decide⟩),
        (-1, ⟨[Sum.inl 0, Sum.inr 1, Sum.inr 2, Sum.inr 0, Sum.inl 1, Sum.inl 2], by decide⟩)] := by
    decide
  rw [s9] at k9
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one,
    Int.cast_neg, one_smul, neg_smul] at k9
  have k10 := sum_sixTerms_eq_zero
    (D := ⟨[Sum.inl 0, Sum.inr 2, Sum.inr 3, Sum.inl 1,
      Sum.inl 2, Sum.inr 0, Sum.inr 1, Sum.inl 3], by decide⟩)
    (a := 1) (b := 2) (c := 3) (by decide)
  have s10 : sixTerms [Sum.inl 0, Sum.inr 2, Sum.inr 3, Sum.inl 1,
      Sum.inl 2, Sum.inr 0, Sum.inr 1, Sum.inl 3] 1 2 3 =
      [(1, ⟨[Sum.inl 0, Sum.inr 2, Sum.inl 1, Sum.inl 2, Sum.inr 0, Sum.inr 1], by decide⟩),
        (1, ⟨[Sum.inl 0, Sum.inr 2, Sum.inl 1, Sum.inr 0, Sum.inr 1, Sum.inl 2], by decide⟩),
        (1, ⟨[Sum.inl 0, Sum.inr 1, Sum.inr 2, Sum.inl 1, Sum.inr 0, Sum.inl 2], by decide⟩),
        (-1, ⟨[Sum.inl 0, Sum.inr 1, Sum.inl 1, Sum.inl 2, Sum.inr 0, Sum.inr 2], by decide⟩),
        (-1, ⟨[Sum.inl 0, Sum.inr 2, Sum.inl 1, Sum.inr 0, Sum.inl 2, Sum.inr 1], by decide⟩),
        (-1, ⟨[Sum.inl 0, Sum.inr 2, Sum.inr 1, Sum.inl 1, Sum.inr 0, Sum.inl 2], by decide⟩)] := by
    decide
  rw [s10] at k10
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one,
    Int.cast_neg, one_smul, neg_smul] at k10
  have k11 := sum_sixTerms_eq_zero
    (D := ⟨[Sum.inl 0, Sum.inr 2, Sum.inl 1, Sum.inr 3,
      Sum.inr 1, Sum.inr 0, Sum.inl 2, Sum.inl 3], by decide⟩)
    (a := 2) (b := 3) (c := 1) (by decide)
  have s11 : sixTerms [Sum.inl 0, Sum.inr 2, Sum.inl 1, Sum.inr 3,
      Sum.inr 1, Sum.inr 0, Sum.inl 2, Sum.inl 3] 2 3 1 =
      [(1, ⟨[Sum.inl 0, Sum.inr 1, Sum.inr 2, Sum.inr 0, Sum.inl 1, Sum.inl 2], by decide⟩),
        (1, ⟨[Sum.inl 0, Sum.inr 2, Sum.inl 1, Sum.inr 1, Sum.inr 0, Sum.inl 2], by decide⟩),
        (1, ⟨[Sum.inl 0, Sum.inl 1, Sum.inr 2, Sum.inr 1, Sum.inr 0, Sum.inl 2], by decide⟩),
        (-1, ⟨[Sum.inl 0, Sum.inr 2, Sum.inr 1, Sum.inr 0, Sum.inl 1, Sum.inl 2], by decide⟩),
        (-1, ⟨[Sum.inl 0, Sum.inl 1, Sum.inr 2, Sum.inr 1, Sum.inr 0, Sum.inl 2], by decide⟩),
        (-1, ⟨[Sum.inl 0, Sum.inl 1, Sum.inr 1, Sum.inr 2, Sum.inr 0, Sum.inl 2], by decide⟩)] := by
    decide
  rw [s11] at k11
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one,
    Int.cast_neg, one_smul, neg_smul] at k11
  have k12 := sum_sixTerms_eq_zero
    (D := ⟨[Sum.inr 3, Sum.inr 1, Sum.inl 0, Sum.inl 1,
      Sum.inl 2, Sum.inr 2, Sum.inr 0, Sum.inl 3], by decide⟩)
    (a := 1) (b := 2) (c := 0) (by decide)
  have s12 : sixTerms [Sum.inr 3, Sum.inr 1, Sum.inl 0, Sum.inl 1,
      Sum.inl 2, Sum.inr 2, Sum.inr 0, Sum.inl 3] 1 2 0 =
      [(1, ⟨[Sum.inr 2, Sum.inr 0, Sum.inl 0, Sum.inl 1, Sum.inr 1, Sum.inl 2], by decide⟩),
        (1, ⟨[Sum.inr 2, Sum.inr 1, Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inl 2], by decide⟩),
        (1, ⟨[Sum.inr 2, Sum.inl 0, Sum.inl 1, Sum.inr 1, Sum.inr 0, Sum.inl 2], by decide⟩),
        (-1, ⟨[Sum.inr 2, Sum.inr 1, Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inl 2], by decide⟩),
        (-1, ⟨[Sum.inr 2, Sum.inl 0, Sum.inr 1, Sum.inl 1, Sum.inr 0, Sum.inl 2], by decide⟩),
        (-1, ⟨[Sum.inr 2, Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1, Sum.inl 2], by decide⟩)] := by
    decide
  rw [s12] at k12
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one,
    Int.cast_neg, one_smul, neg_smul] at k12
  have k13 := sum_sixTerms_eq_zero
    (D := ⟨[Sum.inr 2, Sum.inl 0, Sum.inl 1, Sum.inr 3,
      Sum.inr 0, Sum.inr 1, Sum.inl 2, Sum.inl 3], by decide⟩)
    (a := 2) (b := 3) (c := 0) (by decide)
  have s13 : sixTerms [Sum.inr 2, Sum.inl 0, Sum.inl 1, Sum.inr 3,
      Sum.inr 0, Sum.inr 1, Sum.inl 2, Sum.inl 3] 2 3 0 =
      [(1, ⟨[Sum.inr 1, Sum.inl 0, Sum.inr 2, Sum.inr 0, Sum.inl 1, Sum.inl 2], by decide⟩),
        (1, ⟨[Sum.inr 2, Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1, Sum.inl 2], by decide⟩),
        (1, ⟨[Sum.inl 0, Sum.inl 1, Sum.inr 2, Sum.inr 0, Sum.inr 1, Sum.inl 2], by decide⟩),
        (-1, ⟨[Sum.inr 2, Sum.inl 0, Sum.inr 1, Sum.inr 0, Sum.inl 1, Sum.inl 2], by decide⟩),
        (-1, ⟨[Sum.inl 0, Sum.inr 2, Sum.inl 1, Sum.inr 0, Sum.inr 1, Sum.inl 2], by decide⟩),
        (-1, ⟨[Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 2, Sum.inr 1, Sum.inl 2], by decide⟩)] := by
    decide
  rw [s13] at k13
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one,
    Int.cast_neg, one_smul, neg_smul] at k13
  linear_combination (norm := module) (1 / 6 : ℚ) • e1 - (1 / 6 : ℚ) • e2 + (1 / 3 : ℚ) • e3
    - (1 / 3 : ℚ) • e4 - (1 / 3 : ℚ) • e5 - (1 : ℚ) • e6 + (2 / 3 : ℚ) • e7 - (1 : ℚ) • e8
    - (1 : ℚ) • e9 + (2 / 3 : ℚ) • e10 + (1 / 6 : ℚ) • e11 + (1 / 6 : ℚ) • e12 + (1 / 6 : ℚ) • e13
    - (1 / 6 : ℚ) • e14 - (1 / 2 : ℚ) • e15 + (1 / 6 : ℚ) • e16 - (1 / 2 : ℚ) • e17
    + (5 / 6 : ℚ) • e18 - (1 / 6 : ℚ) • e19 + (1 / 6 : ℚ) • e20 + (1 / 3 : ℚ) • e21
    - (1 : ℚ) • e22 + (1 : ℚ) • e23 + (1 : ℚ) • e24 - (1 / 2 : ℚ) • e25 - (1 / 2 : ℚ) • e26
    - (1 / 2 : ℚ) • e27 + (1 / 2 : ℚ) • e28 - (1 / 6 : ℚ) • e29 + (2 / 3 : ℚ) • e30
    + (2 / 3 : ℚ) • e31 - (2 / 3 : ℚ) • e32 - (2 / 3 : ℚ) • e33 + (1 / 2 : ℚ) • e34
    - (1 / 6 : ℚ) • k1 - (2 / 3 : ℚ) • k2 + (1 / 3 : ℚ) • k3 + (1 / 3 : ℚ) • k4 - (1 / 6 : ℚ) • k5
    - (1 / 6 : ℚ) • k6 - (1 / 2 : ℚ) • k7 + (1 / 2 : ℚ) • k8 - (1 / 2 : ℚ) • k9
    + (1 / 2 : ℚ) • k10 + (1 / 2 : ℚ) • k11 + (1 / 2 : ℚ) • k12 - (1 / 2 : ℚ) • k13

end ArrowSpace

end WKnot
