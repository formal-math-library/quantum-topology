/-
The normal form of the abelian 3-cocycles on the cyclic group of order four.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# Abelian 3-cocycles on the cyclic group of order four

A pointed braided fusion category whose simple objects form the cyclic group of order four is
described by an abelian 3-cocycle `(ω, c)` on `ℤ/4`: the scalars `ω(s, t, u)` of the associator
and the scalars `c(s, t)` of the braiding, subject to the pentagon equation and to the hexagon
equations of the braiding and of its inverse.  Rescaling the chosen isomorphisms
`s ⊗ t ≅ s + t` by scalars `γ(s, t)` changes the pair by a coboundary.

This file shows that every such pair with `ω(s, 0, u)` trivial is carried by an explicit gauge
to the pair

* `ω(s, t, u) = κ ^ 4` if `s` is odd and `t + u ≥ 4`, and trivial otherwise,
* `c(s, t) = κ ^ (s t)`,

computed on the representatives `0, 1, 2, 3`, where `κ = c(1, 1)` satisfies `κ ^ 8 = 1`.

* `TensorCat.Sixteen.cyclicGauge`, `TensorCat.Sixteen.cyclicGauge_spec`: the gauge and the
  statement for values in an additive abelian group.
* `TensorCat.Sixteen.exists_gauge_cyclic`: the statement for values in a multiplicative
  abelian group.

The proof expresses all values of `ω` and `c` through `ω(1, 1, x)`, `ω(1, 2, x)` and `κ` by
solving the equations one value at a time, and then checks the sixty-four values of the gauged
associator and the sixteen values of the gauged braiding.
-/

namespace TensorCat.Sixteen

section Additive

variable {A : Type*} [AddCommGroup A]

/-- The elements of `ℤ/4`. -/
theorem zmod_four_cases (x : ZMod 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  revert x
  decide

/-- The gauge carrying a normalised abelian 3-cocycle `(ω, c)` on `ℤ/4`, with values in an
additive abelian group, to its normal form: a function of the two labels that vanishes when
one of them is `0` or the first one is `1`. -/
def cyclicGauge (ω : ZMod 4 → ZMod 4 → ZMod 4 → A) (c : ZMod 4 → ZMod 4 → A) (s t : ZMod 4) :
    A :=
  match s.val, t.val with
  | 2, 1 => -ω 1 1 1
  | 2, 2 => -ω 1 1 2
  | 2, 3 => -ω 1 1 3 + (4 : ℤ) • c 1 1
  | 3, 1 => -ω 1 1 1 - ω 1 2 1
  | 3, 2 => -ω 1 1 2 - ω 1 2 2 + (4 : ℤ) • c 1 1
  | 3, 3 => -ω 1 1 3 - ω 1 2 3
  | _, _ => 0

/-- The gauge of an abelian 3-cocycle on `ℤ/4` is trivial on the pairs `(0, s)`. -/
theorem cyclicGauge_zero_left (ω : ZMod 4 → ZMod 4 → ZMod 4 → A) (c : ZMod 4 → ZMod 4 → A)
    (s : ZMod 4) : cyclicGauge ω c 0 s = 0 := by
  rcases zmod_four_cases s with rfl | rfl | rfl | rfl <;> rfl

/-- The gauge of an abelian 3-cocycle on `ℤ/4` is trivial on the pairs `(s, 0)`. -/
theorem cyclicGauge_zero_right (ω : ZMod 4 → ZMod 4 → ZMod 4 → A) (c : ZMod 4 → ZMod 4 → A)
    (s : ZMod 4) : cyclicGauge ω c s 0 = 0 := by
  rcases zmod_four_cases s with rfl | rfl | rfl | rfl <;> rfl

/-- **Normal form of the abelian 3-cocycles on `ℤ/4`**, additively.  Let `ω` and `c` take
values in an additive abelian group and satisfy the normalisation `ω(s, 0, u) = 0`, the
pentagon equation `hP`, the hexagon equation `hH` and the hexagon equation `hH'` for the
inverse braiding `(s, t) ↦ -c(t, s)`, and put `κ = c(1, 1)`.  Then `8 κ = 0`, and adding the
coboundary of `cyclicGauge ω c` turns `ω(s, t, u)` into `4 κ` if `s` is odd and `t + u ≥ 4`
(on the representatives `0, 1, 2, 3`) and into `0` otherwise, and `c(s, t)` into `(s t) κ`. -/
theorem cyclicGauge_spec (ω : ZMod 4 → ZMod 4 → ZMod 4 → A) (c : ZMod 4 → ZMod 4 → A)
    (hN : ∀ s u, ω s 0 u = 0)
    (hP : ∀ s t u w, ω (s + t) u w + ω s t (u + w) = ω s t u + ω s (t + u) w + ω t u w)
    (hH : ∀ s t u, ω s t u + c s (t + u) + ω t u s = c s t + ω t s u + c s u)
    (hH' : ∀ s t u, ω s t u + -c (t + u) s + ω t u s = -c t s + ω t s u + -c u s) :
    8 • c 1 1 = 0 ∧
      (∀ s t u, cyclicGauge ω c s t + cyclicGauge ω c (s + t) u + -cyclicGauge ω c t u +
          -cyclicGauge ω c s (t + u) + ω s t u =
        if Odd s.val ∧ 4 ≤ t.val + u.val then 4 • c 1 1 else 0) ∧
      ∀ s t, cyclicGauge ω c s t + -cyclicGauge ω c t s + c s t = (s.val * t.val) • c 1 1 := by
  -- all values in terms of `ω 1 1 x`, `ω 1 2 x` and `c 1 1`
  have nw0_0_0 : ω 0 0 0 = 0 := hN 0 0
  have nw0_0_1 : ω 0 0 1 = 0 := hN 0 1
  have nw0_0_2 : ω 0 0 2 = 0 := hN 0 2
  have nw0_0_3 : ω 0 0 3 = 0 := hN 0 3
  have nw1_0_0 : ω 1 0 0 = 0 := hN 1 0
  have nw1_0_1 : ω 1 0 1 = 0 := hN 1 1
  have nw1_0_2 : ω 1 0 2 = 0 := hN 1 2
  have nw1_0_3 : ω 1 0 3 = 0 := hN 1 3
  have nw2_0_0 : ω 2 0 0 = 0 := hN 2 0
  have nw2_0_1 : ω 2 0 1 = 0 := hN 2 1
  have nw2_0_2 : ω 2 0 2 = 0 := hN 2 2
  have nw2_0_3 : ω 2 0 3 = 0 := hN 2 3
  have nw3_0_0 : ω 3 0 0 = 0 := hN 3 0
  have nw3_0_1 : ω 3 0 1 = 0 := hN 3 1
  have nw3_0_2 : ω 3 0 2 = 0 := hN 3 2
  have nw3_0_3 : ω 3 0 3 = 0 := hN 3 3
  have iP_0_0_1_0 : ω 0 1 0 + ω 0 0 1 = ω 0 0 1 + ω 0 1 0 + ω 0 1 0 := hP 0 0 1 0
  have nw0_1_0 : ω 0 1 0 = 0 := by linear_combination (norm := abel1) -iP_0_0_1_0
  have iP_0_0_2_0 : ω 0 2 0 + ω 0 0 2 = ω 0 0 2 + ω 0 2 0 + ω 0 2 0 := hP 0 0 2 0
  have nw0_2_0 : ω 0 2 0 = 0 := by linear_combination (norm := abel1) -iP_0_0_2_0
  have iP_0_0_3_0 : ω 0 3 0 + ω 0 0 3 = ω 0 0 3 + ω 0 3 0 + ω 0 3 0 := hP 0 0 3 0
  have nw0_3_0 : ω 0 3 0 = 0 := by linear_combination (norm := abel1) -iP_0_0_3_0
  have iH1_0_0_0 : ω 0 0 0 + c 0 0 + ω 0 0 0 = c 0 0 + ω 0 0 0 + c 0 0 := hH 0 0 0
  have nc0_0 : c 0 0 = 0 := by linear_combination (norm := abel1) -iH1_0_0_0 + nw0_0_0
  have iH1_1_0_1 : ω 1 0 1 + c 1 1 + ω 0 1 1 = c 1 0 + ω 0 1 1 + c 1 1 := hH 1 0 1
  have nc1_0 : c 1 0 = 0 := by linear_combination (norm := abel1) -iH1_1_0_1 + nw1_0_1
  have iH2_1_0_1 : ω 1 0 1 + -c 1 1 + ω 0 1 1 = -c 0 1 + ω 0 1 1 + -c 1 1 := hH' 1 0 1
  have nc0_1 : c 0 1 = 0 := by linear_combination (norm := abel1) iH2_1_0_1 - nw1_0_1
  have iH1_2_0_2 : ω 2 0 2 + c 2 2 + ω 0 2 2 = c 2 0 + ω 0 2 2 + c 2 2 := hH 2 0 2
  have nc2_0 : c 2 0 = 0 := by linear_combination (norm := abel1) -iH1_2_0_2 + nw2_0_2
  have iH2_2_0_2 : ω 2 0 2 + -c 2 2 + ω 0 2 2 = -c 0 2 + ω 0 2 2 + -c 2 2 := hH' 2 0 2
  have nc0_2 : c 0 2 = 0 := by linear_combination (norm := abel1) iH2_2_0_2 - nw2_0_2
  have iH1_3_0_3 : ω 3 0 3 + c 3 3 + ω 0 3 3 = c 3 0 + ω 0 3 3 + c 3 3 := hH 3 0 3
  have nc3_0 : c 3 0 = 0 := by linear_combination (norm := abel1) -iH1_3_0_3 + nw3_0_3
  have iH2_3_0_3 : ω 3 0 3 + -c 3 3 + ω 0 3 3 = -c 0 3 + ω 0 3 3 + -c 3 3 := hH' 3 0 3
  have nc0_3 : c 0 3 = 0 := by linear_combination (norm := abel1) iH2_3_0_3 - nw3_0_3
  have iP_0_0_1_1 : ω 0 1 1 + ω 0 0 2 = ω 0 0 1 + ω 0 1 1 + ω 0 1 1 := hP 0 0 1 1
  have nw0_1_1 : ω 0 1 1 = 0 := by
    linear_combination (norm := abel1) -iP_0_0_1_1 - nw0_0_1 + nw0_0_2
  have iP_0_0_1_2 : ω 0 1 2 + ω 0 0 3 = ω 0 0 1 + ω 0 1 2 + ω 0 1 2 := hP 0 0 1 2
  have nw0_1_2 : ω 0 1 2 = 0 := by
    linear_combination (norm := abel1) -iP_0_0_1_2 - nw0_0_1 + nw0_0_3
  have iP_0_0_1_3 : ω 0 1 3 + ω 0 0 0 = ω 0 0 1 + ω 0 1 3 + ω 0 1 3 := hP 0 0 1 3
  have nw0_1_3 : ω 0 1 3 = 0 := by
    linear_combination (norm := abel1) -iP_0_0_1_3 + nw0_0_0 - nw0_0_1
  have iP_0_0_2_1 : ω 0 2 1 + ω 0 0 3 = ω 0 0 2 + ω 0 2 1 + ω 0 2 1 := hP 0 0 2 1
  have nw0_2_1 : ω 0 2 1 = 0 := by
    linear_combination (norm := abel1) -iP_0_0_2_1 - nw0_0_2 + nw0_0_3
  have iP_0_0_2_2 : ω 0 2 2 + ω 0 0 0 = ω 0 0 2 + ω 0 2 2 + ω 0 2 2 := hP 0 0 2 2
  have nw0_2_2 : ω 0 2 2 = 0 := by
    linear_combination (norm := abel1) -iP_0_0_2_2 + nw0_0_0 - nw0_0_2
  have iP_0_0_2_3 : ω 0 2 3 + ω 0 0 1 = ω 0 0 2 + ω 0 2 3 + ω 0 2 3 := hP 0 0 2 3
  have nw0_2_3 : ω 0 2 3 = 0 := by
    linear_combination (norm := abel1) -iP_0_0_2_3 + nw0_0_1 - nw0_0_2
  have iP_0_0_3_1 : ω 0 3 1 + ω 0 0 0 = ω 0 0 3 + ω 0 3 1 + ω 0 3 1 := hP 0 0 3 1
  have nw0_3_1 : ω 0 3 1 = 0 := by
    linear_combination (norm := abel1) -iP_0_0_3_1 + nw0_0_0 - nw0_0_3
  have iP_0_0_3_2 : ω 0 3 2 + ω 0 0 1 = ω 0 0 3 + ω 0 3 2 + ω 0 3 2 := hP 0 0 3 2
  have nw0_3_2 : ω 0 3 2 = 0 := by
    linear_combination (norm := abel1) -iP_0_0_3_2 + nw0_0_1 - nw0_0_3
  have iP_0_0_3_3 : ω 0 3 3 + ω 0 0 2 = ω 0 0 3 + ω 0 3 3 + ω 0 3 3 := hP 0 0 3 3
  have nw0_3_3 : ω 0 3 3 = 0 := by
    linear_combination (norm := abel1) -iP_0_0_3_3 + nw0_0_2 - nw0_0_3
  have iP_1_1_0_0 : ω 2 0 0 + ω 1 1 0 = ω 1 1 0 + ω 1 1 0 + ω 1 0 0 := hP 1 1 0 0
  have nw1_1_0 : ω 1 1 0 = 0 := by
    linear_combination (norm := abel1) -iP_1_1_0_0 - nw1_0_0 + nw2_0_0
  have iP_1_2_0_0 : ω 3 0 0 + ω 1 2 0 = ω 1 2 0 + ω 1 2 0 + ω 2 0 0 := hP 1 2 0 0
  have nw1_2_0 : ω 1 2 0 = 0 := by
    linear_combination (norm := abel1) -iP_1_2_0_0 - nw2_0_0 + nw3_0_0
  have iP_1_1_1_0 : ω 2 1 0 + ω 1 1 1 = ω 1 1 1 + ω 1 2 0 + ω 1 1 0 := hP 1 1 1 0
  have nw2_1_0 : ω 2 1 0 = 0 := by linear_combination (norm := abel1) iP_1_1_1_0 + nw1_1_0 + nw1_2_0
  have iP_1_3_0_0 : ω 0 0 0 + ω 1 3 0 = ω 1 3 0 + ω 1 3 0 + ω 3 0 0 := hP 1 3 0 0
  have nw1_3_0 : ω 1 3 0 = 0 := by
    linear_combination (norm := abel1) -iP_1_3_0_0 + nw0_0_0 - nw3_0_0
  have iP_1_1_2_0 : ω 2 2 0 + ω 1 1 2 = ω 1 1 2 + ω 1 3 0 + ω 1 2 0 := hP 1 1 2 0
  have nw2_2_0 : ω 2 2 0 = 0 := by linear_combination (norm := abel1) iP_1_1_2_0 + nw1_2_0 + nw1_3_0
  have iP_1_1_3_0 : ω 2 3 0 + ω 1 1 3 = ω 1 1 3 + ω 1 0 0 + ω 1 3 0 := hP 1 1 3 0
  have nw2_3_0 : ω 2 3 0 = 0 := by linear_combination (norm := abel1) iP_1_1_3_0 + nw1_0_0 + nw1_3_0
  have iP_1_2_1_0 : ω 3 1 0 + ω 1 2 1 = ω 1 2 1 + ω 1 3 0 + ω 2 1 0 := hP 1 2 1 0
  have nw3_1_0 : ω 3 1 0 = 0 := by linear_combination (norm := abel1) iP_1_2_1_0 + nw1_3_0 + nw2_1_0
  have iP_1_2_2_0 : ω 3 2 0 + ω 1 2 2 = ω 1 2 2 + ω 1 0 0 + ω 2 2 0 := hP 1 2 2 0
  have nw3_2_0 : ω 3 2 0 = 0 := by linear_combination (norm := abel1) iP_1_2_2_0 + nw1_0_0 + nw2_2_0
  have iP_1_2_3_0 : ω 3 3 0 + ω 1 2 3 = ω 1 2 3 + ω 1 1 0 + ω 2 3 0 := hP 1 2 3 0
  have nw3_3_0 : ω 3 3 0 = 0 := by linear_combination (norm := abel1) iP_1_2_3_0 + nw1_1_0 + nw2_3_0
  have iH1_1_1_1 : ω 1 1 1 + c 1 2 + ω 1 1 1 = c 1 1 + ω 1 1 1 + c 1 1 := hH 1 1 1
  have nc1_2 : c 1 2 = -ω 1 1 1 + (2 : ℤ) • c 1 1 := by linear_combination (norm := abel1) iH1_1_1_1
  have iH2_1_1_1 : ω 1 1 1 + -c 2 1 + ω 1 1 1 = -c 1 1 + ω 1 1 1 + -c 1 1 := hH' 1 1 1
  have nc2_1 : c 2 1 = ω 1 1 1 + (2 : ℤ) • c 1 1 := by linear_combination (norm := abel1) -iH2_1_1_1
  have iP_1_1_1_1 : ω 2 1 1 + ω 1 1 2 = ω 1 1 1 + ω 1 2 1 + ω 1 1 1 := hP 1 1 1 1
  have nw2_1_1 : ω 2 1 1 = (2 : ℤ) • ω 1 1 1 - ω 1 1 2 + ω 1 2 1 := by
    linear_combination (norm := abel1) iP_1_1_1_1
  have iH1_1_1_2 : ω 1 1 2 + c 1 3 + ω 1 2 1 = c 1 1 + ω 1 1 2 + c 1 2 := hH 1 1 2
  have nc1_3 : c 1 3 = -ω 1 1 1 - ω 1 2 1 + (3 : ℤ) • c 1 1 := by
    linear_combination (norm := abel1) iH1_1_1_2 + nc1_2
  have iH2_1_1_2 : ω 1 1 2 + -c 3 1 + ω 1 2 1 = -c 1 1 + ω 1 1 2 + -c 2 1 := hH' 1 1 2
  have nc3_1 : c 3 1 = ω 1 1 1 + ω 1 2 1 + (3 : ℤ) • c 1 1 := by
    linear_combination (norm := abel1) -iH2_1_1_2 + nc2_1
  have iH1_1_1_3 : ω 1 1 3 + c 1 0 + ω 1 3 1 = c 1 1 + ω 1 1 3 + c 1 3 := hH 1 1 3
  have nw1_3_1 : ω 1 3 1 = -ω 1 1 1 - ω 1 2 1 + (4 : ℤ) • c 1 1 := by
    linear_combination (norm := abel1) iH1_1_1_3 - nc1_0 + nc1_3
  have iP_1_1_1_2 : ω 2 1 2 + ω 1 1 3 = ω 1 1 1 + ω 1 2 2 + ω 1 1 2 := hP 1 1 1 2
  have nw2_1_2 : ω 2 1 2 = ω 1 1 1 + ω 1 1 2 - ω 1 1 3 + ω 1 2 2 := by
    linear_combination (norm := abel1) iP_1_1_1_2
  have iP_1_1_1_3 : ω 2 1 3 + ω 1 1 0 = ω 1 1 1 + ω 1 2 3 + ω 1 1 3 := hP 1 1 1 3
  have nw2_1_3 : ω 2 1 3 = ω 1 1 1 + ω 1 1 3 + ω 1 2 3 := by
    linear_combination (norm := abel1) iP_1_1_1_3 - nw1_1_0
  have iP_1_1_2_1 : ω 2 2 1 + ω 1 1 3 = ω 1 1 2 + ω 1 3 1 + ω 1 2 1 := hP 1 1 2 1
  have nw2_2_1 : ω 2 2 1 = -ω 1 1 1 + ω 1 1 2 - ω 1 1 3 + (4 : ℤ) • c 1 1 := by
    linear_combination (norm := abel1) iP_1_1_2_1 + nw1_3_1
  have iP_1_1_3_1 : ω 2 3 1 + ω 1 1 0 = ω 1 1 3 + ω 1 0 1 + ω 1 3 1 := hP 1 1 3 1
  have nw2_3_1 : ω 2 3 1 = -ω 1 1 1 + ω 1 1 3 - ω 1 2 1 + (4 : ℤ) • c 1 1 := by
    linear_combination (norm := abel1) iP_1_1_3_1 + nw1_0_1 - nw1_1_0 + nw1_3_1
  have iP_1_2_1_1 : ω 3 1 1 + ω 1 2 2 = ω 1 2 1 + ω 1 3 1 + ω 2 1 1 := hP 1 2 1 1
  have nw3_1_1 : ω 3 1 1 = ω 1 1 1 - ω 1 1 2 + ω 1 2 1 - ω 1 2 2 + (4 : ℤ) • c 1 1 := by
    linear_combination (norm := abel1) iP_1_2_1_1 + nw1_3_1 + nw2_1_1
  have iP_1_2_2_1 : ω 3 2 1 + ω 1 2 3 = ω 1 2 2 + ω 1 0 1 + ω 2 2 1 := hP 1 2 2 1
  have nw3_2_1 : ω 3 2 1 = -ω 1 1 1 + ω 1 1 2 - ω 1 1 3 + ω 1 2 2 - ω 1 2 3 + (4 : ℤ) • c 1 1 := by
    linear_combination (norm := abel1) iP_1_2_2_1 + nw1_0_1 + nw2_2_1
  have iP_1_2_3_1 : ω 3 3 1 + ω 1 2 0 = ω 1 2 3 + ω 1 1 1 + ω 2 3 1 := hP 1 2 3 1
  have nw3_3_1 : ω 3 3 1 = ω 1 1 3 - ω 1 2 1 + ω 1 2 3 + (4 : ℤ) • c 1 1 := by
    linear_combination (norm := abel1) iP_1_2_3_1 - nw1_2_0 + nw2_3_1
  have iP_1_3_1_1 : ω 0 1 1 + ω 1 3 2 = ω 1 3 1 + ω 1 0 1 + ω 3 1 1 := hP 1 3 1 1
  have nw1_3_2 : ω 1 3 2 = -ω 1 1 2 - ω 1 2 2 + (8 : ℤ) • c 1 1 := by
    linear_combination (norm := abel1) iP_1_3_1_1 - nw0_1_1 + nw1_0_1 + nw1_3_1 + nw3_1_1
  have iP_1_1_2_2 : ω 2 2 2 + ω 1 1 0 = ω 1 1 2 + ω 1 3 2 + ω 1 2 2 := hP 1 1 2 2
  have nw2_2_2 : ω 2 2 2 = (8 : ℤ) • c 1 1 := by
    linear_combination (norm := abel1) iP_1_1_2_2 - nw1_1_0 + nw1_3_2
  have iP_1_1_3_2 : ω 2 3 2 + ω 1 1 1 = ω 1 1 3 + ω 1 0 2 + ω 1 3 2 := hP 1 1 3 2
  have nw2_3_2 : ω 2 3 2 = -ω 1 1 1 - ω 1 1 2 + ω 1 1 3 - ω 1 2 2 + (8 : ℤ) • c 1 1 := by
    linear_combination (norm := abel1) iP_1_1_3_2 + nw1_0_2 + nw1_3_2
  have iP_1_2_1_2 : ω 3 1 2 + ω 1 2 3 = ω 1 2 1 + ω 1 3 2 + ω 2 1 2 := hP 1 2 1 2
  have nw3_1_2 : ω 3 1 2 = ω 1 1 1 - ω 1 1 3 + ω 1 2 1 - ω 1 2 3 + (8 : ℤ) • c 1 1 := by
    linear_combination (norm := abel1) iP_1_2_1_2 + nw1_3_2 + nw2_1_2
  have iP_1_2_2_2 : ω 3 2 2 + ω 1 2 0 = ω 1 2 2 + ω 1 0 2 + ω 2 2 2 := hP 1 2 2 2
  have nw3_2_2 : ω 3 2 2 = ω 1 2 2 + (8 : ℤ) • c 1 1 := by
    linear_combination (norm := abel1) iP_1_2_2_2 + nw1_0_2 - nw1_2_0 + nw2_2_2
  have iP_1_2_3_2 : ω 3 3 2 + ω 1 2 1 = ω 1 2 3 + ω 1 1 2 + ω 2 3 2 := hP 1 2 3 2
  have nw3_3_2 : ω 3 3 2 = -ω 1 1 1 + ω 1 1 3 - ω 1 2 1 - ω 1 2 2 + ω 1 2 3 + (8 : ℤ) • c 1 1 := by
    linear_combination (norm := abel1) iP_1_2_3_2 + nw2_3_2
  have iP_1_3_1_2 : ω 0 1 2 + ω 1 3 3 = ω 1 3 1 + ω 1 0 2 + ω 3 1 2 := hP 1 3 1 2
  have nw1_3_3 : ω 1 3 3 = -ω 1 1 3 - ω 1 2 3 + (12 : ℤ) • c 1 1 := by
    linear_combination (norm := abel1) iP_1_3_1_2 - nw0_1_2 + nw1_0_2 + nw1_3_1 + nw3_1_2
  have iP_1_1_2_3 : ω 2 2 3 + ω 1 1 1 = ω 1 1 2 + ω 1 3 3 + ω 1 2 3 := hP 1 1 2 3
  have nw2_2_3 : ω 2 2 3 = -ω 1 1 1 + ω 1 1 2 - ω 1 1 3 + (12 : ℤ) • c 1 1 := by
    linear_combination (norm := abel1) iP_1_1_2_3 + nw1_3_3
  have iP_1_1_3_3 : ω 2 3 3 + ω 1 1 2 = ω 1 1 3 + ω 1 0 3 + ω 1 3 3 := hP 1 1 3 3
  have nw2_3_3 : ω 2 3 3 = -ω 1 1 2 - ω 1 2 3 + (12 : ℤ) • c 1 1 := by
    linear_combination (norm := abel1) iP_1_1_3_3 + nw1_0_3 + nw1_3_3
  have iP_1_2_1_3 : ω 3 1 3 + ω 1 2 0 = ω 1 2 1 + ω 1 3 3 + ω 2 1 3 := hP 1 2 1 3
  have nw3_1_3 : ω 3 1 3 = ω 1 1 1 + ω 1 2 1 + (12 : ℤ) • c 1 1 := by
    linear_combination (norm := abel1) iP_1_2_1_3 - nw1_2_0 + nw1_3_3 + nw2_1_3
  have iH1_3_1_3 : ω 3 1 3 + c 3 0 + ω 1 3 3 = c 3 1 + ω 1 3 3 + c 3 3 := hH 3 1 3
  have nc3_3 : c 3 3 = (9 : ℤ) • c 1 1 := by
    linear_combination (norm := abel1) -iH1_3_1_3 + nw3_1_3 + nc3_0 - nc3_1
  have iP_1_2_2_3 : ω 3 2 3 + ω 1 2 1 = ω 1 2 2 + ω 1 0 3 + ω 2 2 3 := hP 1 2 2 3
  have nw3_2_3 : ω 3 2 3 = -ω 1 1 1 + ω 1 1 2 - ω 1 1 3 - ω 1 2 1 + ω 1 2 2 + (12 : ℤ) • c 1 1 := by
    linear_combination (norm := abel1) iP_1_2_2_3 + nw1_0_3 + nw2_2_3
  have iH1_3_2_3 : ω 3 2 3 + c 3 1 + ω 2 3 3 = c 3 2 + ω 2 3 3 + c 3 3 := hH 3 2 3
  have nc3_2 : c 3 2 = ω 1 1 2 - ω 1 1 3 + ω 1 2 2 + (6 : ℤ) • c 1 1 := by
    linear_combination (norm := abel1) -iH1_3_2_3 + nw3_2_3 + nc3_1 - nc3_3
  have iH1_3_3_3 : ω 3 3 3 + c 3 2 + ω 3 3 3 = c 3 3 + ω 3 3 3 + c 3 3 := hH 3 3 3
  have nw3_3_3 : ω 3 3 3 = -ω 1 1 2 + ω 1 1 3 - ω 1 2 2 + (12 : ℤ) • c 1 1 := by
    linear_combination (norm := abel1) iH1_3_3_3 - nc3_2 + (2 : ℤ) • nc3_3
  have iH2_3_3_3 : ω 3 3 3 + -c 2 3 + ω 3 3 3 = -c 3 3 + ω 3 3 3 + -c 3 3 := hH' 3 3 3
  have nc2_3 : c 2 3 = -ω 1 1 2 + ω 1 1 3 - ω 1 2 2 + (30 : ℤ) • c 1 1 := by
    linear_combination (norm := abel1) -iH2_3_3_3 + nw3_3_3 + (2 : ℤ) • nc3_3
  have iH1_2_1_2 : ω 2 1 2 + c 2 3 + ω 1 2 2 = c 2 1 + ω 1 2 2 + c 2 2 := hH 2 1 2
  have nc2_2 : c 2 2 = (28 : ℤ) • c 1 1 := by
    linear_combination (norm := abel1) -iH1_2_1_2 + nw2_1_2 - nc2_1 + nc2_3
  have iH2_1_1_3 : ω 1 1 3 + -c 0 1 + ω 1 3 1 = -c 1 1 + ω 1 1 3 + -c 3 1 := hH' 1 1 3
  have h8 : (8 : ℤ) • c 1 1 = 0 := by
    linear_combination (norm := abel1) iH2_1_1_3 - nw1_3_1 + nc0_1 - nc3_1
  -- the values of the gauged pair
  have tw0_0_0 : 0 + 0 + -0 + -0 + ω 0 0 0 = 0 := by linear_combination (norm := abel1) nw0_0_0
  have tw0_0_1 : 0 + 0 + -0 + -0 + ω 0 0 1 = 0 := by linear_combination (norm := abel1) nw0_0_1
  have tw0_0_2 : 0 + 0 + -0 + -0 + ω 0 0 2 = 0 := by linear_combination (norm := abel1) nw0_0_2
  have tw0_0_3 : 0 + 0 + -0 + -0 + ω 0 0 3 = 0 := by linear_combination (norm := abel1) nw0_0_3
  have tw0_1_0 : 0 + 0 + -0 + -0 + ω 0 1 0 = 0 := by linear_combination (norm := abel1) nw0_1_0
  have tw0_1_1 : 0 + 0 + -0 + -0 + ω 0 1 1 = 0 := by linear_combination (norm := abel1) nw0_1_1
  have tw0_1_2 : 0 + 0 + -0 + -0 + ω 0 1 2 = 0 := by linear_combination (norm := abel1) nw0_1_2
  have tw0_1_3 : 0 + 0 + -0 + -0 + ω 0 1 3 = 0 := by linear_combination (norm := abel1) nw0_1_3
  have tw0_2_0 : 0 + 0 + -0 + -0 + ω 0 2 0 = 0 := by linear_combination (norm := abel1) nw0_2_0
  have tw0_2_1 : 0 + (-ω 1 1 1) + -(-ω 1 1 1) + -0 + ω 0 2 1 = 0 := by
    linear_combination (norm := abel1) nw0_2_1
  have tw0_2_2 : 0 + (-ω 1 1 2) + -(-ω 1 1 2) + -0 + ω 0 2 2 = 0 := by
    linear_combination (norm := abel1) nw0_2_2
  have tw0_2_3 : 0 + (-ω 1 1 3 + (4 : ℤ) • c 1 1) + -(-ω 1 1 3 + (4 : ℤ) • c 1 1) + -0 + ω 0 2 3 =
      0 := by
    linear_combination (norm := abel1) nw0_2_3
  have tw0_3_0 : 0 + 0 + -0 + -0 + ω 0 3 0 = 0 := by linear_combination (norm := abel1) nw0_3_0
  have tw0_3_1 : 0 + (-ω 1 1 1 - ω 1 2 1) + -(-ω 1 1 1 - ω 1 2 1) + -0 + ω 0 3 1 = 0 := by
    linear_combination (norm := abel1) nw0_3_1
  have tw0_3_2 : 0 + (-ω 1 1 2 - ω 1 2 2 + (4 : ℤ) • c 1 1) + -(-ω 1 1 2 - ω 1 2 2 +
      (4 : ℤ) • c 1 1) + -0 + ω 0 3 2 = 0 := by
    linear_combination (norm := abel1) nw0_3_2
  have tw0_3_3 : 0 + (-ω 1 1 3 - ω 1 2 3) + -(-ω 1 1 3 - ω 1 2 3) + -0 + ω 0 3 3 = 0 := by
    linear_combination (norm := abel1) nw0_3_3
  have tw1_0_0 : 0 + 0 + -0 + -0 + ω 1 0 0 = 0 := by linear_combination (norm := abel1) nw1_0_0
  have tw1_0_1 : 0 + 0 + -0 + -0 + ω 1 0 1 = 0 := by linear_combination (norm := abel1) nw1_0_1
  have tw1_0_2 : 0 + 0 + -0 + -0 + ω 1 0 2 = 0 := by linear_combination (norm := abel1) nw1_0_2
  have tw1_0_3 : 0 + 0 + -0 + -0 + ω 1 0 3 = 0 := by linear_combination (norm := abel1) nw1_0_3
  have tw1_1_0 : 0 + 0 + -0 + -0 + ω 1 1 0 = 0 := by linear_combination (norm := abel1) nw1_1_0
  have tw1_1_1 : 0 + (-ω 1 1 1) + -0 + -0 + ω 1 1 1 = 0 := by abel1
  have tw1_1_2 : 0 + (-ω 1 1 2) + -0 + -0 + ω 1 1 2 = 0 := by abel1
  have tw1_1_3 : 0 + (-ω 1 1 3 + (4 : ℤ) • c 1 1) + -0 + -0 + ω 1 1 3 = 4 • c 1 1 := by abel1
  have tw1_2_0 : 0 + 0 + -0 + -0 + ω 1 2 0 = 0 := by linear_combination (norm := abel1) nw1_2_0
  have tw1_2_1 : 0 + (-ω 1 1 1 - ω 1 2 1) + -(-ω 1 1 1) + -0 + ω 1 2 1 = 0 := by abel1
  have tw1_2_2 : 0 + (-ω 1 1 2 - ω 1 2 2 + (4 : ℤ) • c 1 1) + -(-ω 1 1 2) + -0 + ω 1 2 2 =
      4 • c 1 1 := by
    abel1
  have tw1_2_3 : 0 + (-ω 1 1 3 - ω 1 2 3) + -(-ω 1 1 3 + (4 : ℤ) • c 1 1) + -0 + ω 1 2 3 =
      4 • c 1 1 := by
    linear_combination (norm := abel1) -h8
  have tw1_3_0 : 0 + 0 + -0 + -0 + ω 1 3 0 = 0 := by linear_combination (norm := abel1) nw1_3_0
  have tw1_3_1 : 0 + 0 + -(-ω 1 1 1 - ω 1 2 1) + -0 + ω 1 3 1 = 4 • c 1 1 := by
    linear_combination (norm := abel1) nw1_3_1
  have tw1_3_2 : 0 + 0 + -(-ω 1 1 2 - ω 1 2 2 + (4 : ℤ) • c 1 1) + -0 + ω 1 3 2 = 4 • c 1 1 := by
    linear_combination (norm := abel1) nw1_3_2
  have tw1_3_3 : 0 + 0 + -(-ω 1 1 3 - ω 1 2 3) + -0 + ω 1 3 3 = 4 • c 1 1 := by
    linear_combination (norm := abel1) nw1_3_3 + h8
  have tw2_0_0 : 0 + 0 + -0 + -0 + ω 2 0 0 = 0 := by linear_combination (norm := abel1) nw2_0_0
  have tw2_0_1 : 0 + (-ω 1 1 1) + -0 + -(-ω 1 1 1) + ω 2 0 1 = 0 := by
    linear_combination (norm := abel1) nw2_0_1
  have tw2_0_2 : 0 + (-ω 1 1 2) + -0 + -(-ω 1 1 2) + ω 2 0 2 = 0 := by
    linear_combination (norm := abel1) nw2_0_2
  have tw2_0_3 : 0 + (-ω 1 1 3 + (4 : ℤ) • c 1 1) + -0 + -(-ω 1 1 3 + (4 : ℤ) • c 1 1) + ω 2 0 3 =
      0 := by
    linear_combination (norm := abel1) nw2_0_3
  have tw2_1_0 : (-ω 1 1 1) + 0 + -0 + -(-ω 1 1 1) + ω 2 1 0 = 0 := by
    linear_combination (norm := abel1) nw2_1_0
  have tw2_1_1 : (-ω 1 1 1) + (-ω 1 1 1 - ω 1 2 1) + -0 + -(-ω 1 1 2) + ω 2 1 1 = 0 := by
    linear_combination (norm := abel1) nw2_1_1
  have tw2_1_2 : (-ω 1 1 1) + (-ω 1 1 2 - ω 1 2 2 + (4 : ℤ) • c 1 1) + -0 + -(-ω 1 1 3 +
      (4 : ℤ) • c 1 1) + ω 2 1 2 = 0 := by
    linear_combination (norm := abel1) nw2_1_2
  have tw2_1_3 : (-ω 1 1 1) + (-ω 1 1 3 - ω 1 2 3) + -0 + -0 + ω 2 1 3 = 0 := by
    linear_combination (norm := abel1) nw2_1_3
  have tw2_2_0 : (-ω 1 1 2) + 0 + -0 + -(-ω 1 1 2) + ω 2 2 0 = 0 := by
    linear_combination (norm := abel1) nw2_2_0
  have tw2_2_1 : (-ω 1 1 2) + 0 + -(-ω 1 1 1) + -(-ω 1 1 3 + (4 : ℤ) • c 1 1) + ω 2 2 1 = 0 := by
    linear_combination (norm := abel1) nw2_2_1
  have tw2_2_2 : (-ω 1 1 2) + 0 + -(-ω 1 1 2) + -0 + ω 2 2 2 = 0 := by
    linear_combination (norm := abel1) nw2_2_2 + h8
  have tw2_2_3 : (-ω 1 1 2) + 0 + -(-ω 1 1 3 + (4 : ℤ) • c 1 1) + -(-ω 1 1 1) + ω 2 2 3 = 0 := by
    linear_combination (norm := abel1) nw2_2_3 + h8
  have tw2_3_0 : (-ω 1 1 3 + (4 : ℤ) • c 1 1) + 0 + -0 + -(-ω 1 1 3 + (4 : ℤ) • c 1 1) + ω 2 3 0 =
      0 := by
    linear_combination (norm := abel1) nw2_3_0
  have tw2_3_1 : (-ω 1 1 3 + (4 : ℤ) • c 1 1) + 0 + -(-ω 1 1 1 - ω 1 2 1) + -0 + ω 2 3 1 = 0 := by
    linear_combination (norm := abel1) nw2_3_1 + h8
  have tw2_3_2 : (-ω 1 1 3 + (4 : ℤ) • c 1 1) + 0 + -(-ω 1 1 2 - ω 1 2 2 + (4 : ℤ) • c 1 1) +
      -(-ω 1 1 1) + ω 2 3 2 = 0 := by
    linear_combination (norm := abel1) nw2_3_2 + h8
  have tw2_3_3 : (-ω 1 1 3 + (4 : ℤ) • c 1 1) + 0 + -(-ω 1 1 3 - ω 1 2 3) + -(-ω 1 1 2) + ω 2 3 3 =
      0 := by
    linear_combination (norm := abel1) nw2_3_3 + (2 : ℤ) • h8
  have tw3_0_0 : 0 + 0 + -0 + -0 + ω 3 0 0 = 0 := by linear_combination (norm := abel1) nw3_0_0
  have tw3_0_1 : 0 + (-ω 1 1 1 - ω 1 2 1) + -0 + -(-ω 1 1 1 - ω 1 2 1) + ω 3 0 1 = 0 := by
    linear_combination (norm := abel1) nw3_0_1
  have tw3_0_2 : 0 + (-ω 1 1 2 - ω 1 2 2 + (4 : ℤ) • c 1 1) + -0 + -(-ω 1 1 2 - ω 1 2 2 +
      (4 : ℤ) • c 1 1) + ω 3 0 2 = 0 := by
    linear_combination (norm := abel1) nw3_0_2
  have tw3_0_3 : 0 + (-ω 1 1 3 - ω 1 2 3) + -0 + -(-ω 1 1 3 - ω 1 2 3) + ω 3 0 3 = 0 := by
    linear_combination (norm := abel1) nw3_0_3
  have tw3_1_0 : (-ω 1 1 1 - ω 1 2 1) + 0 + -0 + -(-ω 1 1 1 - ω 1 2 1) + ω 3 1 0 = 0 := by
    linear_combination (norm := abel1) nw3_1_0
  have tw3_1_1 : (-ω 1 1 1 - ω 1 2 1) + 0 + -0 + -(-ω 1 1 2 - ω 1 2 2 + (4 : ℤ) • c 1 1) + ω 3 1 1 =
      0 := by
    linear_combination (norm := abel1) nw3_1_1
  have tw3_1_2 : (-ω 1 1 1 - ω 1 2 1) + 0 + -0 + -(-ω 1 1 3 - ω 1 2 3) + ω 3 1 2 = 0 := by
    linear_combination (norm := abel1) nw3_1_2 + h8
  have tw3_1_3 : (-ω 1 1 1 - ω 1 2 1) + 0 + -0 + -0 + ω 3 1 3 = 4 • c 1 1 := by
    linear_combination (norm := abel1) nw3_1_3 + h8
  have tw3_2_0 : (-ω 1 1 2 - ω 1 2 2 + (4 : ℤ) • c 1 1) + 0 + -0 + -(-ω 1 1 2 - ω 1 2 2 +
      (4 : ℤ) • c 1 1) + ω 3 2 0 = 0 := by
    linear_combination (norm := abel1) nw3_2_0
  have tw3_2_1 : (-ω 1 1 2 - ω 1 2 2 + (4 : ℤ) • c 1 1) + 0 + -(-ω 1 1 1) + -(-ω 1 1 3 - ω 1 2 3) +
      ω 3 2 1 = 0 := by
    linear_combination (norm := abel1) nw3_2_1 + h8
  have tw3_2_2 : (-ω 1 1 2 - ω 1 2 2 + (4 : ℤ) • c 1 1) + 0 + -(-ω 1 1 2) + -0 + ω 3 2 2 =
      4 • c 1 1 := by
    linear_combination (norm := abel1) nw3_2_2 + h8
  have tw3_2_3 : (-ω 1 1 2 - ω 1 2 2 + (4 : ℤ) • c 1 1) + 0 + -(-ω 1 1 3 + (4 : ℤ) • c 1 1) +
      -(-ω 1 1 1 - ω 1 2 1) + ω 3 2 3 = 4 • c 1 1 := by
    linear_combination (norm := abel1) nw3_2_3 + h8
  have tw3_3_0 : (-ω 1 1 3 - ω 1 2 3) + 0 + -0 + -(-ω 1 1 3 - ω 1 2 3) + ω 3 3 0 = 0 := by
    linear_combination (norm := abel1) nw3_3_0
  have tw3_3_1 : (-ω 1 1 3 - ω 1 2 3) + (-ω 1 1 1) + -(-ω 1 1 1 - ω 1 2 1) + -0 + ω 3 3 1 =
      4 • c 1 1 := by
    linear_combination (norm := abel1) nw3_3_1
  have tw3_3_2 : (-ω 1 1 3 - ω 1 2 3) + (-ω 1 1 2) + -(-ω 1 1 2 - ω 1 2 2 + (4 : ℤ) • c 1 1) +
      -(-ω 1 1 1 - ω 1 2 1) + ω 3 3 2 = 4 • c 1 1 := by
    linear_combination (norm := abel1) nw3_3_2
  have tw3_3_3 : (-ω 1 1 3 - ω 1 2 3) + (-ω 1 1 3 + (4 : ℤ) • c 1 1) + -(-ω 1 1 3 - ω 1 2 3) +
      -(-ω 1 1 2 - ω 1 2 2 + (4 : ℤ) • c 1 1) + ω 3 3 3 = 4 • c 1 1 := by
    linear_combination (norm := abel1) nw3_3_3 + h8
  have tc0_0 : 0 + -0 + c 0 0 = (0 : ℕ) • c 1 1 := by
    rw [zero_smul]
    linear_combination (norm := abel1) nc0_0
  have tc0_1 : 0 + -0 + c 0 1 = (0 : ℕ) • c 1 1 := by
    rw [zero_smul]
    linear_combination (norm := abel1) nc0_1
  have tc0_2 : 0 + -0 + c 0 2 = (0 : ℕ) • c 1 1 := by
    rw [zero_smul]
    linear_combination (norm := abel1) nc0_2
  have tc0_3 : 0 + -0 + c 0 3 = (0 : ℕ) • c 1 1 := by
    rw [zero_smul]
    linear_combination (norm := abel1) nc0_3
  have tc1_0 : 0 + -0 + c 1 0 = (0 : ℕ) • c 1 1 := by
    rw [zero_smul]
    linear_combination (norm := abel1) nc1_0
  have tc1_1 : 0 + -0 + c 1 1 = (1 : ℕ) • c 1 1 := by abel1
  have tc1_2 : 0 + -(-ω 1 1 1) + c 1 2 = (2 : ℕ) • c 1 1 := by
    linear_combination (norm := abel1) nc1_2
  have tc1_3 : 0 + -(-ω 1 1 1 - ω 1 2 1) + c 1 3 = (3 : ℕ) • c 1 1 := by
    linear_combination (norm := abel1) nc1_3
  have tc2_0 : 0 + -0 + c 2 0 = (0 : ℕ) • c 1 1 := by
    rw [zero_smul]
    linear_combination (norm := abel1) nc2_0
  have tc2_1 : (-ω 1 1 1) + -0 + c 2 1 = (2 : ℕ) • c 1 1 := by
    linear_combination (norm := abel1) nc2_1
  have tc2_2 : (-ω 1 1 2) + -(-ω 1 1 2) + c 2 2 = (4 : ℕ) • c 1 1 := by
    linear_combination (norm := abel1) nc2_2 + (3 : ℤ) • h8
  have tc2_3 : (-ω 1 1 3 + (4 : ℤ) • c 1 1) + -(-ω 1 1 2 - ω 1 2 2 + (4 : ℤ) • c 1 1) + c 2 3 =
      (6 : ℕ) • c 1 1 := by
    linear_combination (norm := abel1) nc2_3 + (3 : ℤ) • h8
  have tc3_0 : 0 + -0 + c 3 0 = (0 : ℕ) • c 1 1 := by
    rw [zero_smul]
    linear_combination (norm := abel1) nc3_0
  have tc3_1 : (-ω 1 1 1 - ω 1 2 1) + -0 + c 3 1 = (3 : ℕ) • c 1 1 := by
    linear_combination (norm := abel1) nc3_1
  have tc3_2 : (-ω 1 1 2 - ω 1 2 2 + (4 : ℤ) • c 1 1) + -(-ω 1 1 3 + (4 : ℤ) • c 1 1) + c 3 2 =
      (6 : ℕ) • c 1 1 := by
    linear_combination (norm := abel1) nc3_2
  have tc3_3 : (-ω 1 1 3 - ω 1 2 3) + -(-ω 1 1 3 - ω 1 2 3) + c 3 3 = (9 : ℕ) • c 1 1 := by
    linear_combination (norm := abel1) nc3_3
  refine ⟨by linear_combination (norm := abel1) h8, fun s t u => ?_, fun s t => ?_⟩
  · rcases zmod_four_cases s with rfl | rfl | rfl | rfl <;>
      rcases zmod_four_cases t with rfl | rfl | rfl | rfl <;>
      rcases zmod_four_cases u with rfl | rfl | rfl | rfl
    exacts [tw0_0_0, tw0_0_1, tw0_0_2, tw0_0_3, tw0_1_0, tw0_1_1, tw0_1_2, tw0_1_3, tw0_2_0,
      tw0_2_1, tw0_2_2, tw0_2_3, tw0_3_0, tw0_3_1, tw0_3_2, tw0_3_3, tw1_0_0, tw1_0_1, tw1_0_2,
      tw1_0_3, tw1_1_0, tw1_1_1, tw1_1_2, tw1_1_3, tw1_2_0, tw1_2_1, tw1_2_2, tw1_2_3, tw1_3_0,
      tw1_3_1, tw1_3_2, tw1_3_3, tw2_0_0, tw2_0_1, tw2_0_2, tw2_0_3, tw2_1_0, tw2_1_1, tw2_1_2,
      tw2_1_3, tw2_2_0, tw2_2_1, tw2_2_2, tw2_2_3, tw2_3_0, tw2_3_1, tw2_3_2, tw2_3_3, tw3_0_0,
      tw3_0_1, tw3_0_2, tw3_0_3, tw3_1_0, tw3_1_1, tw3_1_2, tw3_1_3, tw3_2_0, tw3_2_1, tw3_2_2,
      tw3_2_3, tw3_3_0, tw3_3_1, tw3_3_2, tw3_3_3]
  · rcases zmod_four_cases s with rfl | rfl | rfl | rfl <;>
      rcases zmod_four_cases t with rfl | rfl | rfl | rfl
    exacts [tc0_0, tc0_1, tc0_2, tc0_3, tc1_0, tc1_1, tc1_2, tc1_3, tc2_0, tc2_1, tc2_2, tc2_3,
      tc3_0, tc3_1, tc3_2, tc3_3]

end Additive

/-- **Normal form of the abelian 3-cocycles on `ℤ/4`.**  Let `ω` and `c` take values in an
abelian group and satisfy the normalisation `ω(s, 0, u) = 1`, the pentagon equation `hP`, the
hexagon equation `hH` and the hexagon equation `hH'` for the inverse braiding
`(s, t) ↦ c(t, s)⁻¹`, and put `κ = c(1, 1)`.  Then `κ ^ 8 = 1`, and there is a gauge `γ`,
trivial on the pairs `(0, s)` and `(s, 0)`, whose coboundary turns `ω(s, t, u)` into `κ ^ 4` if
`s` is odd and `t + u ≥ 4` (on the representatives `0, 1, 2, 3`) and into `1` otherwise, and
`c(s, t)` into `κ ^ (s t)`. -/
theorem exists_gauge_cyclic {B : Type*} [CommGroup B] (ω : ZMod 4 → ZMod 4 → ZMod 4 → B)
    (c : ZMod 4 → ZMod 4 → B) (hN : ∀ s u, ω s 0 u = 1)
    (hP : ∀ s t u w, ω (s + t) u w * ω s t (u + w) = ω s t u * ω s (t + u) w * ω t u w)
    (hH : ∀ s t u, ω s t u * c s (t + u) * ω t u s = c s t * ω t s u * c s u)
    (hH' : ∀ s t u, ω s t u * (c (t + u) s)⁻¹ * ω t u s = (c t s)⁻¹ * ω t s u * (c u s)⁻¹) :
    c 1 1 ^ 8 = 1 ∧ ∃ γ : ZMod 4 → ZMod 4 → B, (∀ s, γ 0 s = 1) ∧ (∀ s, γ s 0 = 1) ∧
      (∀ s t u, γ s t * γ (s + t) u * (γ t u)⁻¹ * (γ s (t + u))⁻¹ * ω s t u =
        if Odd s.val ∧ 4 ≤ t.val + u.val then c 1 1 ^ 4 else 1) ∧
      ∀ s t, γ s t * (γ t s)⁻¹ * c s t = c 1 1 ^ (s.val * t.val) := by
  let ωA : ZMod 4 → ZMod 4 → ZMod 4 → Additive B := fun s t u => Additive.ofMul (ω s t u)
  let cA : ZMod 4 → ZMod 4 → Additive B := fun s t => Additive.ofMul (c s t)
  obtain ⟨h8, hω, hc⟩ := cyclicGauge_spec ωA cA hN hP hH hH'
  exact ⟨h8, fun s t => Additive.toMul (cyclicGauge ωA cA s t), cyclicGauge_zero_left ωA cA,
    cyclicGauge_zero_right ωA cA, hω, hc⟩

end TensorCat.Sixteen
