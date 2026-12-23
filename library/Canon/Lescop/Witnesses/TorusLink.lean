/-
A diagram of the torus link of type `(2, 4)` and its potential function as a Laurent polynomial.
-/
import Canon.Braid.ClosureDiagram
import Canon.Lemmas.Braid.ClosureComponents
import Canon.Lescop.Formula
import Canon.LinkPoly.ConwayPotential.Sanity
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The torus link of type `(2, 4)`

The closure diagram of the braid `σ₁⁴` on two strands, the states of this diagram, and its Conway
potential function `t₀ t₁ + t₀⁻¹ t₁⁻¹` as a Laurent polynomial.  This file is an example for the
tests of `Canon.Lescop.Formula`.
-/

open scoped Manifold

namespace Lescop.Witnesses

open Diagram LinkPoly Braid

/-- The word `σ₁⁴` on two strands. -/
def torusWord : List (Fin (2 - 1) × Bool) := [(0, true), (0, true), (0, true), (0, true)]

/-- The closure diagram of `σ₁⁴`. -/
abbrev torusDiagram : PD := closureDiagram torusWord

/-- The downward direction of the closure diagram of `σ₁⁴`: both components run along the braid,
so all crossings are positive and the linking number is `2`. -/
abbrev torusOrientation : torusDiagram.Orientation := closureOrientation torusWord

/-- Whether a dart lies on the first of the two components. -/
def side (d : torusDiagram.Dart) : Bool :=
  [true, false, true, false, false, true, false, true, true, false, true, false, false, true, false, true].getD (4 * d.1.val + d.2.val) false

/-- The component of a dart is told by `side`. -/
theorem componentOf_eq : ∀ d : torusDiagram.Dart, torusDiagram.componentOf d =
    bif side d then torusDiagram.componentOf ((0 : Fin 4), 0)
    else torusDiagram.componentOf ((0 : Fin 4), 1) := by
  decide +kernel

/-- The two components are different. -/
theorem componentOf_ne :
    torusDiagram.componentOf ((0 : Fin 4), 0) ≠ torusDiagram.componentOf ((0 : Fin 4), 1) := by
  decide +kernel

/-- The number of the face seen by a dart. -/
def label (d : torusDiagram.Dart) : ℕ :=
  [0, 1, 2, 3, 4, 1, 0, 3, 5, 1, 4, 3, 2, 1, 5, 3].getD (4 * d.1.val + d.2.val) 0

/-- The number of the face seen by the other end of the arc of a dart. -/
def edgeLabel (d : torusDiagram.Dart) : ℕ :=
  [1, 2, 3, 0, 1, 0, 3, 4, 1, 4, 3, 5, 1, 5, 3, 2].getD (4 * d.1.val + d.2.val) 0

/-- The other end of an arc sees the face numbered by `edgeLabel`. -/
theorem label_edge : ∀ d : torusDiagram.Dart, label (torusDiagram.edge d) = edgeLabel d := by
  decide +kernel

/-- The six faces of the diagram. -/
theorem sameFace_iff : ∀ d e, SameFace torusDiagram d e ↔ label d = label e := by
  decide +kernel

/-- The states relative to a dart, in the numbers of the faces. -/
abbrev IsLabelState (b : torusDiagram.Dart) (t : torusDiagram.Crossing → ZMod 4) : Prop :=
  (∀ c, label (c, t c) ≠ label b ∧ label (c, t c) ≠ edgeLabel b) ∧
    (∀ c c', label (c, t c) = label (c', t c') → c = c') ∧
    ∀ d : torusDiagram.Dart, label d = label b ∨ label d = edgeLabel b ∨
      ∃ c, label d = label (c, t c)

/-- The state sum over a field, with `u` on the first component and `v` on the second, is
`(u v + (u v)⁻¹) (x - x⁻¹)` for the variable `x` of the base arc. -/
theorem potentialSum_field {K : Type*} [Field K] (u v : Kˣ) (b : torusDiagram.Dart) :
    potentialSum torusDiagram torusOrientation (fun d => bif side d then u else v) (Sum.inl b) =
      ((u : K) * v + ((u⁻¹ : Kˣ) : K) * ((v⁻¹ : Kˣ) : K)) *
        (((bif side b then u else v : Kˣ) : K) - (((bif side b then u else v)⁻¹ : Kˣ) : K)) := by
  have hu : (u : K) ≠ 0 := u.ne_zero
  have hv : (v : K) ≠ 0 := v.ne_zero
  have key : ∀ (b : torusDiagram.Dart) (p q r s : torusDiagram.Crossing → ZMod 4),
      [p, q, r, s].Nodup →
      Finset.univ.filter (IsLabelState b) = [p, q, r, s].toFinset →
      potentialSum torusDiagram torusOrientation (fun d => bif side d then u else v) (Sum.inl b) =
        ([p, q, r, s].map fun t =>
          potentialWeight torusDiagram torusOrientation (fun d => bif side d then u else v)
              ((0 : Fin 4), t (0 : Fin 4)) *
            potentialWeight torusDiagram torusOrientation (fun d => bif side d then u else v)
              ((1 : Fin 4), t (1 : Fin 4)) *
            potentialWeight torusDiagram torusOrientation (fun d => bif side d then u else v)
              ((2 : Fin 4), t (2 : Fin 4)) *
            potentialWeight torusDiagram torusOrientation (fun d => bif side d then u else v)
              ((3 : Fin 4), t (3 : Fin 4))).sum := by
    intro b p q r s hn hs
    rw [ConwayPotentialSanity.potentialSum_eq_of_labels rfl _ sameFace_iff, ← Finset.sum_filter]
    have he : ∀ x : torusDiagram.Dart, label (torusDiagram.edge x) = edgeLabel x := label_edge
    simp only [he]
    refine (Finset.sum_congr (s₂ := [p, q, r, s].toFinset) ?_ fun _ _ => rfl).trans ?_
    · convert hs using 2
    refine (List.sum_toFinset _ hn).trans (congrArg List.sum ?_)
    exact List.map_congr_left fun t _ => Fin.prod_univ_four _
  have b00 := key ((0 : Fin 4), (0 : ZMod 4)) ![3, 0, 0, 0] ![2, 3, 2, 2] ![2, 0, 3, 2] ![2, 0, 0, 3] (by decide) (by decide +kernel)
  have b01 := key ((0 : Fin 4), (1 : ZMod 4)) ![3, 2, 2, 2] ![0, 3, 2, 2] ![0, 0, 3, 2] ![0, 0, 0, 3] (by decide) (by decide +kernel)
  have b02 := key ((0 : Fin 4), (2 : ZMod 4)) ![0, 0, 0, 1] ![0, 0, 1, 2] ![0, 1, 2, 2] ![1, 2, 2, 2] (by decide) (by decide +kernel)
  have b03 := key ((0 : Fin 4), (3 : ZMod 4)) ![1, 0, 0, 0] ![2, 0, 0, 1] ![2, 0, 1, 2] ![2, 1, 2, 2] (by decide) (by decide +kernel)
  have b10 := key ((1 : Fin 4), (0 : ZMod 4)) ![3, 2, 0, 0] ![0, 3, 0, 0] ![2, 2, 3, 2] ![2, 2, 0, 3] (by decide) (by decide +kernel)
  have b11 := key ((1 : Fin 4), (1 : ZMod 4)) ![3, 0, 0, 0] ![2, 3, 2, 2] ![2, 0, 3, 2] ![2, 0, 0, 3] (by decide) (by decide +kernel)
  have b12 := key ((1 : Fin 4), (2 : ZMod 4)) ![1, 0, 0, 0] ![2, 0, 0, 1] ![2, 0, 1, 2] ![2, 1, 2, 2] (by decide) (by decide +kernel)
  have b13 := key ((1 : Fin 4), (3 : ZMod 4)) ![0, 1, 0, 0] ![1, 2, 0, 0] ![2, 2, 0, 1] ![2, 2, 1, 2] (by decide) (by decide +kernel)
  have b20 := key ((2 : Fin 4), (0 : ZMod 4)) ![3, 2, 2, 0] ![0, 3, 2, 0] ![0, 0, 3, 0] ![2, 2, 2, 3] (by decide) (by decide +kernel)
  have b21 := key ((2 : Fin 4), (1 : ZMod 4)) ![3, 2, 0, 0] ![0, 3, 0, 0] ![2, 2, 3, 2] ![2, 2, 0, 3] (by decide) (by decide +kernel)
  have b22 := key ((2 : Fin 4), (2 : ZMod 4)) ![0, 1, 0, 0] ![1, 2, 0, 0] ![2, 2, 0, 1] ![2, 2, 1, 2] (by decide) (by decide +kernel)
  have b23 := key ((2 : Fin 4), (3 : ZMod 4)) ![0, 0, 1, 0] ![0, 1, 2, 0] ![1, 2, 2, 0] ![2, 2, 2, 1] (by decide) (by decide +kernel)
  have b30 := key ((3 : Fin 4), (0 : ZMod 4)) ![3, 2, 2, 2] ![0, 3, 2, 2] ![0, 0, 3, 2] ![0, 0, 0, 3] (by decide) (by decide +kernel)
  have b31 := key ((3 : Fin 4), (1 : ZMod 4)) ![3, 2, 2, 0] ![0, 3, 2, 0] ![0, 0, 3, 0] ![2, 2, 2, 3] (by decide) (by decide +kernel)
  have b32 := key ((3 : Fin 4), (2 : ZMod 4)) ![0, 0, 1, 0] ![0, 1, 2, 0] ![1, 2, 2, 0] ![2, 2, 2, 1] (by decide) (by decide +kernel)
  have b33 := key ((3 : Fin 4), (3 : ZMod 4)) ![0, 0, 0, 1] ![0, 0, 1, 2] ![0, 1, 2, 2] ![1, 2, 2, 2] (by decide) (by decide +kernel)
  obtain ⟨c, i⟩ := b
  fin_cases c <;> fin_cases i
  · refine b00.trans ?_
    change ((v : K) * ((u⁻¹ : Kˣ) : K)) * (-((v⁻¹ : Kˣ) : K)) * (-((u⁻¹ : Kˣ) : K)) * (-((v⁻¹ : Kˣ) : K)) +
        (((v : K)) * ((u : K) * ((v⁻¹ : Kˣ) : K)) * ((v : K)) * ((u : K)) +
        (((v : K)) * (-((v⁻¹ : Kˣ) : K)) * ((v : K) * ((u⁻¹ : Kˣ) : K)) * ((u : K)) +
        (((v : K)) * (-((v⁻¹ : Kˣ) : K)) * (-((u⁻¹ : Kˣ) : K)) * ((u : K) * ((v⁻¹ : Kˣ) : K)) + 0))) =
      ((u : K) * v + ((u⁻¹ : Kˣ) : K) * ((v⁻¹ : Kˣ) : K)) * ((u : K) - ((u⁻¹ : Kˣ) : K))
    simp only [Units.val_inv_eq_inv_val]
    field_simp
    ring
  · refine b01.trans ?_
    change ((v : K) * ((u⁻¹ : Kˣ) : K)) * ((u : K)) * ((v : K)) * ((u : K)) +
        ((-((u⁻¹ : Kˣ) : K)) * ((u : K) * ((v⁻¹ : Kˣ) : K)) * ((v : K)) * ((u : K)) +
        ((-((u⁻¹ : Kˣ) : K)) * (-((v⁻¹ : Kˣ) : K)) * ((v : K) * ((u⁻¹ : Kˣ) : K)) * ((u : K)) +
        ((-((u⁻¹ : Kˣ) : K)) * (-((v⁻¹ : Kˣ) : K)) * (-((u⁻¹ : Kˣ) : K)) * ((u : K) * ((v⁻¹ : Kˣ) : K)) + 0))) =
      ((u : K) * v + ((u⁻¹ : Kˣ) : K) * ((v⁻¹ : Kˣ) : K)) * ((v : K) - ((v⁻¹ : Kˣ) : K))
    simp only [Units.val_inv_eq_inv_val]
    field_simp
    ring
  · refine b02.trans ?_
    change (-((u⁻¹ : Kˣ) : K)) * (-((v⁻¹ : Kˣ) : K)) * (-((u⁻¹ : Kˣ) : K)) * (1) +
        ((-((u⁻¹ : Kˣ) : K)) * (-((v⁻¹ : Kˣ) : K)) * (1) * ((u : K)) +
        ((-((u⁻¹ : Kˣ) : K)) * (1) * ((v : K)) * ((u : K)) +
        ((1) * ((u : K)) * ((v : K)) * ((u : K)) + 0))) =
      ((u : K) * v + ((u⁻¹ : Kˣ) : K) * ((v⁻¹ : Kˣ) : K)) * ((u : K) - ((u⁻¹ : Kˣ) : K))
    simp only [Units.val_inv_eq_inv_val]
    field_simp
    ring
  · refine b03.trans ?_
    change (1) * (-((v⁻¹ : Kˣ) : K)) * (-((u⁻¹ : Kˣ) : K)) * (-((v⁻¹ : Kˣ) : K)) +
        (((v : K)) * (-((v⁻¹ : Kˣ) : K)) * (-((u⁻¹ : Kˣ) : K)) * (1) +
        (((v : K)) * (-((v⁻¹ : Kˣ) : K)) * (1) * ((u : K)) +
        (((v : K)) * (1) * ((v : K)) * ((u : K)) + 0))) =
      ((u : K) * v + ((u⁻¹ : Kˣ) : K) * ((v⁻¹ : Kˣ) : K)) * ((v : K) - ((v⁻¹ : Kˣ) : K))
    simp only [Units.val_inv_eq_inv_val]
    field_simp
    ring
  · refine b10.trans ?_
    change ((v : K) * ((u⁻¹ : Kˣ) : K)) * ((u : K)) * (-((u⁻¹ : Kˣ) : K)) * (-((v⁻¹ : Kˣ) : K)) +
        ((-((u⁻¹ : Kˣ) : K)) * ((u : K) * ((v⁻¹ : Kˣ) : K)) * (-((u⁻¹ : Kˣ) : K)) * (-((v⁻¹ : Kˣ) : K)) +
        (((v : K)) * ((u : K)) * ((v : K) * ((u⁻¹ : Kˣ) : K)) * ((u : K)) +
        (((v : K)) * ((u : K)) * (-((u⁻¹ : Kˣ) : K)) * ((u : K) * ((v⁻¹ : Kˣ) : K)) + 0))) =
      ((u : K) * v + ((u⁻¹ : Kˣ) : K) * ((v⁻¹ : Kˣ) : K)) * ((v : K) - ((v⁻¹ : Kˣ) : K))
    simp only [Units.val_inv_eq_inv_val]
    field_simp
    ring
  · refine b11.trans ?_
    change ((v : K) * ((u⁻¹ : Kˣ) : K)) * (-((v⁻¹ : Kˣ) : K)) * (-((u⁻¹ : Kˣ) : K)) * (-((v⁻¹ : Kˣ) : K)) +
        (((v : K)) * ((u : K) * ((v⁻¹ : Kˣ) : K)) * ((v : K)) * ((u : K)) +
        (((v : K)) * (-((v⁻¹ : Kˣ) : K)) * ((v : K) * ((u⁻¹ : Kˣ) : K)) * ((u : K)) +
        (((v : K)) * (-((v⁻¹ : Kˣ) : K)) * (-((u⁻¹ : Kˣ) : K)) * ((u : K) * ((v⁻¹ : Kˣ) : K)) + 0))) =
      ((u : K) * v + ((u⁻¹ : Kˣ) : K) * ((v⁻¹ : Kˣ) : K)) * ((u : K) - ((u⁻¹ : Kˣ) : K))
    simp only [Units.val_inv_eq_inv_val]
    field_simp
    ring
  · refine b12.trans ?_
    change (1) * (-((v⁻¹ : Kˣ) : K)) * (-((u⁻¹ : Kˣ) : K)) * (-((v⁻¹ : Kˣ) : K)) +
        (((v : K)) * (-((v⁻¹ : Kˣ) : K)) * (-((u⁻¹ : Kˣ) : K)) * (1) +
        (((v : K)) * (-((v⁻¹ : Kˣ) : K)) * (1) * ((u : K)) +
        (((v : K)) * (1) * ((v : K)) * ((u : K)) + 0))) =
      ((u : K) * v + ((u⁻¹ : Kˣ) : K) * ((v⁻¹ : Kˣ) : K)) * ((v : K) - ((v⁻¹ : Kˣ) : K))
    simp only [Units.val_inv_eq_inv_val]
    field_simp
    ring
  · refine b13.trans ?_
    change (-((u⁻¹ : Kˣ) : K)) * (1) * (-((u⁻¹ : Kˣ) : K)) * (-((v⁻¹ : Kˣ) : K)) +
        ((1) * ((u : K)) * (-((u⁻¹ : Kˣ) : K)) * (-((v⁻¹ : Kˣ) : K)) +
        (((v : K)) * ((u : K)) * (-((u⁻¹ : Kˣ) : K)) * (1) +
        (((v : K)) * ((u : K)) * (1) * ((u : K)) + 0))) =
      ((u : K) * v + ((u⁻¹ : Kˣ) : K) * ((v⁻¹ : Kˣ) : K)) * ((u : K) - ((u⁻¹ : Kˣ) : K))
    simp only [Units.val_inv_eq_inv_val]
    field_simp
    ring
  · refine b20.trans ?_
    change ((v : K) * ((u⁻¹ : Kˣ) : K)) * ((u : K)) * ((v : K)) * (-((v⁻¹ : Kˣ) : K)) +
        ((-((u⁻¹ : Kˣ) : K)) * ((u : K) * ((v⁻¹ : Kˣ) : K)) * ((v : K)) * (-((v⁻¹ : Kˣ) : K)) +
        ((-((u⁻¹ : Kˣ) : K)) * (-((v⁻¹ : Kˣ) : K)) * ((v : K) * ((u⁻¹ : Kˣ) : K)) * (-((v⁻¹ : Kˣ) : K)) +
        (((v : K)) * ((u : K)) * ((v : K)) * ((u : K) * ((v⁻¹ : Kˣ) : K)) + 0))) =
      ((u : K) * v + ((u⁻¹ : Kˣ) : K) * ((v⁻¹ : Kˣ) : K)) * ((u : K) - ((u⁻¹ : Kˣ) : K))
    simp only [Units.val_inv_eq_inv_val]
    field_simp
    ring
  · refine b21.trans ?_
    change ((v : K) * ((u⁻¹ : Kˣ) : K)) * ((u : K)) * (-((u⁻¹ : Kˣ) : K)) * (-((v⁻¹ : Kˣ) : K)) +
        ((-((u⁻¹ : Kˣ) : K)) * ((u : K) * ((v⁻¹ : Kˣ) : K)) * (-((u⁻¹ : Kˣ) : K)) * (-((v⁻¹ : Kˣ) : K)) +
        (((v : K)) * ((u : K)) * ((v : K) * ((u⁻¹ : Kˣ) : K)) * ((u : K)) +
        (((v : K)) * ((u : K)) * (-((u⁻¹ : Kˣ) : K)) * ((u : K) * ((v⁻¹ : Kˣ) : K)) + 0))) =
      ((u : K) * v + ((u⁻¹ : Kˣ) : K) * ((v⁻¹ : Kˣ) : K)) * ((v : K) - ((v⁻¹ : Kˣ) : K))
    simp only [Units.val_inv_eq_inv_val]
    field_simp
    ring
  · refine b22.trans ?_
    change (-((u⁻¹ : Kˣ) : K)) * (1) * (-((u⁻¹ : Kˣ) : K)) * (-((v⁻¹ : Kˣ) : K)) +
        ((1) * ((u : K)) * (-((u⁻¹ : Kˣ) : K)) * (-((v⁻¹ : Kˣ) : K)) +
        (((v : K)) * ((u : K)) * (-((u⁻¹ : Kˣ) : K)) * (1) +
        (((v : K)) * ((u : K)) * (1) * ((u : K)) + 0))) =
      ((u : K) * v + ((u⁻¹ : Kˣ) : K) * ((v⁻¹ : Kˣ) : K)) * ((u : K) - ((u⁻¹ : Kˣ) : K))
    simp only [Units.val_inv_eq_inv_val]
    field_simp
    ring
  · refine b23.trans ?_
    change (-((u⁻¹ : Kˣ) : K)) * (-((v⁻¹ : Kˣ) : K)) * (1) * (-((v⁻¹ : Kˣ) : K)) +
        ((-((u⁻¹ : Kˣ) : K)) * (1) * ((v : K)) * (-((v⁻¹ : Kˣ) : K)) +
        ((1) * ((u : K)) * ((v : K)) * (-((v⁻¹ : Kˣ) : K)) +
        (((v : K)) * ((u : K)) * ((v : K)) * (1) + 0))) =
      ((u : K) * v + ((u⁻¹ : Kˣ) : K) * ((v⁻¹ : Kˣ) : K)) * ((v : K) - ((v⁻¹ : Kˣ) : K))
    simp only [Units.val_inv_eq_inv_val]
    field_simp
    ring
  · refine b30.trans ?_
    change ((v : K) * ((u⁻¹ : Kˣ) : K)) * ((u : K)) * ((v : K)) * ((u : K)) +
        ((-((u⁻¹ : Kˣ) : K)) * ((u : K) * ((v⁻¹ : Kˣ) : K)) * ((v : K)) * ((u : K)) +
        ((-((u⁻¹ : Kˣ) : K)) * (-((v⁻¹ : Kˣ) : K)) * ((v : K) * ((u⁻¹ : Kˣ) : K)) * ((u : K)) +
        ((-((u⁻¹ : Kˣ) : K)) * (-((v⁻¹ : Kˣ) : K)) * (-((u⁻¹ : Kˣ) : K)) * ((u : K) * ((v⁻¹ : Kˣ) : K)) + 0))) =
      ((u : K) * v + ((u⁻¹ : Kˣ) : K) * ((v⁻¹ : Kˣ) : K)) * ((v : K) - ((v⁻¹ : Kˣ) : K))
    simp only [Units.val_inv_eq_inv_val]
    field_simp
    ring
  · refine b31.trans ?_
    change ((v : K) * ((u⁻¹ : Kˣ) : K)) * ((u : K)) * ((v : K)) * (-((v⁻¹ : Kˣ) : K)) +
        ((-((u⁻¹ : Kˣ) : K)) * ((u : K) * ((v⁻¹ : Kˣ) : K)) * ((v : K)) * (-((v⁻¹ : Kˣ) : K)) +
        ((-((u⁻¹ : Kˣ) : K)) * (-((v⁻¹ : Kˣ) : K)) * ((v : K) * ((u⁻¹ : Kˣ) : K)) * (-((v⁻¹ : Kˣ) : K)) +
        (((v : K)) * ((u : K)) * ((v : K)) * ((u : K) * ((v⁻¹ : Kˣ) : K)) + 0))) =
      ((u : K) * v + ((u⁻¹ : Kˣ) : K) * ((v⁻¹ : Kˣ) : K)) * ((u : K) - ((u⁻¹ : Kˣ) : K))
    simp only [Units.val_inv_eq_inv_val]
    field_simp
    ring
  · refine b32.trans ?_
    change (-((u⁻¹ : Kˣ) : K)) * (-((v⁻¹ : Kˣ) : K)) * (1) * (-((v⁻¹ : Kˣ) : K)) +
        ((-((u⁻¹ : Kˣ) : K)) * (1) * ((v : K)) * (-((v⁻¹ : Kˣ) : K)) +
        ((1) * ((u : K)) * ((v : K)) * (-((v⁻¹ : Kˣ) : K)) +
        (((v : K)) * ((u : K)) * ((v : K)) * (1) + 0))) =
      ((u : K) * v + ((u⁻¹ : Kˣ) : K) * ((v⁻¹ : Kˣ) : K)) * ((v : K) - ((v⁻¹ : Kˣ) : K))
    simp only [Units.val_inv_eq_inv_val]
    field_simp
    ring
  · refine b33.trans ?_
    change (-((u⁻¹ : Kˣ) : K)) * (-((v⁻¹ : Kˣ) : K)) * (-((u⁻¹ : Kˣ) : K)) * (1) +
        ((-((u⁻¹ : Kˣ) : K)) * (-((v⁻¹ : Kˣ) : K)) * (1) * ((u : K)) +
        ((-((u⁻¹ : Kˣ) : K)) * (1) * ((v : K)) * ((u : K)) +
        ((1) * ((u : K)) * ((v : K)) * ((u : K)) + 0))) =
      ((u : K) * v + ((u⁻¹ : Kˣ) : K) * ((v⁻¹ : Kˣ) : K)) * ((u : K) - ((u⁻¹ : Kˣ) : K))
    simp only [Units.val_inv_eq_inv_val]
    field_simp
    ring

noncomputable section

/-- The variable of the first component. -/
abbrev firstVariable : (AddMonoidAlgebra ℤ (torusDiagram.Component → ℤ))ˣ :=
  componentVariable torusDiagram (torusDiagram.componentOf ((0 : Fin 4), 0))

/-- The variable of the second component. -/
abbrev secondVariable : (AddMonoidAlgebra ℤ (torusDiagram.Component → ℤ))ˣ :=
  componentVariable torusDiagram (torusDiagram.componentOf ((0 : Fin 4), 1))

/-- The Laurent polynomial `t₀ t₁ + t₀⁻¹ t₁⁻¹`. -/
def torusPolynomial : AddMonoidAlgebra ℤ (torusDiagram.Component → ℤ) :=
  (firstVariable : AddMonoidAlgebra ℤ (torusDiagram.Component → ℤ)) * secondVariable +
    (firstVariable⁻¹ : (AddMonoidAlgebra ℤ (torusDiagram.Component → ℤ))ˣ) *
      ((secondVariable⁻¹ : (AddMonoidAlgebra ℤ (torusDiagram.Component → ℤ))ˣ) :
        AddMonoidAlgebra ℤ (torusDiagram.Component → ℤ))

/-- The potential function of the torus link of type `(2, 4)` is `t₀ t₁ + t₀⁻¹ t₁⁻¹`. -/
theorem isPotentialPolynomial_torus :
    IsPotentialPolynomial torusDiagram torusOrientation torusPolynomial := by
  have hl : torusDiagram.loops = 0 := by decide
  rintro (b | k)
  · have hx : (fun d => componentVariable torusDiagram (torusDiagram.componentOf d)) =
        fun d => bif side d then firstVariable else secondVariable := by
      funext d
      rw [componentOf_eq d]
      cases side d <;> rfl
    have hb := congrFun hx b
    simp only [Sum.elim_inl] at hb ⊢
    rw [hx, hb]
    let f : AddMonoidAlgebra ℤ (torusDiagram.Component → ℤ) →+*
        FractionRing (AddMonoidAlgebra ℤ (torusDiagram.Component → ℤ)) := algebraMap _ _
    have hf : Function.Injective f :=
      IsFractionRing.injective _ (FractionRing (AddMonoidAlgebra ℤ (torusDiagram.Component → ℤ)))
    apply hf
    rw [ConwayPotentialSanity.map_potentialSum]
    have hm : (fun e : torusDiagram.Dart =>
        Units.map (f : AddMonoidAlgebra ℤ (torusDiagram.Component → ℤ) →*
            FractionRing (AddMonoidAlgebra ℤ (torusDiagram.Component → ℤ)))
          (bif side e then firstVariable else secondVariable)) =
        fun e => bif side e then Units.map (f : AddMonoidAlgebra ℤ (torusDiagram.Component → ℤ) →*
              FractionRing (AddMonoidAlgebra ℤ (torusDiagram.Component → ℤ))) firstVariable
          else Units.map (f : AddMonoidAlgebra ℤ (torusDiagram.Component → ℤ) →*
              FractionRing (AddMonoidAlgebra ℤ (torusDiagram.Component → ℤ))) secondVariable := by
      funext e
      cases side e <;> rfl
    rw [hm, potentialSum_field]
    cases side b <;>
      simp only [torusPolynomial, map_mul, map_add, map_sub, Units.coe_map, Units.coe_map_inv,
        MonoidHom.coe_coe, cond_true, cond_false]
  · exact absurd k.isLt (by omega)

/-- The exponents of the monomial `t₀ t₁` are `1` at both components. -/
theorem exponent_eq :
    (Pi.single (torusDiagram.componentOf ((0 : Fin 4), 0)) (1 : ℤ) +
      Pi.single (torusDiagram.componentOf ((0 : Fin 4), 1)) 1 : torusDiagram.Component → ℤ) =
      fun _ => 1 := by
  have key : ∀ a : torusDiagram.Component,
      (if a = torusDiagram.componentOf ((0 : Fin 4), 0) then (1 : ℤ) else 0) +
        (if a = torusDiagram.componentOf ((0 : Fin 4), 1) then 1 else 0) = 1 := by
    decide +kernel
  funext a
  simpa [Pi.single_apply] using key a

/-- The mixed derivative of `(t₀ t₁)^(1/2) + (t₀ t₁)^(-1/2)` at `(1, 1)` is `1 / 2`. -/
theorem mixedDerivative_torus : mixedDerivative torusPolynomial = 1 / 2 := by
  have hc : Fintype.card torusDiagram.Component = 2 := by decide +kernel
  have hP : torusPolynomial = AddMonoidAlgebra.single (fun _ => (1 : ℤ)) 1 +
      AddMonoidAlgebra.single (fun _ => (-1 : ℤ)) 1 := by
    rw [← exponent_eq]
    have h : (fun _ : torusDiagram.Component => (-1 : ℤ)) =
        -(Pi.single (torusDiagram.componentOf ((0 : Fin 4), 0)) (1 : ℤ)) +
          -(Pi.single (torusDiagram.componentOf ((0 : Fin 4), 1)) 1) := by
      rw [← neg_add, exponent_eq]
      rfl
    rw [h]
    simp [torusPolynomial, componentVariable, AddMonoidAlgebra.single_mul_single]
  have hne : (fun _ : torusDiagram.Component => (1 : ℤ)) ≠ fun _ => (-1 : ℤ) := by
    intro e
    simpa using congrFun e (torusDiagram.componentOf ((0 : Fin 4), 0))
  rw [hP, mixedDerivative, AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index'
    (fun _ => by simp) (fun _ b c => by push_cast; ring)]
  simp [AddMonoidAlgebra.coeff_single, Finset.prod_const, hc]
  norm_num

/-- There is a link of two components in the 3-sphere with this diagram. -/
theorem exists_link_torus : ∃ L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2,
    torusDiagram.IsDiagramOfSphere torusOrientation L := by
  obtain ⟨K, hK⟩ := Braid.ClosedBraid.exists_isClosedBraid_of_card (k := 2) torusWord
    (by decide +kernel)
  exact ⟨K.toSphere, K, Knot.Link.IsotopicB.refl _, hK.isDiagramOf⟩

end

end Lescop.Witnesses
