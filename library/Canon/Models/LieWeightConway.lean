import Canon.Topology.Knot.Khovanov.Basic
import Canon.Topology.Knot.Polynomial.Homfly
import Mathlib.Algebra.Polynomial.AlgebraMap
import Canon.Topology.Knot.Polynomial.Existence.Values
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv


noncomputable section

namespace LieWeightConway

open Khovanov
open Khovanov.Code
open Khovanov.PlaneDiagram

/-- The Conway polynomial of a plane diagram, computed from its code. -/
def conway (P : PlaneDiagram) :
    Polynomial ℤ :=
  Params.wval
    (conwayParams (Polynomial ℤ) Polynomial.X).value
    1 (ocode P)

variable {P Q : PlaneDiagram}

/-- The polynomial `conway` is unchanged by plane isotopy. -/
theorem conway_eq_of_isotopic (iso : P.Isotopic Q) : conway P = conway Q := by
  unfold conway
  refine wval_isotopic
    (conwayParams (Polynomial ℤ) Polynomial.X).isVal_value 1 iso

/-- The polynomial `conway` is unchanged by each Reidemeister move. -/
theorem conway_eq_of_reidemeisterMove (move : P.ReidemeisterMove Q) :
    conway P = conway Q := by
  unfold conway
  refine wval_reidemeister
    (conwayParams (Polynomial ℤ) Polynomial.X).isVal_value 1 (one_mul _) move

/-- Conway's skein relation `∇(L₊) - ∇(L₋) = z ∇(L₀)` holds for `conway` on every skein
triple of plane diagrams. -/
theorem conway_sub_conway_of_isSkeinTriple
    {S : Set (ℝ × ℝ)} {p : ℝ × ℝ} {Lp Lm Lo : PlaneDiagram}
    (triple : PlaneDiagram.IsSkeinTriple S p Lp Lm Lo) :
    conway Lp - conway Lm = Polynomial.X * conway Lo := by
  have rel : conway Lp =
      (↑(1 : (Polynomial ℤ)ˣ) : Polynomial ℤ) ^ 2 * conway Lm +
        (↑(1 : (Polynomial ℤ)ˣ) : Polynomial ℤ) * Polynomial.X * conway Lo :=
    wval_skeinTriple
      (conwayParams (Polynomial ℤ) Polynomial.X).isVal_value 1 triple
  simp only [Units.val_one, one_pow, one_mul] at rel
  exact sub_eq_iff_eq_add'.mpr rel

/-- On a crossingless diagram of the unknot, `conway` takes the value `1`. -/
theorem conway_of_isTrivialKnot (triv : P.IsTrivialKnot) :
    conway P = 1 := by
  have ⟨noCode, circles⟩ := code_trivial triv
  refine wval_empty_code
    (conwayParams (Polynomial ℤ) Polynomial.X).isVal_value 1 noCode ?_
  exact circles.le

/-- On a diagram without components, `conway` takes the value `1`. -/
theorem conway_of_n_eq_zero (none : P.n = 0) :
    conway P = 1 := by
  have ⟨noCode, circles⟩ := code_empty none
  refine wval_empty_code
    (conwayParams (Polynomial ℤ) Polynomial.X).isVal_value 1 noCode ?_
  omega

theorem conway_of_crossings_eq_empty (flat : P.crossings = ∅) :
    conway P = 0 ^ (P.n - 1) := by
  refine wval_of_crossings_eq_empty _ _ flat

section Unlink

open Real

theorem hasDerivAt_angle (x : ℝ) :
    HasDerivAt (fun v => 2 * π * v) (2 * π) x := by
  have lin := (hasDerivAt_id' x).const_mul (2 * π)
  simpa only [mul_one] using lin

theorem angle_add_one (x : ℝ) :
    2 * π * (x + 1) = 2 * π * x + 2 * π := by
  ring

theorem exists_int_of_sin_cos {x y : ℝ}
    (sinEq : sin (2 * π * x) = sin (2 * π * y))
    (cosEq : cos (2 * π * x) = cos (2 * π * y)) :
    ∃ n : ℤ, y = x + n := by
  have full : cos (2 * π * y - 2 * π * x) = 1 :=
    calc cos (2 * π * y - 2 * π * x)
        = cos (2 * π * y) ^ 2 + sin (2 * π * y) ^ 2 := by
          rw [Real.cos_sub, sinEq, cosEq]
          ring
      _ = 1 := Real.cos_sq_add_sin_sq _
  obtain ⟨n, turns⟩ := (Real.cos_eq_one_iff _).1 full
  have scaled : 2 * π * y = 2 * π * (x + n) := by
    linear_combination (-1 : ℝ) * turns
  exact ⟨n, mul_left_cancel₀ Real.two_pi_pos.ne' scaled⟩

/-- The unit circle in the plane, moved `3 * k` to the right, at height `0`. -/
def unlinkFun (k : ℕ) (x : ℝ) : (ℝ × ℝ) × ℝ :=
  ((cos (2 * π * x) + 3 * k, sin (2 * π * x)), 0)

theorem unlink_velocity (k : ℕ) (x : ℝ) :
    deriv (fun v => (unlinkFun k v).1) x =
      (-sin (2 * π * x) * (2 * π), cos (2 * π * x) * (2 * π)) := by
  have horizontal := (hasDerivAt_angle x).cos.add_const (3 * (k : ℝ))
  have vertical := (hasDerivAt_angle x).sin
  exact HasDerivAt.deriv (horizontal.prodMk vertical)

theorem unlink_proj_eq {k l : ℕ} {x y : ℝ}
    (meet : (unlinkFun k x).1 = (unlinkFun l y).1) :
    unlinkFun k x = unlinkFun l y :=
  Prod.ext meet rfl

theorem unlink_index_eq {k l : ℕ} {x y : ℝ}
    (meet : (unlinkFun k x).1 = (unlinkFun l y).1) : k = l := by
  by_contra differ
  have abscissa : cos (2 * π * x) + 3 * (k : ℝ) = cos (2 * π * y) + 3 * (l : ℝ) :=
    congrArg Prod.fst meet
  have lowX := Real.neg_one_le_cos (2 * π * x)
  have highX := Real.cos_le_one (2 * π * x)
  have lowY := Real.neg_one_le_cos (2 * π * y)
  have highY := Real.cos_le_one (2 * π * y)
  obtain less | more : k < l ∨ l < k := Nat.lt_or_gt_of_ne differ
  · have gap : (k : ℝ) + 1 ≤ l := by exact_mod_cast less
    linarith
  · have gap : (l : ℝ) + 1 ≤ k := by exact_mod_cast more
    linarith

/-- The diagram made of `N` disjoint round circles. -/
def unlinkDiagram (N : ℕ) : PlaneDiagram where
  n := N
  toFun c := unlinkFun c
  smooth _ := by unfold unlinkFun; fun_prop
  periodic _ x := by
    simp only [unlinkFun, angle_add_one, cos_add_two_pi, sin_add_two_pi]
  eq c d x y same := by
    have idx := unlink_index_eq (congrArg Prod.fst same)
    have abscissa := congrArg (·.1.1) same
    simp only [unlinkFun, idx] at abscissa
    refine ⟨Fin.ext idx, exists_int_of_sin_cos (congrArg (·.1.2) same) ?_⟩
    linarith
  deriv_ne_zero c x := by
    change deriv (fun v => (unlinkFun c v).1) x ≠ 0
    intro vanish
    rw [unlink_velocity] at vanish
    have velX : -sin (2 * π * x) * (2 * π) = 0 := congrArg Prod.fst vanish
    have velY : cos (2 * π * x) * (2 * π) = 0 := congrArg Prod.snd vanish
    have sinZero : sin (2 * π * x) = 0 :=
      neg_eq_zero.1 ((mul_eq_zero.1 velX).resolve_right Real.two_pi_pos.ne')
    have cosZero : cos (2 * π * x) = 0 :=
      (mul_eq_zero.1 velY).resolve_right Real.two_pi_pos.ne'
    have pyth := Real.sin_sq_add_cos_sq (2 * π * x)
    rw [sinZero, cosZero] at pyth
    norm_num at pyth
  no_triple _ _ _ _ _ _ meet _ := Or.inl <| unlink_proj_eq meet
  transverse _ _ _ _ meet apart := (apart (unlink_proj_eq meet)).elim
  finite := Set.finite_empty.subset
    fun _ ⟨_, _, x, y, onX, onY, apart⟩ =>
      apart (unlink_proj_eq (onX.trans onY.symm))

theorem unlinkDiagram_crossings (N : ℕ) :
    (unlinkDiagram N).crossings = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro _ ⟨_, _, x, y, onX, onY, apart⟩
  exact apart (unlink_proj_eq (onX.trans onY.symm))

end Unlink

theorem conway_unlinkDiagram_two :
    conway (unlinkDiagram 2) = 0 :=
  calc conway (unlinkDiagram 2)
      = 0 ^ ((unlinkDiagram 2).n - 1) :=
        conway_of_crossings_eq_empty (unlinkDiagram_crossings 2)
    _ = 0 := pow_one _

theorem conway_unlinkDiagram_one :
    conway (unlinkDiagram 1) = 1 :=
  calc conway (unlinkDiagram 1)
      = 0 ^ ((unlinkDiagram 1).n - 1) :=
        conway_of_crossings_eq_empty (unlinkDiagram_crossings 1)
    _ = 1 := pow_zero _

end LieWeightConway
