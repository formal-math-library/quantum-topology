/-
The surgery formula on a framed link diagram does not depend on the orientation of the diagram.
-/
import Canon.WRT.Bracket
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Changing the orientation of a framed link diagram

Two orientations of a link diagram differ by reversing some of its components.  Reversing a
component keeps the signs of its crossings with itself and changes the signs of its crossings
with the other components.  So the writhe of each component is the same for the two
orientations, and the linking matrix for one is the linking matrix for the other conjugated by a
diagonal matrix of signs; the two matrices have the same characteristic polynomial.  Hence the
coloured bracket and the number given by the surgery formula do not depend on the orientation.

## Main results

* `Diagram.PD.Orientation.relSign`: the sign by which two orientations differ on a component.
* `Diagram.PD.linking_eq_relSign_mul`, `Diagram.PD.linking_self_eq`: the linking numbers and the
  writhes of the components for two orientations.
* `WRT.colouredSum_orientation`, `WRT.diagramInvariant_orientation`: the coloured bracket and the
  surgery formula do not depend on the orientation.
-/

namespace Diagram.PD

variable {D : PD} (o o' : D.Orientation)

/-- Two orientations agree at both ends of an arc or at neither. -/
theorem Orientation.agree_edge (d : D.Dart) :
    (o.out (D.edge d) == o'.out (D.edge d)) = (o.out d == o'.out d) := by
  rw [o.out_edge, o'.out_edge]
  cases o.out d <;> cases o'.out d <;> rfl

/-- Two orientations agree at both ends of a strand through a crossing or at neither. -/
theorem Orientation.agree_opp (d : D.Dart) :
    (o.out (D.opp d) == o'.out (D.opp d)) = (o.out d == o'.out d) := by
  rw [o.out_opp, o'.out_opp]
  cases o.out d <;> cases o'.out d <;> rfl

/-- Two orientations agree at all the darts of a component or at none. -/
theorem Orientation.agree_of_rel {d d' : D.Dart} (h : D.componentSetoid.r d d') :
    (o.out d == o'.out d) = (o.out d' == o'.out d') := by
  induction h with
  | rel x y hxy =>
    rcases hxy with rfl | rfl
    · exact (Orientation.agree_edge o o' x).symm
    · exact (Orientation.agree_opp o o' x).symm
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

/-- The sign by which the orientations `o` and `o'` differ on a component: `1` if they give a
component with crossings the same direction and `-1` if they give it opposite directions; on the
components without crossings, which do not enter the linking numbers, it is `1`. -/
def Orientation.relSign : D.Component → ℤ :=
  Sum.elim
    (Quotient.lift (fun d => if o.out d == o'.out d then (1 : ℤ) else -1) fun d d' h => by
      rw [Orientation.agree_of_rel o o' h])
    fun _ => 1

/-- The relative sign of two orientations on the component through a dart. -/
theorem Orientation.relSign_componentOf (d : D.Dart) :
    o.relSign o' (D.componentOf d) = if o.out d == o'.out d then 1 else -1 :=
  rfl

/-- The relative sign of two orientations on a component is `1` or `-1`. -/
theorem Orientation.relSign_mul_self (c : D.Component) : o.relSign o' c * o.relSign o' c = 1 := by
  rcases c with q | k
  · induction q using Quotient.inductionOn with
    | h d =>
      change (if o.out d == o'.out d then (1 : ℤ) else -1) *
        (if o.out d == o'.out d then (1 : ℤ) else -1) = 1
      split_ifs <;> norm_num
  · exact one_mul 1

/-- The sign of a crossing for the orientation `o'` is its sign for `o` times the relative signs
of the two orientations on the components of its two strands. -/
theorem sign_eq_relSign_mul (c : D.Crossing) :
    D.sign o' c =
      o.relSign o' (D.overComponent c) * o.relSign o' (D.underComponent c) * D.sign o c := by
  have key : ∀ a b a' b' t : Bool,
      (if (a' == b') != t then (1 : ℤ) else -1) =
        (if (if t then b else a) == (if t then b' else a') then (1 : ℤ) else -1) *
          (if (if t then a else b) == (if t then a' else b') then (1 : ℤ) else -1) *
          (if (a == b) != t then (1 : ℤ) else -1) := by decide
  have h := key (o.out (c, 0)) (o.out (c, 1)) (o'.out (c, 0)) (o'.out (c, 1)) (D.oddOver c)
  unfold sign overComponent underComponent
  rw [Orientation.relSign_componentOf, Orientation.relSign_componentOf, h]
  cases D.oddOver c <;> rfl

/-- The linking number of two components for the orientation `o'` is their linking number for
`o` times the relative signs of the two orientations on the two components. -/
theorem linking_eq_relSign_mul (a b : D.Component) :
    D.linking o' a b = o.relSign o' a * o.relSign o' b * D.linking o a b := by
  unfold linking
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  obtain ⟨ha, hb⟩ := (Finset.mem_filter.1 hc).2
  rw [sign_eq_relSign_mul o o', ha, hb]

/-- The writhe of a component does not depend on the orientation of the diagram. -/
theorem linking_self_eq (a : D.Component) : D.linking o' a a = D.linking o a a := by
  rw [linking_eq_relSign_mul o o', Orientation.relSign_mul_self, one_mul]

end Diagram.PD

namespace WRT

open Diagram

section Ring

variable {R : Type*} [CommRing R]

/-- The coloured bracket of a framed link diagram does not depend on the orientation of the
diagram: the orientation enters only through the writhes of the components. -/
theorem colouredSum_orientation (A : Rˣ) (s : Finset ℕ) (D : PD) (o o' : D.Orientation)
    (f : D.Component → ℤ) : colouredSum A s D o f = colouredSum A s D o' f := by
  unfold colouredSum
  simp only [D.linking_self_eq o o']

end Ring

/-- An entry of the linking matrix of a framed diagram for the orientation `o'`: the entry for
`o` times the relative signs of the two orientations on the two components. -/
theorem framedLinkingMatrix_orientation (D : PD) (o o' : D.Orientation) (f : D.Component → ℤ)
    (a b : D.Component) :
    framedLinkingMatrix D o' f a b =
      o.relSign o' a * framedLinkingMatrix D o f a b * o.relSign o' b := by
  unfold framedLinkingMatrix
  simp only [Matrix.of_apply]
  by_cases h : a = b
  · subst h
    rw [if_pos rfl, if_pos rfl, mul_right_comm, PD.Orientation.relSign_mul_self, one_mul]
  · rw [if_neg h, if_neg h, PD.linking_eq_relSign_mul o o', mul_right_comm]

/-- The real linking matrices of a framed diagram for two orientations have the same
characteristic polynomial: one is the other conjugated by a diagonal matrix of signs. -/
theorem charpoly_framedLinkingMatrix_orientation (D : PD) (o o' : D.Orientation)
    (f : D.Component → ℤ) :
    ((framedLinkingMatrix D o' f).map (Int.cast : ℤ → ℝ)).charpoly =
      ((framedLinkingMatrix D o f).map (Int.cast : ℤ → ℝ)).charpoly := by
  set E : Matrix D.Component D.Component ℝ := Matrix.diagonal fun c => (o.relSign o' c : ℝ)
    with hE
  have hEE : E * E = 1 := by
    rw [hE, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext c
    exact_mod_cast PD.Orientation.relSign_mul_self o o' c
  have hM : (framedLinkingMatrix D o' f).map (Int.cast : ℤ → ℝ) =
      E * ((framedLinkingMatrix D o f).map (Int.cast : ℤ → ℝ) * E) := by
    ext a b
    rw [hE, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.map_apply, Matrix.map_apply,
      framedLinkingMatrix_orientation D o o' f a b]
    push_cast
    ring
  rw [hM, Matrix.charpoly_mul_comm, Matrix.mul_assoc, hEE, Matrix.mul_one]

/-- The number given by the surgery formula on a framed link diagram does not depend on the
orientation of the diagram: reversing components keeps their writhes, and conjugates the linking
matrix by a diagonal matrix of signs, which keeps its eigenvalues. -/
theorem diagramInvariant_orientation {K : Type*} [Field K] (A : Kˣ) (r : ℕ) (D : PD)
    (o o' : D.Orientation) (f : D.Component → ℤ) :
    diagramInvariant A r D o f = diagramInvariant A r D o' f := by
  unfold diagramInvariant Matrix.posInertia Matrix.negInertia
  rw [colouredSum_orientation A _ D o o' f, charpoly_framedLinkingMatrix_orientation D o o' f]

end WRT
