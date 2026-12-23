import Canon.Lemmas.Topology.IntervalAut
import Mathlib.Topology.Algebra.Constructions
import Mathlib.Topology.Order.IntermediateValue

/-!
# Invertible self-maps of the unit interval

The invertible elements of the monoid of self-maps of the unit interval are its
homeomorphisms. Each is strictly increasing or strictly decreasing, and the orientation
`unitInterval.orientationHom`, `1` on the increasing ones and `-1` on the decreasing ones, is a
continuous homomorphism to `{1, -1}`. The flip `r ↦ 1 - r` has orientation `-1`: it is not
joined to the identity by a path of homeomorphisms, although it is by a path of self-maps.
-/

noncomputable section

open unitInterval

namespace unitInterval

/-- An invertible self-map of the interval is injective. -/
theorem injective_of_unit (u : (ContinuousMap.HomotopyAut I)ˣ) : Function.Injective u.1.1 :=
  Function.LeftInverse.injective (g := (u⁻¹ : (ContinuousMap.HomotopyAut I)ˣ).1.1) fun r =>
    congrArg (fun f : ContinuousMap.HomotopyAut I => f.1 r) u.inv_mul

/-- An invertible self-map of the interval is strictly increasing or strictly decreasing. -/
theorem strictMono_or_strictAnti (u : (ContinuousMap.HomotopyAut I)ˣ) :
    StrictMono u.1.1 ∨ StrictAnti u.1.1 :=
  Continuous.strictMono_of_inj_boundedOrder' u.1.1.continuous (injective_of_unit u)

open Classical in
/-- The orientation of an invertible self-map of the interval: `1` if it is increasing and `-1`
if it is decreasing. -/
def orientation (u : (ContinuousMap.HomotopyAut I)ˣ) : ℤˣ :=
  if u.1.1 0 < u.1.1 1 then 1 else -1

/-- An invertible self-map of the interval that is strictly increasing has the orientation `1`. -/
theorem orientation_of_strictMono {u : (ContinuousMap.HomotopyAut I)ˣ} (h : StrictMono u.1.1) :
    orientation u = 1 :=
  if_pos (h zero_lt_one)

/-- An invertible self-map of the interval that is strictly decreasing has the orientation `-1`. -/
theorem orientation_of_strictAnti {u : (ContinuousMap.HomotopyAut I)ˣ} (h : StrictAnti u.1.1) :
    orientation u = -1 :=
  if_neg (not_lt_of_gt (h zero_lt_one))

/-- The orientation of a product of invertible self-maps of the interval is the product of their
orientations. -/
theorem orientation_mul (u v : (ContinuousMap.HomotopyAut I)ˣ) :
    orientation (u * v) = orientation u * orientation v := by
  have hc : (u * v).1.1 = fun r => u.1.1 (v.1.1 r) := rfl
  rcases strictMono_or_strictAnti u with hu | hu <;>
    rcases strictMono_or_strictAnti v with hv | hv
  · rw [orientation_of_strictMono hu, orientation_of_strictMono hv,
      orientation_of_strictMono (by rw [hc]; exact hu.comp hv), one_mul]
  · rw [orientation_of_strictMono hu, orientation_of_strictAnti hv,
      orientation_of_strictAnti (by rw [hc]; exact hu.comp_strictAnti hv), one_mul]
  · rw [orientation_of_strictAnti hu, orientation_of_strictMono hv,
      orientation_of_strictAnti (by rw [hc]; exact hu.comp_strictMono hv), mul_one]
  · rw [orientation_of_strictAnti hu, orientation_of_strictAnti hv,
      orientation_of_strictMono (by rw [hc]; exact hu.comp hv)]
    rfl

/-- The orientation of the invertible self-maps of the interval, a homomorphism to
`{1, -1}`. -/
def orientationHom : (ContinuousMap.HomotopyAut I)ˣ →* ℤˣ where
  toFun := orientation
  map_one' := orientation_of_strictMono (u := 1) fun _ _ h => h
  map_mul' := orientation_mul

/-- Evaluation at a point `r` is continuous on the group of invertible self-maps of the interval. -/
theorem continuous_eval_unit (r : I) :
    Continuous fun u : (ContinuousMap.HomotopyAut I)ˣ => u.1.1 r :=
  (ContinuousMap.HomotopyAut.continuous_eval r).comp Units.continuous_val

/-- The orientation is continuous. -/
theorem continuous_orientationHom : Continuous orientationHom := by
  refine continuous_discrete_rng.2 fun b => ?_
  have h1 : orientationHom ⁻¹' {1} = {u | u.1.1 0 < u.1.1 1} := by
    ext u
    constructor
    · intro h
      by_contra hlt
      have h' : orientation u = -1 := if_neg hlt
      exact absurd (h'.symm.trans h) (by decide)
    · exact fun h => if_pos h
  have h2 : orientationHom ⁻¹' {-1} = {u | u.1.1 1 < u.1.1 0} := by
    ext u
    constructor
    · intro h
      by_contra hlt
      have hne : u.1.1 0 ≠ u.1.1 1 := fun h0 => absurd (injective_of_unit u h0) (by simp)
      have h' : orientation u = 1 := if_pos (lt_of_le_of_ne (not_lt.1 hlt) hne)
      exact absurd (h'.symm.trans h) (by decide)
    · exact fun h => if_neg (not_lt_of_gt h)
  rcases Int.units_eq_one_or b with rfl | rfl
  · rw [h1]
    exact isOpen_lt (continuous_eval_unit 0) (continuous_eval_unit 1)
  · rw [h2]
    exact isOpen_lt (continuous_eval_unit 1) (continuous_eval_unit 0)

/-- The flip `r ↦ 1 - r`, as an invertible self-map of the interval. -/
def flipUnit : (ContinuousMap.HomotopyAut I)ˣ :=
  ⟨flipAut, flipAut, flipAut_mul_self, flipAut_mul_self⟩

/-- The flip is its own inverse in the group of invertible self-maps of the interval. -/
theorem flipUnit_mul_self : flipUnit * flipUnit = 1 :=
  Units.ext flipAut_mul_self

/-- The flip reverses the orientation. -/
theorem orientationHom_flipUnit : orientationHom flipUnit = -1 :=
  orientation_of_strictAnti fun a b h => by
    show σ b < σ a
    exact Subtype.mk_lt_mk.2 (sub_lt_sub_left (Subtype.mk_lt_mk.1 h) 1)

end unitInterval

end
