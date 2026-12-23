import Canon.Lemmas.YangLeeNet.Corner
import Mathlib.LinearAlgebra.Pi
import Mathlib.Logic.Function.Basic

/-!
# Loop operators of hexagons

A hexagon of a trivalent graph with the edges `E` has six sides, one after the other, and a leg
at the corner between each side and the next. The operator `Hexagon.loop` fuses a `τ` loop into
the sides; it acts on functions of the labellings `E → Bool` of the edges, and vanishes at a
labelling that is not admissible at a corner of the hexagon.

* `Hexagon.loop_loop`: two loops are the trivial loop plus one loop.
* `Hexagon.eq_loop_of_isFixed`: a fixed function takes at a labelling with the first side `τ`
  the value that the loop gives from the labellings with that side trivial.
-/

namespace YangLeeNet

/-- A hexagon in a graph with edges `E`: six distinct sides in their cyclic order and, at the
corner between side `i` and side `i + 1`, a leg that is none of the sides. -/
structure Hexagon (E : Type*) where
  /-- The sides. -/
  side : Fin 6 → E
  /-- The legs. -/
  leg : Fin 6 → E
  side_injective : Function.Injective side
  leg_ne_side : ∀ i j, leg i ≠ side j

namespace Hexagon

variable {E : Type*} (h : Hexagon E)

/-- The labelling `c` with the sides relabelled by `x`. -/
noncomputable def relabel (c : E → Bool) (x : Fin 6 → Bool) : E → Bool :=
  Function.extend h.side x c

@[simp]
theorem relabel_side (c : E → Bool) (x : Fin 6 → Bool) (i : Fin 6) :
    h.relabel c x (h.side i) = x i :=
  h.side_injective.extend_apply x c i

theorem relabel_of_forall_ne (c : E → Bool) (x : Fin 6 → Bool) {e : E} (he : ∀ i, h.side i ≠ e) :
    h.relabel c x e = c e :=
  Function.extend_apply' x c e fun ⟨i, hi⟩ => he i hi

@[simp]
theorem relabel_leg (c : E → Bool) (x : Fin 6 → Bool) (i : Fin 6) :
    h.relabel c x (h.leg i) = c (h.leg i) :=
  h.relabel_of_forall_ne c x fun j => (h.leg_ne_side i j).symm

@[simp]
theorem relabel_relabel (c : E → Bool) (x y : Fin 6 → Bool) :
    h.relabel (h.relabel c x) y = h.relabel c y := by
  funext e
  by_cases he : ∃ i, h.side i = e
  · obtain ⟨i, rfl⟩ := he
    simp
  · push Not at he
    simp [h.relabel_of_forall_ne _ _ he]

theorem relabel_self (c : E → Bool) : h.relabel c (c ∘ h.side) = c := by
  funext e
  by_cases he : ∃ i, h.side i = e
  · obtain ⟨i, rfl⟩ := he
    simp
  · push Not at he
    simp [h.relabel_of_forall_ne _ _ he]

variable {K : Type*} [CommRing K] (p : Param K)

/-- The weight of fusing a `τ` loop into the hexagon, from the labelling `c` to new labels `x`
of the sides. -/
def weightAt (c : E → Bool) (x : Fin 6 → Bool) : K :=
  weight p (c ∘ h.leg) (c ∘ h.side) x

theorem weightAt_relabel (c : E → Bool) (x y : Fin 6 → Bool) :
    h.weightAt p (h.relabel c x) y = weight p (c ∘ h.leg) x y := by
  simp [weightAt, Function.comp_def]

/-- The operator that fuses a `τ` loop into the hexagon, on functions of the labellings. -/
noncomputable def loop : ((E → Bool) → K) →ₗ[K] ((E → Bool) → K) where
  toFun f c := ∑ x, h.weightAt p c x * f (h.relabel c x)
  map_add' f g := funext fun c => by simp [mul_add, Finset.sum_add_distrib]
  map_smul' r f := funext fun c => by simp [Finset.mul_sum, mul_left_comm]

theorem loop_apply (f : (E → Bool) → K) (c : E → Bool) :
    h.loop p f c = ∑ x, h.weightAt p c x * f (h.relabel c x) := rfl

/-- Whether a labelling is admissible at the six corners of the hexagon. -/
def admissibleAt (c : E → Bool) : Bool :=
  decide (∀ i, admissible (c (h.leg i)) (c (h.side i)) (c (h.side (i + 1))) = true)

omit [CommRing K] in
theorem admissibleAt_iff (c : E → Bool) :
    h.admissibleAt c = true ↔
      ∀ i, admissible (c (h.leg i)) (c (h.side i)) (c (h.side (i + 1))) = true := by
  simp [admissibleAt]

/-- A weight vanishes unless the labelling is admissible at every corner before the change. -/
theorem weightAt_eq_zero {c : E → Bool} (hc : h.admissibleAt c = false) (x : Fin 6 → Bool) :
    h.weightAt p c x = 0 := by
  have : ¬ h.admissibleAt c = true := by simp [hc]
  rw [admissibleAt_iff] at this
  push Not at this
  obtain ⟨i, hi⟩ := this
  rw [weightAt, weight]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp [corner, hi]

/-- The trivial loop keeps an admissible labelling and nothing else. -/
theorem sum_labelledWeight_false (f : (E → Bool) → K) (c : E → Bool) :
    ∑ x, labelledWeight p false (c ∘ h.leg) (c ∘ h.side) x * f (h.relabel c x) =
      if h.admissibleAt c then f c else 0 := by
  rw [Finset.sum_eq_single (c ∘ h.side)]
  · rw [h.relabel_self]
    split_ifs with hc
    · rw [admissibleAt_iff] at hc
      simp [labelledWeight, labelledCorner, hc]
    · rw [admissibleAt_iff] at hc
      push Not at hc
      obtain ⟨i, hi⟩ := hc
      rw [labelledWeight, Finset.prod_eq_zero (Finset.mem_univ i), zero_mul]
      simp [labelledCorner, hi]
  · intro x _ hx
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    rw [labelledWeight, Finset.prod_eq_zero (Finset.mem_univ i), zero_mul]
    simp only [labelledCorner, Bool.false_eq_true, if_false]
    refine if_neg fun hh => hi ?_
    simp only [Bool.and_eq_true, beq_iff_eq] at hh
    exact hh.1.2.symm
  · simp

/-- Two `τ` loops in one hexagon are the trivial loop plus one `τ` loop. -/
theorem loop_loop (f : (E → Bool) → K) (c : E → Bool) :
    h.loop p (h.loop p f) c = (if h.admissibleAt c then f c else 0) + h.loop p f c := by
  rw [← h.sum_labelledWeight_false p f c]
  simp only [loop_apply, relabel_relabel, weightAt_relabel, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [← mul_assoc, ← Finset.sum_mul, ← add_mul]
  congr 1
  exact sum_weight_mul_weight_one p _ _ y

/-- A function is fixed by the hexagon when the loop multiplies it by `d`, the value of a loop
around a face with trivial flux. -/
def IsFixed (f : (E → Bool) → K) : Prop :=
  h.loop p f = p.d • f

/-- A fixed function at a labelling with the first side `τ` is `d` times the sum of the loop
weights to the labellings with that side trivial, times their values. -/
theorem eq_loop_of_isFixed {f : (E → Bool) → K} (hf : h.IsFixed p f)
    (h0 : IsUnit (1 + p.d ^ 2)) {c : E → Bool} (hc : c (h.side 0) = true) :
    f c = p.d * ∑ x with x 0 = false, h.weightAt p c x * f (h.relabel c x) := by
  have hfix : ∀ c, ∑ x, h.weightAt p c x * f (h.relabel c x) = p.d * f c := fun c => by
    rw [← loop_apply, hf]; rfl
  have hadm : h.admissibleAt c = false → f c = 0 := by
    intro ha
    have := hfix c
    simp only [h.weightAt_eq_zero p ha, zero_mul, Finset.sum_const_zero] at this
    exact (IsUnit.mul_right_eq_zero p.isUnit_d).1 this.symm
  -- the loop twice, through the trivial label on the first side
  have two : ∑ x with x 0 = false, h.weightAt p c x * (p.d * f (h.relabel c x)) =
      (p.d - 1) ^ 2 * (if h.admissibleAt c then f c else 0) +
        (p.d - 1) * ∑ y with y 0 = true, h.weightAt p c y * f (h.relabel c y) := by
    simp only [← hfix, relabel_relabel, weightAt_relabel, Finset.mul_sum]
    rw [Finset.sum_comm, ← h.sum_labelledWeight_false p f c, Finset.mul_sum]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : Fin 6 → Bool => y 0 = true),
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : Fin 6 → Bool => y 0 = true)
        (fun i => (p.d - 1) ^ 2 * _)]
    rw [add_right_comm, ← Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun y hy => ?_
      simp only [← mul_assoc, ← Finset.sum_mul, ← add_mul]
      congr 1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      exact sum_weight_mul_weight_of_zero p _ _ y hc hy
    · refine Finset.sum_congr rfl fun y hy => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true] at hy
      have hz : labelledWeight p false (c ∘ h.leg) (c ∘ h.side) y = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ 0) ?_
        simp [labelledCorner, hc, hy]
      rw [hz, zero_mul, mul_zero]
      refine Finset.sum_eq_zero fun x hx => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      refine mul_eq_zero_of_right _ (mul_eq_zero_of_left ?_ _)
      exact Finset.prod_eq_zero (Finset.mem_univ 0) (by simp [corner, hx, hy])
  have hsplit := hfix c
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : Fin 6 → Bool => y 0 = true)]
    at hsplit
  simp only [Bool.not_eq_true] at hsplit
  simp only [mul_left_comm _ p.d, ← Finset.mul_sum] at two
  rcases ha : h.admissibleAt c with _ | _
  · rw [hadm ha]
    simp [h.weightAt_eq_zero p ha]
  · rw [ha, if_pos rfl] at two
    refine h0.mul_left_cancel ?_
    linear_combination
      (-p.d ^ 2) * two + (-p.d ^ 2 * (p.d - 1)) * hsplit +
        (p.d * (∑ x with x 0 = false, h.weightAt p c x * f (h.relabel c x)) +
          f c * (-2 * p.d ^ 2 + p.d - 1)) * p.d_sq

end Hexagon

end YangLeeNet
