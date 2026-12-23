/-
The straight model of a bubble in the barycentric coordinates of a tetrahedron.
-/
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Data.Fin.VecNotation
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Lattice

/-!
# The straight model of a bubble

Over the side opposite to the vertex `a` of a tetrahedron stands a tent whose top is the
barycentre: it consists of the points at which the coordinate of `a` is the least. A bubble on
that side pushes the tetrahedron onto the outside of the tent and puts a new tetrahedron, with its
new vertex at the name `a`, into the tent. All maps move a point along the fixed direction from
the barycentre of the side to the vertex `a`.

## Main definitions

* `SpineCalculus.Bubble.shift`: moving along that direction.
* `SpineCalculus.Bubble.lift`: the tetrahedron onto the outside of the tent.
* `SpineCalculus.Bubble.tent`: the new tetrahedron onto the tent.
* `SpineCalculus.Bubble.crush`: pressing the tent flat.

## Main results

* `SpineCalculus.Bubble.lift_injective`, `SpineCalculus.Bubble.tent_injective`.
* `SpineCalculus.Bubble.untent_tent`, `SpineCalculus.Bubble.unlift_lift`: the inverse maps.
* `SpineCalculus.Bubble.crush_injOn`, `SpineCalculus.Bubble.exists_crush_eq`: before its end the
  pressing is a bijection of the tetrahedron.
-/

noncomputable section

open Finset

namespace SpineCalculus.Bubble

/-- The coordinate of `a` is raised by `c` and each of the three others lowered by a third
of it. -/
def shift (a : Fin 4) (c : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun i => if i = a then x i + c else x i - c / 3

/-- The least of the three coordinates other than that of `a`. -/
def offMin (a : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  (univ.erase a).inf' (card_pos.1 (by simp)) x

/-- The least of the four coordinates. -/
def allMin (x : Fin 4 → ℝ) : ℝ :=
  univ.inf' univ_nonempty x

/-- The raised coordinate. -/
@[simp] theorem shift_self (a : Fin 4) (c : ℝ) (x : Fin 4 → ℝ) : shift a c x a = x a + c :=
  if_pos rfl

/-- A lowered coordinate. -/
@[simp] theorem shift_of_ne {a i : Fin 4} (h : i ≠ a) (c : ℝ) (x : Fin 4 → ℝ) :
    shift a c x i = x i - c / 3 :=
  if_neg h

/-- Nothing moves by zero. -/
@[simp] theorem shift_zero (a : Fin 4) (x : Fin 4 → ℝ) : shift a 0 x = x := by
  ext i
  simp [shift]

/-- Two moves add up. -/
theorem shift_shift (a : Fin 4) (c d : ℝ) (x : Fin 4 → ℝ) :
    shift a c (shift a d x) = shift a (d + c) x := by
  ext i
  unfold shift
  split_ifs <;> ring

/-- The sum of the coordinates is kept. -/
theorem sum_shift (a : Fin 4) (c : ℝ) (x : Fin 4 → ℝ) : ∑ i, shift a c x i = ∑ i, x i := by
  fin_cases a <;> simp [shift, Fin.sum_univ_four] <;> ring

/-- Renaming the vertices commutes with moving. -/
theorem shift_comp_perm (g : Equiv.Perm (Fin 4)) (a : Fin 4) (c : ℝ) (x : Fin 4 → ℝ) :
    shift (g a) c (x ∘ g.symm) = shift a c x ∘ g.symm := by
  ext i
  obtain ⟨j, rfl⟩ := g.surjective i
  simp [shift]

/-- The least other coordinate is below every other coordinate. -/
theorem offMin_le {a i : Fin 4} (h : i ≠ a) (x : Fin 4 → ℝ) : offMin a x ≤ x i :=
  inf'_le _ (mem_erase.2 ⟨h, mem_univ i⟩)

/-- Bounds of the least other coordinate. -/
theorem le_offMin_iff {a : Fin 4} {r : ℝ} {x : Fin 4 → ℝ} :
    r ≤ offMin a x ↔ ∀ i ≠ a, r ≤ x i := by
  simp [offMin, le_inf'_iff]

/-- The least other coordinate is one of them. -/
theorem exists_offMin_eq (a : Fin 4) (x : Fin 4 → ℝ) : ∃ i ≠ a, x i = offMin a x := by
  obtain ⟨i, hi, h⟩ := exists_mem_eq_inf' (card_pos.1 (by simp) : (univ.erase a).Nonempty) x
  exact ⟨i, ne_of_mem_erase hi, h.symm⟩

/-- Moving lowers the least other coordinate by a third. -/
theorem offMin_shift (a : Fin 4) (c : ℝ) (x : Fin 4 → ℝ) :
    offMin a (shift a c x) = offMin a x - c / 3 := by
  obtain ⟨i, hi, h⟩ := exists_offMin_eq a x
  refine le_antisymm ?_ (le_offMin_iff.2 fun j hj => ?_)
  · exact (offMin_le hi _).trans_eq (by rw [shift_of_ne hi, h])
  · rw [shift_of_ne hj]
    linarith [offMin_le hj x]

/-- Renaming the vertices keeps the least other coordinate. -/
theorem offMin_comp_perm (g : Equiv.Perm (Fin 4)) (a : Fin 4) (x : Fin 4 → ℝ) :
    offMin (g a) (x ∘ g.symm) = offMin a x := by
  refine le_antisymm (le_offMin_iff.2 fun j hj => ?_) (le_offMin_iff.2 fun j hj => ?_)
  · exact (offMin_le (g.injective.ne hj) _).trans_eq (by simp)
  · exact offMin_le (fun h => hj (by rw [← g.apply_symm_apply j, h])) x

/-- The least other coordinate is continuous. -/
theorem continuous_offMin (a : Fin 4) : Continuous (offMin a) :=
  continuous_iff_continuousAt.2 fun _ =>
    ContinuousAt.finset_inf'_apply _ fun i _ => (continuous_apply i).continuousAt

/-- The least coordinate is below every coordinate. -/
theorem allMin_le (x : Fin 4 → ℝ) (i : Fin 4) : allMin x ≤ x i :=
  inf'_le _ (mem_univ i)

/-- Bounds of the least coordinate. -/
theorem le_allMin_iff {r : ℝ} {x : Fin 4 → ℝ} : r ≤ allMin x ↔ ∀ i, r ≤ x i := by
  simp [allMin, le_inf'_iff]

/-- The least coordinate is one of them. -/
theorem exists_allMin_eq (x : Fin 4 → ℝ) : ∃ i, x i = allMin x := by
  obtain ⟨i, -, h⟩ := exists_mem_eq_inf' (univ_nonempty (α := Fin 4)) x
  exact ⟨i, h.symm⟩

/-- The least coordinate by that of `a` and the others. -/
theorem allMin_eq_min (a : Fin 4) (x : Fin 4 → ℝ) : allMin x = min (x a) (offMin a x) := by
  refine le_antisymm (le_min (allMin_le x a) (le_offMin_iff.2 fun i _ => allMin_le x i))
    (le_allMin_iff.2 fun i => ?_)
  rcases eq_or_ne i a with rfl | h
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (offMin_le h x)

/-- The least coordinate is continuous. -/
theorem continuous_allMin : Continuous allMin :=
  continuous_iff_continuousAt.2 fun _ =>
    ContinuousAt.finset_inf'_apply _ fun i _ => (continuous_apply i).continuousAt

/-- A point of the boundary has least coordinate zero. -/
theorem allMin_eq_zero {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) {i : Fin 4}
    (hi : x i = 0) : allMin x = 0 :=
  le_antisymm (hi ▸ allMin_le x i) (le_allMin_iff.2 hx.1)

/-- The least other coordinate is not negative. -/
theorem offMin_nonneg {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) (a : Fin 4) :
    0 ≤ offMin a x :=
  le_offMin_iff.2 fun i _ => hx.1 i

/-- A point with another coordinate zero has least other coordinate zero. -/
theorem offMin_eq_zero {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) {a i : Fin 4} (hi : i ≠ a)
    (h : x i = 0) : offMin a x = 0 :=
  le_antisymm (h ▸ offMin_le hi x) (offMin_nonneg hx a)

/-- A point moved inside the tetrahedron stays in it. -/
theorem shift_mem {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) {a : Fin 4} {c : ℝ}
    (ha : 0 ≤ x a + c) (ho : c / 3 ≤ offMin a x) : shift a c x ∈ stdSimplex ℝ (Fin 4) := by
  refine ⟨fun i => ?_, (sum_shift a c x).trans hx.2⟩
  rcases eq_or_ne i a with rfl | h
  · simpa using ha
  · rw [shift_of_ne h]
    linarith [offMin_le h x]

/-- The tetrahedron pushed onto the outside of the tent. -/
def lift (a : Fin 4) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  shift a (3 / 4 * offMin a x) x

/-- The new tetrahedron, with the new vertex named `a`, put into the tent. -/
def tent (a : Fin 4) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  shift a (3 / 4 * offMin a x - x a) x

/-- The inverse of `lift`. -/
def unlift (a : Fin 4) (y : Fin 4 → ℝ) : Fin 4 → ℝ :=
  shift a (-offMin a y) y

/-- The inverse of `tent`. -/
def untent (a : Fin 4) (y : Fin 4 → ℝ) : Fin 4 → ℝ :=
  shift a (3 * (offMin a y - y a) - y a) y

/-- The tent is pressed down by the part `s`. -/
def crush (a : Fin 4) (s : ℝ) (y : Fin 4 → ℝ) : Fin 4 → ℝ :=
  shift a (-(s * allMin y)) y

/-- Pushed points lie in the tetrahedron. -/
theorem lift_mem {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) (a : Fin 4) :
    lift a x ∈ stdSimplex ℝ (Fin 4) :=
  shift_mem hx (by linarith [hx.1 a, offMin_nonneg hx a]) (by linarith [offMin_nonneg hx a])

/-- The tent lies in the tetrahedron. -/
theorem tent_mem {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) (a : Fin 4) :
    tent a x ∈ stdSimplex ℝ (Fin 4) :=
  shift_mem hx (by linarith [offMin_nonneg hx a])
    (by linarith [hx.1 a, offMin_nonneg hx a])

/-- Pushed points lie outside the tent. -/
theorem offMin_lift_le (a : Fin 4) (x : Fin 4 → ℝ) :
    offMin a (lift a x) = 3 / 4 * offMin a x ∧ lift a x a = x a + 3 / 4 * offMin a x := by
  rw [lift, offMin_shift, shift_self]
  exact ⟨by ring, rfl⟩

/-- The tent consists of the points whose coordinate at `a` is least. -/
theorem le_offMin_tent (a : Fin 4) (x : Fin 4 → ℝ) :
    offMin a (tent a x) = 3 / 4 * offMin a x + x a / 3 ∧ tent a x a = 3 / 4 * offMin a x := by
  rw [tent, offMin_shift, shift_self]
  constructor <;> ring

/-- `unlift` is a left inverse of `lift`. -/
theorem unlift_lift (a : Fin 4) (x : Fin 4 → ℝ) : unlift a (lift a x) = x := by
  rw [unlift, (offMin_lift_le a x).1, lift, shift_shift]
  simp

/-- `untent` is a left inverse of `tent`. -/
theorem untent_tent (a : Fin 4) (x : Fin 4 → ℝ) : untent a (tent a x) = x := by
  obtain ⟨h1, h2⟩ := le_offMin_tent a x
  rw [untent, h1, h2, tent, shift_shift]
  ring_nf
  simp

/-- `lift` is injective. -/
theorem lift_injective (a : Fin 4) : Function.Injective (lift a) :=
  Function.LeftInverse.injective (unlift_lift a)

/-- `tent` is injective. -/
theorem tent_injective (a : Fin 4) : Function.Injective (tent a) :=
  Function.LeftInverse.injective (untent_tent a)

/-- `lift` is a left inverse of `unlift`. -/
theorem lift_unlift (a : Fin 4) (y : Fin 4 → ℝ) : lift a (unlift a y) = y := by
  rw [lift, unlift, offMin_shift, shift_shift]
  ring_nf
  simp

/-- `tent` is a left inverse of `untent`. -/
theorem tent_untent (a : Fin 4) (y : Fin 4 → ℝ) : tent a (untent a y) = y := by
  rw [tent, untent, offMin_shift, shift_self, shift_shift]
  ring_nf
  simp

/-- Outside the tent `unlift` stays in the tetrahedron. -/
theorem unlift_mem {y : Fin 4 → ℝ} (hy : y ∈ stdSimplex ℝ (Fin 4)) {a : Fin 4}
    (h : offMin a y ≤ y a) : unlift a y ∈ stdSimplex ℝ (Fin 4) :=
  shift_mem hy (by linarith) (by linarith [offMin_nonneg hy a])

/-- Inside the tent `untent` stays in the tetrahedron. -/
theorem untent_mem {y : Fin 4 → ℝ} (hy : y ∈ stdSimplex ℝ (Fin 4)) {a : Fin 4}
    (h : y a ≤ offMin a y) : untent a y ∈ stdSimplex ℝ (Fin 4) :=
  shift_mem hy (by linarith) (by linarith [hy.1 a])

/-- `lift` is continuous. -/
theorem continuous_lift (a : Fin 4) : Continuous (lift a) := by
  refine continuous_pi fun i => ?_
  have := continuous_offMin a
  rcases eq_or_ne i a with rfl | h
  · simp only [lift, shift_self]
    fun_prop
  · simp only [lift, shift_of_ne h]
    fun_prop

/-- `tent` is continuous. -/
theorem continuous_tent (a : Fin 4) : Continuous (tent a) := by
  refine continuous_pi fun i => ?_
  have := continuous_offMin a
  rcases eq_or_ne i a with rfl | h
  · simp only [tent, shift_self]
    fun_prop
  · simp only [tent, shift_of_ne h]
    fun_prop

/-- Pressing is continuous in both arguments. -/
theorem continuous_crush (a : Fin 4) :
    Continuous fun p : ℝ × (Fin 4 → ℝ) => crush a p.1 p.2 := by
  refine continuous_pi fun i => ?_
  have := continuous_allMin
  rcases eq_or_ne i a with rfl | h
  · simp only [crush, shift_self]
    fun_prop
  · simp only [crush, shift_of_ne h]
    fun_prop

/-- Off the side of the vertex `a` pushing does nothing. -/
theorem lift_eq_self {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) {a i : Fin 4} (hi : i ≠ a)
    (h : x i = 0) : lift a x = x := by
  simp [lift, offMin_eq_zero hx hi h]

/-- On the side at `a` the tent is the pushed side. -/
theorem tent_eq_lift {x : Fin 4 → ℝ} {a : Fin 4} (h : x a = 0) : tent a x = lift a x := by
  simp [tent, lift, h]

/-- The sides at the new vertex are flattened onto the side at `a`. -/
theorem tent_apply_self {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) {a i : Fin 4} (hi : i ≠ a)
    (h : x i = 0) : tent a x a = 0 := by
  simp [tent, offMin_eq_zero hx hi h]

/-- A point of the boundary is not moved by the pressing. -/
theorem crush_eq_self {y : Fin 4 → ℝ} (hy : y ∈ stdSimplex ℝ (Fin 4)) (a : Fin 4) (s : ℝ)
    {i : Fin 4} (hi : y i = 0) : crush a s y = y := by
  simp [crush, allMin_eq_zero hy hi]

/-- Pressing stays in the tetrahedron. -/
theorem crush_mem {y : Fin 4 → ℝ} (hy : y ∈ stdSimplex ℝ (Fin 4)) (a : Fin 4) {s : ℝ}
    (h0 : 0 ≤ s) (h1 : s ≤ 1) : crush a s y ∈ stdSimplex ℝ (Fin 4) := by
  have hm := le_allMin_iff.2 hy.1
  have hs : 0 ≤ s * allMin y := mul_nonneg h0 hm
  exact shift_mem hy (by nlinarith [allMin_le y a]) (by linarith [offMin_nonneg hy a])

/-- Before the end inner points stay inner. -/
theorem crush_pos {y : Fin 4 → ℝ} (hy : ∀ i, 0 < y i) (a : Fin 4) {s : ℝ} (h0 : 0 ≤ s)
    (h1 : s < 1) (i : Fin 4) : 0 < crush a s y i := by
  obtain ⟨j, hj⟩ := exists_allMin_eq y
  have hm : 0 < allMin y := hj ▸ hy j
  rcases eq_or_ne i a with rfl | h
  · simp only [crush, shift_self]
    nlinarith [allMin_le y i]
  · simp only [crush, shift_of_ne h]
    nlinarith [hy i, mul_nonneg h0 hm.le]

/-- Pressing completely brings a pushed point back. -/
theorem crush_one_lift {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) (a : Fin 4) :
    crush a 1 (lift a x) = x := by
  obtain ⟨h1, h2⟩ := offMin_lift_le a x
  have hm : allMin (lift a x) = 3 / 4 * offMin a x := by
    rw [allMin_eq_min a, h1, h2, min_eq_right]
    linarith [hx.1 a]
  rw [crush, hm, lift, shift_shift]
  simp

/-- Before its end the pressing is injective. -/
theorem crush_injOn (a : Fin 4) {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) {y z : Fin 4 → ℝ}
    (h : crush a s y = crush a s z) : y = z := by
  suffices ∀ y z : Fin 4 → ℝ, crush a s y = crush a s z → allMin z ≤ allMin y by
    have he : allMin y = allMin z := le_antisymm (this z y h.symm) (this y z h)
    have := congrArg (shift a (s * allMin y)) h
    rw [crush, crush, ← he, shift_shift, shift_shift] at this
    simpa using this
  intro y z h
  by_contra hlt
  obtain ⟨j, hj⟩ := exists_allMin_eq y
  have hz : z = shift a (s * (allMin z - allMin y)) y := by
    have := congrArg (shift a (s * allMin z)) h
    rw [crush, crush, shift_shift, shift_shift] at this
    rw [show -(s * allMin y) + s * allMin z = s * (allMin z - allMin y) by ring] at this
    simpa using this.symm
  have hle := allMin_le z j
  rw [congrFun hz j] at hle
  have hd : 0 < allMin z - allMin y := sub_pos.2 (not_le.1 hlt)
  rcases eq_or_ne j a with rfl | hja
  · rw [shift_self, hj] at hle
    nlinarith
  · rw [shift_of_ne hja, hj] at hle
    nlinarith

/-- Before its end the pressing covers the tetrahedron. -/
theorem exists_crush_eq (a : Fin 4) {s : ℝ} (h0 : 0 ≤ s) {w : Fin 4 → ℝ}
    (hw : w ∈ stdSimplex ℝ (Fin 4)) :
    ∃ y ∈ stdSimplex ℝ (Fin 4), crush a s y = w := by
  let φ : ℝ → ℝ := fun μ => allMin (shift a (s * μ) w) - μ
  have hφ : Continuous φ := by
    refine (continuous_allMin.comp (continuous_pi fun i => ?_)).sub continuous_id
    rcases eq_or_ne i a with rfl | h
    · simp only [shift_self]
      fun_prop
    · simp only [shift_of_ne h]
      fun_prop
  have hφ0 : 0 ≤ φ 0 := by simpa [φ] using le_allMin_iff.2 hw.1
  have hφ1 : φ 1 ≤ 0 := by
    obtain ⟨j, hj⟩ : ∃ j, j ≠ a := exists_ne a
    have h := allMin_le (shift a (s * 1) w) j
    rw [shift_of_ne hj] at h
    have := (single_le_sum (fun i _ => hw.1 i) (mem_univ j)).trans_eq hw.2
    simp only [φ, mul_one] at h ⊢
    linarith
  obtain ⟨μ, hμ, hμe⟩ := intermediate_value_Icc' zero_le_one hφ.continuousOn
    ⟨hφ1, hφ0⟩
  have hμe' : allMin (shift a (s * μ) w) = μ := sub_eq_zero.1 hμe
  refine ⟨shift a (s * μ) w, ⟨fun i => ?_, (sum_shift _ _ _).trans hw.2⟩, ?_⟩
  · exact (hμe' ▸ hμ.1).trans (allMin_le _ i)
  · rw [crush, hμe', shift_shift]
    simp

end SpineCalculus.Bubble

end
