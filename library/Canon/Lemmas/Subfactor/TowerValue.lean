import Canon.Lemmas.PlanarAlgebra.Isotopy
import Canon.Lemmas.Subfactor.TowerIsotopy

/-!
# The value of a tangle in a Jones tower

A list of slices with `k` end points on both sides, evaluated in a Jones tower
(`Subfactor.Tower.eval`), has a value in `(T 0)' ∩ T k`: the element `y` with
`eval N k w = y * padTo e k N`. The value depends only on the tangle of the list, is
multiplicative, does not change when a string is added on the right, and is local.

## Main definitions

* `Subfactor.Tower.value T e tr δ k w`: the value of a list of slices.

## Main results

* `Subfactor.Tower.value_eq_of_step`, `Subfactor.Tower.value_append`: the value is an invariant
  of tangles and is multiplicative.
* `Subfactor.Tower.eval_map_shift_eq_value`: locality.
-/

open PlanarAlgebraB

namespace Subfactor

namespace Tower

universe u

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]

section Defs

variable (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ) (δ : ℝ)

open Classical in
/-- The value of a list of slices with `k` end points on both sides: the element `y` of
`(T 0)' ∩ T k` with `eval N k w = y * padTo e k N`, the list being evaluated on
`N = k + 2 * w.length` strings; it is `0` if there is no such element. -/
noncomputable def value (k : ℕ) (w : List (Slice (Label T))) : B :=
  if hy : ∃ y ∈ relativeCommutant (T 0) (T k),
      eval T e tr δ (k + 2 * w.length) k w = y * padTo e k (k + 2 * w.length) then hy.choose
  else 0

end Defs

variable {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ} {δ : ℝ}

/-- The value of a list of slices with `k` end points on both sides lies in `(T 0)' ∩ T k`. -/
theorem value_mem (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ) (δ : ℝ) (k : ℕ)
    (w : List (Slice (Label T))) : value T e tr δ k w ∈ relativeCommutant (T 0) (T k) := by
  unfold value
  split_ifs with hy
  · exact hy.choose_spec.1
  · exact zero_mem _

/-- Stabilisation of a presentation `eval N₀ k w = y * padTo e k N₀`: it holds for every larger
number of strings of the same parity. -/
theorem eval_eq_mul_padTo_of_le (h : IsAlgebraicJonesTower T e tr) {k N₀ N : ℕ}
    {w : List (Slice (Label T))} (hw : Valid false k w k) (hN₀ : Even (N₀ + k))
    (hN₀' : k + 2 * w.length ≤ N₀) (hN : Even (N + k)) (hNN : N₀ ≤ N) {y : B}
    (hye : eval T e tr δ N₀ k w = y * padTo e k N₀) :
    eval T e tr δ N k w = y * padTo e k N := by
  have key : ∀ j : ℕ, eval T e tr δ (N₀ + 2 * j) k w = y * padTo e k (N₀ + 2 * j) := by
    intro j
    induction j with
    | zero => exact hye
    | succ j ih =>
      have hj : Even (N₀ + 2 * j + k) := by
        rw [add_right_comm]
        exact hN₀.add (even_two_mul j)
      have e1 : N₀ + 2 * (j + 1) = N₀ + 2 * j + 2 := by ring
      rw [e1, eval_add_two h hw hj (by omega), ih, padTo_add_two e hj (by omega), mul_assoc]
  obtain ⟨j, rfl⟩ : ∃ j, N = N₀ + 2 * j := by
    obtain ⟨a, ha⟩ := hN₀
    obtain ⟨b, hb⟩ := hN
    exact ⟨b - a, by omega⟩
  exact key j

/-- The value of a list of slices, followed by the completion of its row to `N` strings, is the
element of the list on `N` strings, for every `N ≥ k + 2 * w.length` of the parity of `k`. -/
theorem value_mul_padTo (h : IsAlgebraicJonesTower T e tr) {k N : ℕ}
    {w : List (Slice (Label T))} (hw : Valid false k w k) (hN : Even (N + k))
    (hN' : k + 2 * w.length ≤ N) :
    value T e tr δ k w * padTo e k N = eval T e tr δ N k w := by
  have hN₀ : Even (k + 2 * w.length + k) := by
    rw [add_right_comm]
    exact (Even.add_self k).add (even_two_mul _)
  have hy := exists_eval_eq (δ := δ) h hw hN₀ le_rfl
  have hv : value T e tr δ k w = hy.choose := dif_pos hy
  rw [hv]
  exact (eval_eq_mul_padTo_of_le h hw hN₀ le_rfl hN hN' hy.choose_spec.2).symm

/-- The value is the only element `y` of `T k` with `eval N k w = y * padTo e k N`. -/
theorem value_eq (h : IsAlgebraicJonesTower T e tr) {k N : ℕ}
    {w : List (Slice (Label T))} (hw : Valid false k w k) (hN : Even (N + k))
    (hN' : k + 2 * w.length ≤ N) {y : B} (hy : y ∈ T k)
    (hye : eval T e tr δ N k w = y * padTo e k N) : value T e tr δ k w = y := by
  have h1 : (value T e tr δ k w - y) * padTo e k N = 0 := by
    rw [sub_mul, value_mul_padTo h hw hN hN', hye, sub_self]
  have h2 : value T e tr δ k w - y ∈ T k :=
    sub_mem (mem_of_mem_relativeCommutant (value_mem T e tr δ k w)) hy
  exact sub_eq_zero.1 (eq_zero_of_mul_padTo h h2 h1)

/-- The value of the empty list of slices is `1`. -/
theorem value_nil (h : IsAlgebraicJonesTower T e tr) (k : ℕ) :
    value T e tr δ k ([] : List (Slice (Label T))) = 1 := by
  refine value_eq (N := k) h (w := []) (show k = k from rfl) (Even.add_self k) (by simp)
    (one_mem _) ?_
  show padTo e k k = 1 * padTo e k k
  rw [one_mul]

/-- The value of the concatenation of two lists of slices with `k` end points on both sides is
the product of their values. -/
theorem value_append (h : IsAlgebraicJonesTower T e tr) {k : ℕ}
    {w w' : List (Slice (Label T))} (hw : Valid false k w k) (hw' : Valid false k w' k) :
    value T e tr δ k (w ++ w') = value T e tr δ k w * value T e tr δ k w' := by
  have hN : Even (k + 2 * (w ++ w').length + k) := by
    rw [add_right_comm]
    exact (Even.add_self k).add (even_two_mul _)
  have hlen : (w ++ w').length = w.length + w'.length := List.length_append
  have hy : value T e tr δ k w ∈ T k := mem_of_mem_relativeCommutant (value_mem T e tr δ k w)
  have hy' : value T e tr δ k w' ∈ T k := mem_of_mem_relativeCommutant (value_mem T e tr δ k w')
  refine value_eq h (hw.append hw') hN le_rfl (mul_mem hy hy') ?_
  rw [eval_append h hw hw' hN le_rfl, ← value_mul_padTo h hw hN (by omega),
    ← value_mul_padTo h hw' hN (by omega), mul_assoc,
    ← mul_assoc (padTo e k (k + 2 * (w ++ w').length)), padTo_mul_comm_of_mem h k _ hy',
    mul_assoc, padTo_mul_self h, mul_assoc]

/-- The value is invariant under the isotopy moves. -/
theorem value_eq_of_step (h : IsAlgebraicJonesTower T e tr) (hδ : 0 < δ)
    (hτ : tr (e 1) = ((δ : ℂ) ^ 2)⁻¹) {k : ℕ} {w w' : List (Slice (Label T))}
    (hw : Valid false k w k) (hw' : Valid false k w' k) (hs : Step (fun _ => True) w w') :
    value T e tr δ k w = value T e tr δ k w' := by
  have hN : Even (k + 2 * (w.length + w'.length) + k) := by
    rw [add_right_comm]
    exact (Even.add_self k).add (even_two_mul _)
  refine value_eq h hw hN (by omega)
    (mem_of_mem_relativeCommutant (value_mem T e tr δ k w')) ?_
  rw [value_mul_padTo h hw' hN (by omega)]
  exact eval_eq_of_step h hδ hτ hw hw' hs hN (by omega) (by omega)

/-- The value of a box with no string on its left is its label. -/
theorem value_box (h : IsAlgebraicJonesTower T e tr) {k : ℕ} (x : Label T k) :
    value T e tr δ k [Slice.box 0 x] = x := by
  have hv : Valid false k [(Slice.box 0 x : Slice (Label T))] k :=
    ⟨⟨(Nat.zero_add k).le, rfl⟩, Nat.sub_add_cancel le_rfl⟩
  have hN : Even (k + 2 + k) := by
    rw [add_right_comm]
    exact (Even.add_self k).add even_two
  refine value_eq h hv hN (by simp) (mem_of_mem_relativeCommutant x.2) ?_
  rw [eval_box h x (by omega), shiftBy_zero]

/-- The value of a list of slices does not change when a string is added on the right. -/
theorem value_succ (h : IsAlgebraicJonesTower T e tr) (hδ : 0 < δ)
    (hτ : tr (e 1) = ((δ : ℂ) ^ 2)⁻¹) {k : ℕ} {w : List (Slice (Label T))}
    (hw : Valid false k w k) : value T e tr δ (k + 1) w = value T e tr δ k w := by
  have hN₀ : Even (k + 2 * w.length + k) := by
    rw [add_right_comm]
    exact (Even.add_self k).add (even_two_mul _)
  have hN : Even (k + 1 + 2 * w.length + (k + 1)) := by
    rw [add_right_comm]
    exact (Even.add_self (k + 1)).add (even_two_mul _)
  refine value_eq h (hw.add_right 1) hN le_rfl
    (h.mono k (mem_of_mem_relativeCommutant (value_mem T e tr δ k w))) ?_
  have h1 := eval_map_shift_eq h hδ hτ (i := 0) (c := k + 1) (N := k + 1 + 2 * w.length)
    Even.zero hw hN₀ le_rfl (value_mem T e tr δ k w) (value_mul_padTo h hw hN₀ le_rfl).symm
    (by omega) hN le_rfl
  rwa [map_shift_zero, shiftBy_zero] at h1

/-- Locality: the element of a list of slices with `a` end points on both sides, moved an even
number `i` of strings to the right and put on a row of `c` strings, is the shift by `i` of its
value, followed by the idempotent of the row. -/
theorem eval_map_shift_eq_value (h : IsAlgebraicJonesTower T e tr) (hδ : 0 < δ)
    (hτ : tr (e 1) = ((δ : ℂ) ^ 2)⁻¹) {i a c N : ℕ} (hi : Even i)
    {w : List (Slice (Label T))} (hw : Valid false a w a) (hc : i + a ≤ c) (hN : Even (N + c))
    (hN' : c + 2 * w.length ≤ N) :
    eval T e tr δ N c (w.map (Slice.shift i)) =
      shiftBy T e tr i (value T e tr δ a w) * padTo e c N := by
  have hN₀ : Even (a + 2 * w.length + a) := by
    rw [add_right_comm]
    exact (Even.add_self a).add (even_two_mul _)
  exact eval_map_shift_eq h hδ hτ hi hw hN₀ le_rfl (value_mem T e tr δ a w)
    (value_mul_padTo h hw hN₀ le_rfl).symm hc hN hN'

/-- The value of the reflected list is the adjoint of the value. -/
theorem value_starWord (h : IsAlgebraicJonesTower T e tr) (hδ : 0 < δ) {k : ℕ}
    {w : List (Slice (Label T))} (hw : Valid false k w k) :
    value T e tr δ k (starWord w) = star (value T e tr δ k w) := by
  have hN : Even (k + 2 * w.length + k) := by
    rw [add_right_comm]
    exact (Even.add_self k).add (even_two_mul _)
  have hlen : (starWord w).length = w.length := by simp [starWord]
  have hy : star (value T e tr δ k w) ∈ T k :=
    star_mem (mem_of_mem_relativeCommutant (value_mem T e tr δ k w))
  refine value_eq h hw.star hN (by omega) hy ?_
  have h1 := eval_starWord (δ := δ) h hw hN le_rfl
  have hδ0 : (δ : ℂ) ^ (k / 2) ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.2 hδ.ne')
  rw [smul_right_injective B hδ0 h1, ← value_mul_padTo h hw hN le_rfl, star_mul, star_padTo h,
    padTo_mul_comm_of_mem h k _ hy]

end Tower

end Subfactor
