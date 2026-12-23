/-
Homomorphisms from the functions on a chart of a projective scheme.
-/
import Canon.Lemmas.StatementNotions.GenusOne.ChartRing
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Tactic.LinearCombination

/-!
# Maps of the functions on a chart

A homomorphism of the ring of coordinates extends to the functions on a chart as soon as the image
of the coordinate of the chart divides those of the others and is not a zero divisor.

## Main result

* `StatementNotions.GenusOne.exists_ringHom_chartRing`
-/

namespace StatementNotions.GenusOne

/-- **Maps of the functions on a chart**: a homomorphism of the ring of coordinates extends to the
chart `x l ≠ 0` if the images of the coordinates are multiples of that of the coordinate `l`. -/
theorem exists_ringHom_chartRing {R L H T ι : Type*} [CommRing R] [Field L] [Algebra R L]
    [CommRing H] [Algebra R H] [Algebra H L] [IsScalarTower R H L] [FaithfulSMul H L] [CommRing T]
    (f : H →+* T) {x : ι → L} {c : L} {h : ι → H}
    (hh : ∀ l, algebraMap H L (h l) = c * x l) {l : ι} (hl : x l ≠ 0)
    (hfl : f (h l) ∈ nonZeroDivisors T) (hf : ∀ j, ∃ u, f (h j) = u * f (h l)) :
    ∃ β : chartRing R x l →+* T, ∀ (y : chartRing R x l) (a : H), algebraMap H L a = y →
      β y = f a := by
  have key (y : chartRing R x l) : ∃ (t : T) (m : ℕ) (a : H),
      algebraMap H L a = algebraMap H L (h l) ^ m * y ∧ f a = f (h l) ^ m * t := by
    obtain ⟨y, hy⟩ := y
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      obtain ⟨u, hu⟩ := hf j
      exact ⟨u, 1, h j, by rw [pow_one, hh, hh, mul_assoc, mul_div_cancel₀ _ hl],
        by rw [pow_one, hu, mul_comm]⟩
    | algebraMap r =>
      exact ⟨f (algebraMap R H r), 0, algebraMap R H r,
        by simp [← IsScalarTower.algebraMap_apply], by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨t, m, a, h1, h2⟩ := hy
      obtain ⟨t', m', a', h3, h4⟩ := hz
      exact ⟨t + t', m + m', h l ^ m' * a + h l ^ m * a',
        by simp only [map_add, map_mul, map_pow, h1, h3]; ring,
        by simp only [map_add, map_mul, map_pow, h2, h4]; ring⟩
    | mul y z _ _ hy hz =>
      obtain ⟨t, m, a, h1, h2⟩ := hy
      obtain ⟨t', m', a', h3, h4⟩ := hz
      exact ⟨t * t', m + m', a * a', by simp only [map_mul, h1, h3]; ring,
        by simp only [map_mul, h2, h4]; ring⟩
  choose t m a h1 h2 using key
  have ht {y : chartRing R x l} {s : T} {n : ℕ} {b : H}
      (h3 : algebraMap H L b = algebraMap H L (h l) ^ n * y) (h4 : f b = f (h l) ^ n * s) :
      t y = s := by
    have h5 : h l ^ n * a y = h l ^ m y * b := FaithfulSMul.algebraMap_injective H L (by
      simp only [map_mul, map_pow, h1, h3]
      ring)
    have h6 := congrArg f h5
    simp only [map_mul, map_pow, h2, h4] at h6
    refine (mul_cancel_left_mem_nonZeroDivisors (pow_mem hfl (n + m y))).1 ?_
    linear_combination h6
  exact ⟨{
    toFun := t
    map_one' := ht (n := 0) (b := 1) (by simp) (by simp)
    map_zero' := ht (n := 0) (b := 0) (by simp) (by simp)
    map_mul' y z := ht (n := m y + m z) (b := a y * a z)
      (by simp only [map_mul, h1, MulMemClass.coe_mul]; ring) (by simp only [map_mul, h2]; ring)
    map_add' y z := ht (n := m y + m z) (b := h l ^ m z * a y + h l ^ m y * a z)
      (by simp only [map_add, map_mul, map_pow, h1, AddMemClass.coe_add]; ring)
      (by simp only [map_add, map_mul, map_pow, h2]; ring) },
    fun y b hb => ht (n := 0) (b := b) (by simpa using hb) (by simp)⟩

end StatementNotions.GenusOne
