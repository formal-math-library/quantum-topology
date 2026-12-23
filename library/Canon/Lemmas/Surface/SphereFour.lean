/-
First lemmas on the presentation of the mapping class group of the four-punctured sphere.
-/
import Canon.Surface.SphereFour

/-!
# Lemmas on the mapping class group of the four-punctured sphere

The universal property of `Surface.SphereFour.Mod` in the form used to build representations:
three elements `x 0, x 1, x 2` of a group with `x 2 = x 0`, the braid relation between `x 0` and
`x 1`, and `(x 0 * x 1 * x 0) ^ 2 = 1` satisfy all relators.
-/

namespace Surface

namespace SphereFour

/-- Three group elements with `x 2 = x 0`, `x 0 * x 1 * x 0 = x 1 * x 0 * x 1` and
`(x 0 * x 1 * x 0) ^ 2 = 1` satisfy the relators of the four-punctured sphere. -/
theorem lift_eq_one_of_mem_relators {G : Type*} [Group G] (x : Fin 3 → G) (h02 : x 2 = x 0)
    (hb : x 0 * x 1 * x 0 = x 1 * x 0 * x 1) (hs : (x 0 * x 1 * x 0) ^ 2 = 1) :
    ∀ r ∈ relators, FreeGroup.lift x r = 1 := by
  intro r hr
  simp only [relators, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    rw [hb, mul_inv_cancel]
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    rw [h02, hb, mul_inv_cancel]
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    rw [h02, mul_inv_cancel]
  · simp only [map_mul, FreeGroup.lift_apply_of]
    rw [h02, ← hs, sq]
    group
  · simp only [map_mul, map_pow, FreeGroup.lift_apply_of]
    rw [h02, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hs, one_pow]

end SphereFour

end Surface
