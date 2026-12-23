/-
The two-form in logarithms of lambda lengths summed over all triangles.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Tactic

/-!
# The two-form of a triangulation regrouped by sides and by crossings

A triangulation is used only through plain data: each triangle `t` has the edges `side (t, j)`
for `j : Fin 3` in positive order, and every edge is the edge of two sides. The two-form
`∑ d log a ∧ d log b` of all triangles pairs a vector `X` of logarithmic variations with `Y`
side by side; this sum is rewritten as a sum over the crossings of a closed curve when `X` is
supported on them, and it vanishes when `X` comes from rescaling horocycles.
-/

namespace Teichmuller.Penner

open Finset

variable {T E R : Type*} [Fintype T] [CommRing R]

/-- The sum over triangles of the three cyclic terms is a sum over sides. -/
theorem sum_cyclic_eq_sum_sides (side : T × Fin 3 → E) (X Y : E → R) :
    ∑ t, ∑ j : Fin 3,
        (X (side (t, j)) * Y (side (t, j + 1)) - Y (side (t, j)) * X (side (t, j + 1))) =
      ∑ s : T × Fin 3,
        X (side s) * (Y (side (s.1, s.2 + 1)) - Y (side (s.1, s.2 + 2))) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Fin.sum_univ_three, Fin.isValue]
  rw [show (0 : Fin 3) + 1 = 1 by decide, show (0 : Fin 3) + 2 = 2 by decide,
    show (1 : Fin 3) + 1 = 2 by decide, show (1 : Fin 3) + 2 = 0 by decide,
    show (2 : Fin 3) + 1 = 0 by decide, show (2 : Fin 3) + 2 = 1 by decide]
  ring

/-- A weighted sum over sides of a variation concentrated at the crossings of a closed curve is
the sum over its segments of the two sides of each segment. -/
theorem sum_sides_eq_sum_segments {S ι : Type*} [Fintype S] [Fintype ι] [DecidableEq E]
    [DecidableEq S] (edge : S → E) (w : S → R) (x : ι → R) (e : ι → E) (next : ι ≃ ι)
    (inn out : ι → S) (hin : ∀ i, edge (inn i) = e i) (hout : ∀ i, edge (out i) = e (next i))
    (hne : ∀ i, out i ≠ inn (next i))
    (honly : ∀ i s, edge s = e (next i) → s = out i ∨ s = inn (next i)) :
    ∑ s, (∑ k, if e k = edge s then x k else 0) * w s =
      ∑ i, (x i * w (inn i) + x (next i) * w (out i)) := by
  have key : ∀ i, ∑ s, (if e (next i) = edge s then w s else 0) =
      w (out i) + w (inn (next i)) := fun i => by
    rw [← Finset.sum_filter, ← Finset.sum_pair (hne i)]
    refine Finset.sum_congr ?_ fun s _ => rfl
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · exact fun h => honly i s h.symm
    · rintro (rfl | rfl)
      · exact (hout i).symm
      · exact (hin (next i)).symm
  calc ∑ s, (∑ k, if e k = edge s then x k else 0) * w s
      = ∑ k, x k * ∑ s, (if e k = edge s then w s else 0) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ => by
          split <;> simp
    _ = ∑ i, x (next i) * (w (out i) + w (inn (next i))) := by
        rw [← next.sum_comp fun k => x k * ∑ s, (if e k = edge s then w s else 0)]
        exact Finset.sum_congr rfl fun i _ => by rw [key i]
    _ = ∑ i, (x i * w (inn i) + x (next i) * w (out i)) := by
        simp only [mul_add, Finset.sum_add_distrib]
        rw [next.sum_comp fun k => x k * w (inn k)]
        ring

end Teichmuller.Penner
