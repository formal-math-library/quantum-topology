import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Traces of maps anticommuting with a differential

If `T` anticommutes with a differential `E`, the signs on the boundaries and on the image of the
complement of the cycles cancel, so that only the map induced on the homology contributes to
`LinearMap.trace`; in particular it is zero when `T` sends every cycle to a boundary.
-/

namespace LinearMap

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- A map which anticommutes with a differential and sends cycles to boundaries is traceless. -/
theorem trace_eq_zero_of_anticommute {T E : Module.End k V} (hE : E * E = 0)
    (hT : E * T = -(T * E)) (h : ∀ v, E v = 0 → ∃ w, E w = T v) : LinearMap.trace k V T = 0 := by
  obtain ⟨g, hg⟩ := E.rangeRestrict.exists_rightInverse_of_surjective E.range_rangeRestrict
  obtain ⟨H, hH⟩ := exists_extend g
  have hEHE : ∀ v, E (H (E v)) = E v := fun v => by
    rw [show H (E v) = g ⟨E v, mem_range_self E v⟩ from
      LinearMap.congr_fun hH ⟨E v, mem_range_self E v⟩]
    exact congrArg Subtype.val (LinearMap.congr_fun hg ⟨E v, mem_range_self E v⟩)
  have hEE : ∀ v, E (E v) = 0 := fun v => LinearMap.congr_fun hE v
  have hET : ∀ v, E (T v) = -T (E v) := fun v => LinearMap.congr_fun hT v
  have h₁ : LinearMap.trace k V T =
      LinearMap.trace k V (T * (1 - H * E)) - LinearMap.trace k V (T * (E * H)) := by
    have e : T * H * E = T * (H * E) := mul_assoc _ _ _
    rw [mul_sub, mul_one, map_sub, ← e, trace_mul_comm k (T * H) E, ← mul_assoc E T, hT, neg_mul,
      map_neg, mul_assoc T E]
    abel
  have hmem : ∀ v, (T * (1 - H * E - E * H)) v ∈ range E := fun v => by
    obtain ⟨w, hw⟩ := h (v - H (E v)) (by rw [map_sub, hEHE, sub_self])
    refine ⟨w + T (H v), ?_⟩
    simp [map_add, hw, hET, sub_eq_add_neg]
  have hzero : ∀ v, (T * (1 - H * E - E * H)) (E v) = 0 := fun v => by
    simp [hEE, hEHE]
  rw [h₁, ← map_sub, ← mul_sub]
  refine (isNilpotent_trace_of_isNilpotent ⟨2, LinearMap.ext fun v => ?_⟩).eq_zero
  obtain ⟨w, hw⟩ := hmem v
  rw [sq, Module.End.mul_apply, ← hw]
  exact hzero w

end LinearMap
