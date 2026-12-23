import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Path
import Mathlib.Topology.Algebra.Group.Basic

noncomputable section

namespace XTransport

open unitInterval

variable {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X] [Group X] [IsTopologicalGroup X]

/-- The product `s t` of two points of the unit interval, as a continuous map. -/
def intervalMul : C(I × I, I) :=
  ⟨fun p => ⟨(p.1 : ℝ) * p.2, unitInterval.mul_mem p.1.2 p.2.2⟩,
    ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩

/-- The map `(m, t) ↦ α t * x⁻¹ * g m` on `Y × [0, 1]`. -/
def groupHomotopy {x y : X} (α : Path x y) (g : C(Y, X)) : C(Y × I, X) :=
  ⟨fun q => α q.2 * x⁻¹ * g q.1,
    ((α.continuous.comp continuous_snd).mul continuous_const).mul
      (g.continuous.comp continuous_fst)⟩

/-- At `t = 0` the map `(m, t) ↦ α t * x⁻¹ * g m` is `g`. -/
theorem groupHomotopy_zero {x y : X} (α : Path x y) (g : C(Y, X)) (m : Y) :
    groupHomotopy α g (m, 0) = g m := by
  show α 0 * x⁻¹ * g m = g m
  rw [Path.source, mul_inv_cancel, one_mul]

/-- On a point that `g` sends to `x`, the map `(m, t) ↦ α t * x⁻¹ * g m` follows `α`. -/
theorem groupHomotopy_of_eq {x y : X} (α : Path x y) (g : C(Y, X)) {m : Y} (hm : g m = x)
    (t : I) : groupHomotopy α g (m, t) = α t := by
  show α t * x⁻¹ * g m = α t
  rw [hm, inv_mul_cancel_right]

/-- The product `0 t` is `0`. -/
theorem intervalMul_zero_left (t : I) : intervalMul (0, t) = 0 :=
  Subtype.ext (zero_mul (t : ℝ))

/-- The product `s 0` is `0`. -/
theorem intervalMul_zero_right (s : I) : intervalMul (s, 0) = 0 :=
  Subtype.ext (mul_zero (s : ℝ))

/-- The product `1 t` is `t`. -/
theorem intervalMul_one_left (t : I) : intervalMul (1, t) = t :=
  Subtype.ext (one_mul (t : ℝ))

/-- Two maps `Y × [0, 1] → X` into a topological group that agree on `Y × 0` and on `B × [0, 1]`
are homotopic rel `Y × 0 ∪ B × [0, 1]`. -/
theorem homotopicRel_cylinder_of_group (F F' : C(Y × I, X)) (B : Set Y)
    (h0 : ∀ m, F (m, 0) = F' (m, 0)) (hB : ∀ p ∈ B, ∀ t, F (p, t) = F' (p, t)) :
    F.HomotopicRel F' {q | q.2 = 0 ∨ q.1 ∈ B} := by
  let k : C(I × (Y × I), Y × I) :=
    ⟨fun q => (q.2.1, intervalMul (q.1, q.2.2)), by fun_prop⟩
  refine ⟨{ toFun := fun q => F q.2 * ((F (k q))⁻¹ * F' (k q))
            continuous_toFun := by fun_prop
            map_zero_left := fun q => ?_
            map_one_left := fun q => ?_
            prop' := fun s q hq => ?_ }⟩
  · show F q * ((F (q.1, intervalMul (0, q.2)))⁻¹ * F' (q.1, intervalMul (0, q.2))) = F q
    rw [intervalMul_zero_left, h0, inv_mul_cancel, mul_one]
  · show F q * ((F (q.1, intervalMul (1, q.2)))⁻¹ * F' (q.1, intervalMul (1, q.2))) = F' q
    rw [intervalMul_one_left, mul_inv_cancel_left]
  · show F q * ((F (q.1, intervalMul (s, q.2)))⁻¹ * F' (q.1, intervalMul (s, q.2))) = F q
    rcases hq with hq | hq
    · rw [hq, intervalMul_zero_right, h0, inv_mul_cancel, mul_one]
    · rw [hB q.1 hq (intervalMul (s, q.2)), inv_mul_cancel, mul_one]

/-- Two maps `Y × [0, 1] → X` into a topological group that agree on `Y × 0` and on `B × [0, 1]`
have ends at `t = 1` homotopic rel `B`. -/
theorem homotopicRel_top_of_group (F F' : C(Y × I, X)) (B : Set Y)
    (h0 : ∀ m, F (m, 0) = F' (m, 0)) (hB : ∀ p ∈ B, ∀ t, F (p, t) = F' (p, t)) :
    (F.comp ⟨fun m => (m, 1), by fun_prop⟩).HomotopicRel
      (F'.comp ⟨fun m => (m, 1), by fun_prop⟩) B := by
  refine ⟨{ toFun := fun q => F (q.2, 1) * ((F (q.2, q.1))⁻¹ * F' (q.2, q.1))
            continuous_toFun := by fun_prop
            map_zero_left := fun m => ?_
            map_one_left := fun m => ?_
            prop' := fun s m hm => ?_ }⟩
  · show F (m, 1) * ((F (m, 0))⁻¹ * F' (m, 0)) = F (m, 1)
    rw [h0, inv_mul_cancel, mul_one]
  · show F (m, 1) * ((F (m, 1))⁻¹ * F' (m, 1)) = F' (m, 1)
    rw [mul_inv_cancel_left]
  · show F (m, 1) * ((F (m, s))⁻¹ * F' (m, s)) = F (m, 1)
    rw [hB m hm s, inv_mul_cancel, mul_one]

end XTransport
