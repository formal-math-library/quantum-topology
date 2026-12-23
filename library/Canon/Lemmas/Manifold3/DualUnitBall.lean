/-
The dual Thurston norm ball and the annihilator of the classes of norm zero.
-/
import Canon.Manifold3.ThurstonSeminorm

/-!
# The dual unit ball lies in the annihilator of the null space

The dual Thurston norm is defined for the classes in `H₁(N; ℝ)` that pair to zero with every class
of norm zero.  This restriction follows from the inequality that defines the ball.

* `Manifold3.mem_dualUnitBall_iff`: the dual unit ball is the unit ball of the dual norm.
-/

namespace Manifold3

variable {N : Type*} [TopologicalSpace N] {x₀ : N}

/-- **The dual unit ball is the unit ball of the dual norm.** A class `β` belongs to the dual unit
ball of the seminorm `p` exactly when it annihilates the null space of `p` and pairs to at most `1`
with every class `v` of the unit ball of `p`. -/
theorem mem_dualUnitBall_iff (p : Seminorm ℝ (RealFirstCohomology N x₀))
    (β : RealFirstHomology N x₀) :
    β ∈ dualUnitBall p ↔
      (∀ v, p v = 0 → kroneckerPairing v β = 0) ∧ ∀ v, p v ≤ 1 → kroneckerPairing v β ≤ 1 := by
  refine ⟨fun h => ⟨fun v hv => ?_, fun v hv => h v (p.mem_closedBall_zero.2 hv)⟩,
    fun h v hv => h.2 v (p.mem_closedBall_zero.1 hv)⟩
  by_contra hne
  -- a multiple of `v` pairs to `2` and still has norm zero
  have h2 := h ((2 / kroneckerPairing v β) • v) (p.mem_closedBall_zero.2 (by
    rw [map_smul_eq_mul, hv, mul_zero]; exact zero_le_one))
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hne] at h2
  norm_num at h2

end Manifold3
