/-
The limiting argument of the proportionality principle.
-/
import Canon.Hyperbolic.IdealTetrahedron
import Canon.Lemmas.Hyperbolic.Lobachevsky
import Canon.Manifold3.GromovNorm.Proofs.SimplexBound

/-!
# From the two bounds to proportionality

The upper bound says that a bound `a` on the norms of cycles of a hyperbolic manifold gives
`Vol ≤ v₃ a`; smearing gives cycles of norm at most `Vol / (v₃ - η)` for every small `η`.  The
passage to the limit is here.

## Main results

* `Manifold3.GromovThurston.v3_pos`: `v₃` is positive.
* `Manifold3.GromovThurston.toReal_eq_v3_mul_of_bounds`: the limiting argument.
-/

namespace Manifold3.GromovThurston

/-- The constant `v₃` is positive. -/
theorem v3_pos : 0 < Hyperbolic.v3 := by
  rw [v3_eq]
  linarith [Hyperbolic.three_mul_lobachevsky_pi_div_three_bounds.1]

/-- A finite volume `V` is `v₃ s`, for `s ≥ 0`, as soon as `V ≤ v₃ s` and `s` is at most
`V / (v₃ - η)` for every `η` between `0` and `v₃`. -/
theorem toReal_eq_v3_mul_of_bounds {V : ENNReal} (hV : V ≠ ⊤) {s : ℝ} (hs : 0 ≤ s)
    (hle : V ≤ ENNReal.ofReal (Hyperbolic.v3 * s))
    (hge : ∀ η, 0 < η → η < Hyperbolic.v3 → s ≤ V.toReal / (Hyperbolic.v3 - η)) :
    V.toReal = Hyperbolic.v3 * s := by
  have hv := v3_pos
  refine le_antisymm (((ENNReal.toReal_le_toReal hV ENNReal.ofReal_ne_top).2 hle).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg hv.le hs))) ?_
  rw [← le_div_iff₀' hv]
  refine le_of_forall_gt_imp_ge_of_dense fun r hr => ?_
  have hr0 : 0 < r := (div_nonneg ENNReal.toReal_nonneg hv.le).trans_lt hr
  have hlt : V.toReal / r < Hyperbolic.v3 := by
    rw [div_lt_iff₀ hv] at hr
    rw [div_lt_iff₀ hr0]
    linarith
  have hVr : 0 ≤ V.toReal / r := div_nonneg ENNReal.toReal_nonneg hr0.le
  refine (hge ((Hyperbolic.v3 - V.toReal / r) / 2) (by linarith) (by linarith)).trans ?_
  rw [div_le_iff₀ (by linarith), ← div_le_iff₀' hr0]
  linarith

end Manifold3.GromovThurston
