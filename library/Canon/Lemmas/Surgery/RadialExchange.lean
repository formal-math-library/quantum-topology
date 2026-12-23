/-
The radial exchange between a sphere times a ball and a ball times a sphere.
-/
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Group.Basic

/-!
# The radial exchange

For real normed spaces `E` and `F`, the product `S(E) × D(F)` of the unit sphere of `E` with the
closed unit ball of `F` and the product `D(E) × S(F)` correspond to each other away from
`S(E) × {0}` and `{0} × S(F)`: for unit vectors `u`, `v` and `0 < t ≤ 1` the point `(u, t v)` of
the first is exchanged with the point `(t u, v)` of the second.  This is the correspondence
between the tube which a surgery removes, minus its core, and the piece which it glues in, minus
the centre of that piece.

* `Surgery.radialExchange p hp`: the point `(‖w‖ u, w / ‖w‖)` for `p = (u, w)` with `w ≠ 0`.
* `Surgery.radialExchangeBack e q`: the point `(z / ‖z‖, ‖z‖ v)` for `q = (z, v)`, the
  direction `z / ‖z‖` being replaced by the unit vector `e` when `z = 0`.
-/

open Metric

namespace Surgery

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The radial exchange `(u, w) ↦ (‖w‖ u, w / ‖w‖)`, from the points `(u, w)` of `S(E) × D(F)`
with `w ≠ 0` to `D(E) × S(F)`. -/
noncomputable def radialExchange (p : sphere (0 : E) 1 × closedBall (0 : F) 1)
    (hp : (p.2 : F) ≠ 0) : closedBall (0 : E) 1 × sphere (0 : F) 1 :=
  (⟨‖(p.2 : F)‖ • (p.1 : E), by
      rw [mem_closedBall_zero_iff, norm_smul, norm_norm, mem_sphere_zero_iff_norm.1 p.1.2,
        mul_one]
      exact mem_closedBall_zero_iff.1 p.2.2⟩,
    ⟨‖(p.2 : F)‖⁻¹ • (p.2 : F), by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hp)]⟩)

/-- The way back `(z, v) ↦ (z / ‖z‖, ‖z‖ v)` of the radial exchange, from `D(E) × S(F)` to
`S(E) × D(F)`; at `z = 0`, where no direction is given, the unit vector `e` is taken. -/
noncomputable def radialExchangeBack (e : sphere (0 : E) 1)
    (q : closedBall (0 : E) 1 × sphere (0 : F) 1) : sphere (0 : E) 1 × closedBall (0 : F) 1 :=
  open Classical in
  (⟨if (q.1 : E) = 0 then e else ‖(q.1 : E)‖⁻¹ • (q.1 : E), by
      rw [mem_sphere_zero_iff_norm]
      split_ifs with h
      · exact mem_sphere_zero_iff_norm.1 e.2
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]⟩,
    ⟨‖(q.1 : E)‖ • (q.2 : F), by
      rw [mem_closedBall_zero_iff, norm_smul, norm_norm, mem_sphere_zero_iff_norm.1 q.2.2,
        mul_one]
      exact mem_closedBall_zero_iff.1 q.1.2⟩)

/-- The first component of the radial exchange of `p = (u, w)` with `w ≠ 0` is `‖w‖ • u`. -/
theorem coe_radialExchange_fst (p : sphere (0 : E) 1 × closedBall (0 : F) 1)
    (hp : (p.2 : F) ≠ 0) : ((radialExchange p hp).1 : E) = ‖(p.2 : F)‖ • (p.1 : E) :=
  rfl

/-- The second component of the radial exchange of `p = (u, w)` with `w ≠ 0` is the unit vector
`‖w‖⁻¹ • w`. -/
theorem coe_radialExchange_snd (p : sphere (0 : E) 1 × closedBall (0 : F) 1)
    (hp : (p.2 : F) ≠ 0) : ((radialExchange p hp).2 : F) = ‖(p.2 : F)‖⁻¹ • (p.2 : F) :=
  rfl

/-- The first component of the radial exchange of a point has the norm of its second
component. -/
theorem norm_radialExchange_fst (p : sphere (0 : E) 1 × closedBall (0 : F) 1)
    (hp : (p.2 : F) ≠ 0) : ‖((radialExchange p hp).1 : E)‖ = ‖(p.2 : F)‖ := by
  rw [coe_radialExchange_fst, norm_smul, norm_norm, mem_sphere_zero_iff_norm.1 p.1.2, mul_one]

/-- The first component of the way back of the radial exchange at `q = (z, v)` with `z ≠ 0` is the
unit vector `‖z‖⁻¹ • z`. -/
theorem coe_radialExchangeBack_fst (e : sphere (0 : E) 1)
    (q : closedBall (0 : E) 1 × sphere (0 : F) 1) (hq : (q.1 : E) ≠ 0) :
    ((radialExchangeBack e q).1 : E) = ‖(q.1 : E)‖⁻¹ • (q.1 : E) :=
  if_neg hq

/-- At `q = (z, v)`, the second component of the way back of the radial exchange is `‖z‖ • v`. -/
theorem coe_radialExchangeBack_snd (e : sphere (0 : E) 1)
    (q : closedBall (0 : E) 1 × sphere (0 : F) 1) :
    ((radialExchangeBack e q).2 : F) = ‖(q.1 : E)‖ • (q.2 : F) :=
  rfl

/-- The second component of the point which `q = (z, v)` comes from has the norm of `z`. -/
theorem norm_radialExchangeBack_snd (e : sphere (0 : E) 1)
    (q : closedBall (0 : E) 1 × sphere (0 : F) 1) :
    ‖((radialExchangeBack e q).2 : F)‖ = ‖(q.1 : E)‖ := by
  rw [coe_radialExchangeBack_snd, norm_smul, norm_norm, mem_sphere_zero_iff_norm.1 q.2.2,
    mul_one]

/-- Points `p = (u, w)` and `q = (z, v)` with `w ≠ 0`, `w = ‖z‖ v` and `z = ‖w‖ u` are
exchanged: `p` is the point which `q` comes from. -/
theorem radialExchangeBack_eq (e : sphere (0 : E) 1)
    {p : sphere (0 : E) 1 × closedBall (0 : F) 1} {q : closedBall (0 : E) 1 × sphere (0 : F) 1}
    (hp : (p.2 : F) ≠ 0) (h1 : (p.2 : F) = ‖(q.1 : E)‖ • (q.2 : F))
    (h2 : (q.1 : E) = ‖(p.2 : F)‖ • (p.1 : E)) : radialExchangeBack e q = p := by
  have hn : ‖(q.1 : E)‖ = ‖(p.2 : F)‖ := by
    rw [h2, norm_smul, norm_norm, mem_sphere_zero_iff_norm.1 p.1.2, mul_one]
  have hq : (q.1 : E) ≠ 0 := by
    rw [← norm_ne_zero_iff, hn]
    exact norm_ne_zero_iff.2 hp
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · rw [coe_radialExchangeBack_fst e q hq, hn, h2, smul_smul,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hp), one_smul]
  · rw [coe_radialExchangeBack_snd, h1]

/-- The way back undoes the radial exchange. -/
theorem radialExchangeBack_radialExchange (e : sphere (0 : E) 1)
    (p : sphere (0 : E) 1 × closedBall (0 : F) 1) (hp : (p.2 : F) ≠ 0) :
    radialExchangeBack e (radialExchange p hp) = p := by
  refine radialExchangeBack_eq e hp ?_ rfl
  rw [norm_radialExchange_fst, coe_radialExchange_snd, smul_smul,
    mul_inv_cancel₀ (norm_ne_zero_iff.2 hp), one_smul]

/-- On the points `(z, v)` with `‖z‖ = 1` the way back is the identity `(z, v) ↦ (z, v)`. -/
theorem radialExchangeBack_of_norm_eq_one (e : sphere (0 : E) 1)
    (q : closedBall (0 : E) 1 × sphere (0 : F) 1) (hq : ‖(q.1 : E)‖ = 1) :
    radialExchangeBack e q =
      (⟨q.1, mem_sphere_zero_iff_norm.2 hq⟩, ⟨q.2, sphere_subset_closedBall q.2.2⟩) := by
  have hq0 : (q.1 : E) ≠ 0 := by
    rw [← norm_ne_zero_iff, hq]
    exact one_ne_zero
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · exact (coe_radialExchangeBack_fst e q hq0).trans
      (show ‖(q.1 : E)‖⁻¹ • (q.1 : E) = q.1 by rw [hq, inv_one, one_smul])
  · exact (coe_radialExchangeBack_snd e q).trans
      (show ‖(q.1 : E)‖ • (q.2 : F) = q.2 by rw [hq, one_smul])

/-- Away from the centre `z = 0` the way back is injective. -/
theorem radialExchangeBack_inj (e : sphere (0 : E) 1)
    {q q' : closedBall (0 : E) 1 × sphere (0 : F) 1} (hq : (q.1 : E) ≠ 0) (hq' : (q'.1 : E) ≠ 0)
    (h : radialExchangeBack e q = radialExchangeBack e q') : q = q' := by
  have h1 : ‖(q.1 : E)‖⁻¹ • (q.1 : E) = ‖(q'.1 : E)‖⁻¹ • (q'.1 : E) := by
    rw [← coe_radialExchangeBack_fst e q hq, ← coe_radialExchangeBack_fst e q' hq', h]
  have h2 : ‖(q.1 : E)‖ • (q.2 : F) = ‖(q'.1 : E)‖ • (q'.2 : F) := by
    rw [← coe_radialExchangeBack_snd e q, ← coe_radialExchangeBack_snd e q', h]
  have hn : ‖(q.1 : E)‖ = ‖(q'.1 : E)‖ := by
    rw [← norm_radialExchangeBack_snd e q, ← norm_radialExchangeBack_snd e q', h]
  have hn0 : ‖(q'.1 : E)‖ ≠ 0 := norm_ne_zero_iff.2 hq'
  rw [hn] at h1 h2
  exact Prod.ext (Subtype.ext (smul_right_injective _ (inv_ne_zero hn0) h1))
    (Subtype.ext (smul_right_injective _ hn0 h2))

end Surgery
