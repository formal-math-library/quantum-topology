import Canon.Geometry.Hyperbolic.PoincareBall.LimitSet
import Canon.Lemmas.PoincareBall.Translation

/-!
# The translation `z ↦ (3z + 1) / (z + 3)` as a hyperbolic isometry of the unit disc

The Möbius map `PoincareBall.discTranslation` of the unit disc of `ℂ`, as an element
`PoincareBall.discTranslationIso` of the isometry group of the Poincaré disc: a translation along
the real diameter, with fixed points `1` and `-1` on the circle at infinity. The cyclic group that
it generates is the example on which the Kleinian manifold is tested.
-/

namespace PoincareBall

/-- The translation `z ↦ (3z + 1) / (z + 3)` as a bijection of the open unit disc. -/
noncomputable def discTranslationPerm : Equiv.Perm (Metric.ball (0 : ℂ) 1) where
  toFun z := ⟨discTranslation z,
    mem_ball_zero_iff.2 (norm_discTranslation_lt_one (mem_ball_zero_iff.1 z.2))⟩
  invFun z := ⟨discTranslationInv z,
    mem_ball_zero_iff.2 (norm_discTranslationInv_lt_one (mem_ball_zero_iff.1 z.2))⟩
  left_inv z := Subtype.ext (discTranslationInv_discTranslation (mem_ball_zero_iff.1 z.2))
  right_inv z := Subtype.ext (discTranslation_discTranslationInv (mem_ball_zero_iff.1 z.2))

/-- The translation preserves the hyperbolic distance of the unit disc. -/
theorem discTranslationPerm_mem : discTranslationPerm ∈ isometryGroup ℂ := by
  intro u v
  change Real.arcosh (1 + 2 * ‖discTranslation u - discTranslation v‖ ^ 2 /
    ((1 - ‖discTranslation u‖ ^ 2) * (1 - ‖discTranslation v‖ ^ 2))) = hyperbolicDist u v
  rw [mul_div_assoc, norm_sub_sq_div_discTranslation (mem_ball_zero_iff.1 u.2)
    (mem_ball_zero_iff.1 v.2), ← mul_div_assoc]
  rfl

/-- The translation `z ↦ (3z + 1) / (z + 3)` as a hyperbolic isometry of the unit disc. -/
noncomputable def discTranslationIso : isometryGroup ℂ :=
  ⟨discTranslationPerm, discTranslationPerm_mem⟩

end PoincareBall
