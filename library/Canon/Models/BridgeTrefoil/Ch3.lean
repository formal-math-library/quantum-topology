import Canon.Models.BridgeTrefoil.Statement
import Canon.Models.Winding

noncomputable section

open Function Set Real

namespace BridgeTrefoil

/-- (3b) holds: a map of `[a, b]` into the circle, continuous there, has a continuous angle. -/
theorem holds_owed_3b_angle_lift : owed_3b_angle_lift := by
  intro u a b hu
  rcases le_or_gt a b with hab | hab
  swap
  · exact ⟨0, continuousOn_const, fun c hc => absurd (hc.1.trans hc.2) (not_le.2 hab)⟩
  have hmem : ∀ s : unitInterval, a + (s : ℝ) * (b - a) ∈ Icc a b := fun s =>
    ⟨by nlinarith [mul_nonneg s.2.1 (sub_nonneg.2 hab)],
      by nlinarith [mul_nonneg (sub_nonneg.2 s.2.2) (sub_nonneg.2 hab)]⟩
  let γ : C(unitInterval, Circle) :=
    ⟨fun s => u (a + (s : ℝ) * (b - a)), hu.comp_continuous (by fun_prop) hmem⟩
  obtain ⟨Γ, hΓ⟩ := Winding.exists_lift γ
  refine ⟨fun c => Γ (projIcc 0 1 zero_le_one ((c - a) / (b - a))),
    (Γ.continuous.comp (continuous_projIcc.comp
      ((continuous_id.sub continuous_const).div_const _))).continuousOn, fun c hc => ?_⟩
  show Circle.exp (Γ (projIcc 0 1 zero_le_one ((c - a) / (b - a)))) = u c
  rw [hΓ]
  show u (a + ((projIcc 0 1 zero_le_one ((c - a) / (b - a)) : ℝ)) * (b - a)) = u c
  congr 1
  rcases hab.lt_or_eq with hlt | heq
  · have h01 : (c - a) / (b - a) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith [hc.1]) (by linarith),
        (div_le_one (by linarith)).2 (by linarith [hc.2])⟩
    rw [projIcc_of_mem _ h01]
    field_simp
    ring
  · have hca : c = a := le_antisymm (heq ▸ hc.2) hc.1
    rw [hca, ← heq]
    simp

end BridgeTrefoil
