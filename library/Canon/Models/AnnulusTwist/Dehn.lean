import Canon.Models.AnnulusTwist.Raw
import Canon.Models.AnnulusTwist.Pieces

noncomputable section

namespace AnnulusTwist.Dehn

open AnnulusTwist
open Set unitInterval

/-- The ramp vanishes at every height `h ≥ -1/4`. -/
theorem bump_of_top {h : ℝ} (hh : -1 / 4 ≤ h) : bump h = 0 := by
  rw [bump, max_eq_left (by linarith)]
  norm_num

/-- The ramp is `2` at every height `h ≤ -3/4`. -/
theorem bump_of_bottom {h : ℝ} (hh : h ≤ -3 / 4) : bump h = 2 := by
  rw [bump, max_eq_right (by linarith), min_eq_left (by linarith)]

/-- Every twist is the identity at heights `h ≥ -1/4`. -/
theorem tau_of_top (s : ℝ) (x : F) (h : (-1/4 : ℝ) ≤ x.2) : tau s x = x := by
  simp [tau, bump_of_top h]

/-- The full twist `τ_1` is the identity at heights `h ≤ -3/4`: it turns those circles by a full
turn. -/
theorem tau_one_of_bottom (x : F) (h : (x.2 : ℝ) ≤ -3/4) : tau 1 x = x := by
  simp only [tau, bump_of_bottom h, mul_one]
  rw [mul_comm Real.pi 2, Circle.exp_two_pi, mul_one]

/-- Every twist fixes every point of the edge, which runs on the top circle. -/
theorem tau_aEdge (s : ℝ) (t : I) : tau s (aEdge t) = aEdge t := by
  refine tau_of_top s _ ?_
  have h1 : ((aEdge t).2 : ℝ) = 1 := coe_hgt (by norm_num) le_rfl
  rw [h1]
  norm_num

/-- The slide composed with the twist starts at the identity: `U_0 ∘ τ_0 = id`. -/
theorem U_comp_tau_zero : ∀ x, U 0 (tau 0 x) = x := fun x => by
  rw [tau_zero, U_zero]

theorem injective_U_comp_tau : owed_injective_U →
    ∀ s : I, Function.Injective fun x => U s (tau s x) := fun hU s =>
  (hU s).comp (owed_tau_holds.2 s).1

theorem continuous_U_comp_tau : owed_continuous_U →
    Continuous fun p : I × F => U p.1 (tau p.1 p.2) := fun hU =>
  hU.comp (continuous_fst.prodMk owed_tau_holds.1)

end AnnulusTwist.Dehn
