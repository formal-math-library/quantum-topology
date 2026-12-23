/-
The dimension of the space of covariantly constant sections.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.Evaluation

/-!
# The dimension of the covariantly constant sections

As evaluation at a curve is bijective, the covariantly constant sections have the dimension of
the vacua of any one curve, and there are none but zero where these vanish.

## Main results

* `FarTopology.ConformalBlocks.finrank_flatSections`.
* `FarTopology.ConformalBlocks.exists_flatSections_apply_eq`: a section through each vacuum.
* `FarTopology.ConformalBlocks.flatSections_eq_bot_iff`.
-/

open BordismB

noncomputable section

namespace FarTopology.ConformalBlocks

variable {N : ℕ} (hN : 2 ≤ N) {K : ℕ} {S : MarkedSurface} (l : S.points → Weight N K) {m : ℕ}

/-- **The sections have the dimension of the vacua of each curve.** -/
theorem finrank_flatSections (c : PointedCurve S m) :
    Module.finrank ℂ (flatSections hN l) = Module.finrank ℂ (vacua hN c l) :=
  (LinearEquiv.ofBijective _ (bijective_vacuumValue hN l c)).finrank_eq

/-- **Through each vacuum of a curve passes a covariantly constant section.** -/
theorem exists_flatSections_apply_eq (c : PointedCurve S m)
    {v : Module.Dual ℂ (StateSpace hN l m)} (hv : v ∈ vacua hN c l) :
    ∃ Φ ∈ flatSections hN l, Φ m c = v :=
  have ⟨Φ, hΦ⟩ := (bijective_vacuumValue hN l c).2 ⟨v, hv⟩
  ⟨Φ.1, Φ.2, congrArg Subtype.val hΦ⟩

/-- There is no section but zero exactly where a curve has no vacuum but zero. -/
theorem flatSections_eq_bot_iff (c : PointedCurve S m) :
    flatSections hN l = ⊥ ↔ vacua hN c l = ⊥ := by
  simp only [← Submodule.subsingleton_iff_eq_bot]
  exact (Equiv.ofBijective _ (bijective_vacuumValue hN l c)).subsingleton_congr

end FarTopology.ConformalBlocks

end
