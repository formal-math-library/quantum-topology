/-
Moving a Jordan curve to a round circle.
-/
import Canon.Lemmas.Jordan.CurveIsotopy

/-!
# Moving a Jordan curve to a round circle

A Jordan curve around the origin is carried onto a round circle by an isotopy of the plane that
fixes the points near the origin and those far away
(`Surface.exists_isotopy_sphere_of_isJordanCurve`).
-/

open Topology Set

namespace Surface

section Nested

open Metric Jordan

/-- A homeomorphism of the plane that fixes every point outside a closed disc about the origin
fixes the points of the boundary circle as well. -/
theorem eq_self_of_le_norm (e : ℂ ≃ₜ ℂ) {b : ℝ} (hb : 0 < b)
    (h : ∀ z, z ∉ closedBall (0 : ℂ) b → e z = z) {z : ℂ} (hz : b ≤ ‖z‖) : e z = z := by
  have hcl : IsClosed {w : ℂ | e w = w} := isClosed_eq e.continuous continuous_id
  have hsub : (closedBall (0 : ℂ) b)ᶜ ⊆ {w : ℂ | e w = w} := fun w hw => h w hw
  have hz' : z ∈ closure (closedBall (0 : ℂ) b)ᶜ := by
    rw [closure_compl, interior_closedBall (0 : ℂ) hb.ne']
    simpa using hz
  exact hcl.closure_subset_iff.2 hsub hz'

/-- **Moving a Jordan curve around the origin onto a small round circle.** A Jordan curve `J`
that goes around the closed disc of radius `a` and lies in the open disc of radius `b` is carried
onto the circle of radius `17 a / 18` by an isotopy of the plane that fixes the points of norm
less than `a / 2` and the points of norm at least `b`. -/
theorem exists_isotopy_sphere_of_isJordanCurve {J : Set ℂ} (hJ : IsJordanCurve J) {a b : ℝ}
    (ha : 0 < a) (hball : closedBall (0 : ℂ) a ⊆ inside J) (hb : J ⊆ ball 0 b) :
    ∃ K : unitInterval → ℂ ≃ₜ ℂ, Continuous (fun p : unitInterval × ℂ => K p.1 p.2) ∧
      K 0 = Homeomorph.refl ℂ ∧ K 1 '' J = sphere 0 (17 * a / 18) ∧
      (∀ t z, ‖z‖ < a / 2 → K t z = z) ∧ ∀ t z, b ≤ ‖z‖ → K t z = z := by
  obtain ⟨γ, hγ, hinj, rfl⟩ := hJ
  obtain ⟨K, hK, h0, h1, hfix⟩ := exists_isotopy_sphere hγ hinj ha hball hb
  have hb0 : 0 < b := (norm_nonneg (γ 1)).trans_lt (mem_ball_zero_iff.1 (hb (mem_range_self 1)))
  refine ⟨K, hK, h0, h1, fun t z hz => hfix t z fun hmem => hmem.2 (mem_ball_zero_iff.2 hz),
    fun t z hz => eq_self_of_le_norm (K t) hb0 (fun w hw => hfix t w fun hmem => hw hmem.1) hz⟩

end Nested

end Surface
