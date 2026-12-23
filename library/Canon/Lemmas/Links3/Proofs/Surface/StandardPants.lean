import Canon.Lemmas.Surface.PantsSurface
import Canon.Skein.Surface.Pants

/-!
# The standard pair of pants, in two sizes

The official pair of pants is the closed unit disc without two open discs of radius `1/4`; some
proofs use the disc of radius `2` without two open discs of radius `1/2`. Multiplication by two
carries one onto the other, boundary circle by boundary circle.

## Main results

* `Published3.Links.StandardPants.exists_homeomorph`: the two pairs of pants are homeomorphic by
  multiplication by two.
* `Published3.Links.StandardPants.image_boundary`: the boundary circles correspond.
-/

open Metric Set

namespace Published3.Links.StandardPants

/-- Multiplication by two carries the official pair of pants onto the one of the proofs. -/
theorem image_eq : (fun z : ℂ => 2 * z) '' standardPants = Surface.PantsModel.pants.carrier := by
  have hb : ∀ (c z : ℂ) (r : ℝ), 2 * z ∈ ball c (2 * r) ↔ z ∈ ball (c / 2) r := fun c z r => by
    rw [mem_ball, mem_ball, dist_eq_norm, dist_eq_norm, show 2 * z - c = 2 * (z - c / 2) by ring,
      norm_mul, Complex.norm_ofNat, mul_lt_mul_iff_right₀ two_pos]
  have hc : ∀ z : ℂ, 2 * z ∈ closedBall 0 2 ↔ z ∈ closedBall 0 1 := fun z => by
    rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff, norm_mul, Complex.norm_ofNat]
    constructor <;> intro h <;> linarith
  have h : ∀ z : ℂ, 2 * z ∈ Surface.PantsModel.pants.carrier ↔ z ∈ standardPants := fun z => by
    have h1 := hb (-1) z (1 / 4)
    have h2 := hb 1 z (1 / 4)
    rw [show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num] at h1 h2
    rw [Surface.PantsModel.carrier_eq]
    simp only [Surface.Planar.holedDisc, Surface.Planar.pantsHoles, standardPants, mem_sdiff,
      Finset.mem_insert, Finset.mem_singleton, iUnion_iUnion_eq_or_left, iUnion_iUnion_eq_left,
      mem_union, hc, h1, h2, neg_div]
  ext w
  refine ⟨?_, fun hw => ⟨w / 2, (h _).1 ?_, mul_div_cancel₀ w two_ne_zero⟩⟩
  · rintro ⟨z, hz, rfl⟩
    exact (h z).2 hz
  · rwa [mul_div_cancel₀ w two_ne_zero]

/-- **The pairs of pants agree**: multiplication by two is a homeomorphism from the official pair of
pants onto the one of the proofs. -/
theorem exists_homeomorph :
    ∃ e : standardPants ≃ₜ Surface.PantsModel.Pants, ∀ z, (e z : ℂ) = 2 * z := by
  let m : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ 2 two_ne_zero
  exact ⟨(m.image standardPants).trans (Homeomorph.setCongr image_eq), fun z => rfl⟩

/-- **The boundary circles agree**: the circle `k` of the official pair of pants goes to the circle
`2 - k` of the one of the proofs, which lists the outer circle first. -/
theorem image_boundary (k : Fin 3) :
    range (fun θ => 2 * standardPantsBoundary k θ) =
      sphere (Surface.PantsModel.pants.centre k.rev) (Surface.PantsModel.pants.radius k.rev) := by
  have hr : ∀ (c w : ℂ) (r : ℝ), 0 < r → ‖w‖ = r →
      range (fun θ : Circle => c + w * θ) = sphere c r := fun c w r hr hw => by
    have hw0 : w ≠ 0 := norm_pos_iff.1 (hw ▸ hr)
    ext z
    rw [mem_sphere, dist_eq_norm]
    constructor
    · rintro ⟨θ, rfl⟩
      rw [add_sub_cancel_left, norm_mul, hw, Circle.norm_coe, mul_one]
    · intro hz
      exact ⟨⟨(z - c) / w, by simp [Submonoid.unitSphere, hz, hw, hr.ne']⟩,
        by simp [mul_div_cancel₀ _ hw0]⟩
  fin_cases k
  · rw [← hr _ (-(1 / 2)) _ (Surface.PantsModel.pants.radius_pos _) (by
      simp [Surface.PantsModel.pants])]
    congr 1
    funext θ
    simp [standardPantsBoundary, Surface.PantsModel.pants]
    ring
  · rw [← hr _ (1 / 2) _ (Surface.PantsModel.pants.radius_pos _) (by
      simp [Surface.PantsModel.pants])]
    congr 1
    funext θ
    simp [standardPantsBoundary, Surface.PantsModel.pants]
    ring
  · rw [← hr _ (2 * Complex.I) _ (Surface.PantsModel.pants.radius_pos _) (by
      simp [Surface.PantsModel.pants])]
    congr 1
    funext θ
    simp [standardPantsBoundary, Surface.PantsModel.pants]
    ring

end Published3.Links.StandardPants
