import Canon.Lemmas.FurtherTheory.UnitalCohFT.FrobeniusAlgebra

/-!
# The weight of a projector

Let `e` be an idempotent of the quantum product of a homogeneous theory.  As the product varies
along the Euler field, so does the idempotent, and the equation `e · e = e` fixes its derivative.
This is `-μ(e)`, so the projectors have weight zero.

## Main results

* `Supplements.CohFT.eq_neg_apply_of_idempotent`: the derivative of an idempotent.
-/

open ModuliIntersectionData StableMappingClass.Recon FurtherTheory.CohFT

namespace Supplements.CohFT

variable {M : ModuliIntersectionData.{1}} {V : Type} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {F : UnitalCohFT M V} {μ : Module.End ℂ V} {δ : ℂ} {r : V}

/-- The derivative of the product along the Euler field. -/
theorem integral_omega_four (hF : F.IsHomogeneous μ δ r) (u w y : V) :
    M.integral 0 4 (F.omega 0 4 ![u, w, y, r]) =
      F.pairing (F.mul (μ u) w + F.mul u (μ w) - μ (F.mul u w)) y := by
  have hM := F.isDeligneMumford
  have Hx := intersectionFacts_of_isDeligneMumford hM
  have : Nonempty (M.space 0 3) := Hx.pathConnectedSpace_zero_three.nonempty
  obtain ⟨β, hβ⟩ := exists_isPushforward_space hM (by norm_num : 2 < 2 * 0 + 3)
    (M.forget (by norm_num)) (M.integral 0 4) (F.omega 0 4 ![u, w, y, r])
  have h := hβ 1
  rwa [pairing_mul_defect hM hF u w y hβ, map_one, mul_one, mul_one, map_smul,
    Hx.toIntegralFacts.integral_one, smul_eq_mul, mul_one, eq_comm] at h

/-- **Projectors have weight zero**: the derivative `x` of an idempotent `e` along the Euler field,
which solves the derivative `x = 2 e x + C(e, e)` of the equation `e · e = e`, is `-μ(e)`. -/
theorem eq_neg_apply_of_idempotent (hF : F.IsHomogeneous μ δ r) {e : V} (he : F.mul e e = e)
    (x : V) : (∀ y, F.pairing x y = 2 * F.pairing (F.mul e x) y +
      M.integral 0 4 (F.omega 0 4 ![e, e, y, r])) ↔ x = -μ e := by
  have hM := F.isDeligneMumford
  let L : Module.End ℂ V := mulRight F e
  have hL : ∀ v, F.mul v e = L v := fun _ => rfl
  have hL' : ∀ v, F.mul e v = L v := mul_comm' hM F e
  have hLL : ∀ v, L (L v) = L v := fun v => by
    rw [← hL v, ← hL, FurtherTheory.CohFT.mul_assoc hM, he]
  simp only [integral_omega_four hF, he, hL, hL']
  have h : (∀ y, F.pairing x y = 2 * F.pairing (L x) y +
      F.pairing (L (μ e) + L (μ e) - μ e) y) ↔ x = (2 : ℂ) • L (x + μ e) - μ e := by
    rw [← (F.pairing.toDual F.pairing_nondegenerate).injective.eq_iff, LinearMap.ext_iff]
    refine forall_congr' fun y => ?_
    show _ ↔ F.pairing x y = F.pairing ((2 : ℂ) • L (x + μ e) - μ e) y
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul]
    exact ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
  rw [h]
  constructor
  · intro hx
    have h₁ : x + μ e = (2 : ℂ) • L (x + μ e) := by
      conv_lhs => rw [hx, sub_add_cancel]
    have h₂ := congrArg L h₁
    rw [map_smul, hLL, two_smul, left_eq_add] at h₂
    rw [h₂, smul_zero] at h₁
    exact eq_neg_of_add_eq_zero_left h₁
  · rintro rfl
    simp

end Supplements.CohFT
