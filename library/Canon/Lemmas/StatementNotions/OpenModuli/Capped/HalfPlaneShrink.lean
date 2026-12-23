/-
Diffeomorphisms of the half plane that shrink a half disc.
-/
import Canon.Lemmas.Analysis.SupportedLinearisation
import Canon.Lemmas.Manifold.HalfSpaceModelMap

/-!
# Shrinking the half plane

A diffeomorphism of the plane that multiplies every point by a positive number restricts to the half
plane. So there are diffeomorphisms of the half plane that multiply a half disc by a given small
number and do not move the points far out.

## Main results

* `Manifold.exists_halfPlane_of_radial`: restriction to the half plane.
* `Manifold.exists_halfPlane_shrink`: the diffeomorphism that shrinks a half disc.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

/-- A diffeomorphism of the plane that multiplies every point by a positive number restricts to the
half plane. -/
theorem exists_halfPlane_of_radial
    (Q : EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ EuclideanSpace ℝ (Fin 2))
    (hQ : ∀ x, ∃ m : ℝ, 0 < m ∧ Q x = m • x) :
    ∃ P : EuclideanHalfSpace 2 ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ EuclideanHalfSpace 2, ∀ y, (P y).1 = Q y.1 := by
  have hQ' (x : EuclideanSpace ℝ (Fin 2)) : ∃ m : ℝ, 0 < m ∧ Q.symm x = m • x := by
    obtain ⟨y, rfl⟩ : ∃ y, Q y = x := ⟨Q.symm x, Q.apply_symm_apply x⟩
    obtain ⟨m, hm, h⟩ := hQ y
    exact ⟨m⁻¹, inv_pos.2 hm, by rw [Q.symm_apply_apply, h, inv_smul_smul₀ hm.ne']⟩
  have key : ∀ F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      (∀ x, ∃ m : ℝ, 0 < m ∧ F x = m • x) → ∀ y : EuclideanHalfSpace 2, 0 ≤ F y.1 0 := by
    intro F hF y
    obtain ⟨m, hm, h⟩ := hF y.1
    rw [h]
    exact mul_nonneg hm.le y.2
  have hs : ∀ F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2), ContDiff ℝ ∞ F →
      ∀ h : ∀ y : EuclideanHalfSpace 2, 0 ≤ F y.1 0, ContMDiff (M' := EuclideanHalfSpace 2)
        (𝓡∂ 2) (𝓡∂ 2) ∞ fun y : EuclideanHalfSpace 2 => ⟨F y.1, h y⟩ := by
    intro F hF h
    have h1 := HalfSpace.contMDiffOn_symm_comp (I := 𝓡∂ 2) (s := univ) (p := fun y => F y.1)
      ((hF.contMDiff.comp (𝓡∂ 2).contMDiff).contMDiffOn) fun y _ => h y
    refine (contMDiffOn_univ.1 h1).congr fun y => Subtype.ext ?_
    exact (HalfSpace.val_symm (h y)).symm
  exact ⟨
    { toFun := fun y => ⟨Q y.1, key Q hQ y⟩
      invFun := fun y => ⟨Q.symm y.1, key Q.symm hQ' y⟩
      left_inv := fun y => Subtype.ext (Q.symm_apply_apply _)
      right_inv := fun y => Subtype.ext (Q.apply_symm_apply _)
      contMDiff_toFun := hs Q Q.contMDiff.contDiff _
      contMDiff_invFun := hs Q.symm Q.symm.contMDiff.contDiff _ }, fun _ => rfl⟩

/-- A diffeomorphism of the half plane: multiplication by `κ` up to radius `r`, the identity from
radius `R`. -/
theorem exists_halfPlane_shrink {κ r R : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hr : 0 ≤ r) (hR : r < R) :
    ∃ P : EuclideanHalfSpace 2 ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ EuclideanHalfSpace 2,
      (∀ y, ‖y.1‖ ≤ r → (P y).1 = κ • y.1) ∧ ∀ y, R ≤ ‖y.1‖ → P y = y := by
  obtain ⟨Q, a, h1, h2, h3⟩ :=
    SupportedLinearisation.exists_radial_shrink (E := EuclideanSpace ℝ (Fin 2)) hκ hκ1 hr hR
  have h0 : Q 0 = 0 := (h1 0).trans (smul_zero _)
  have hi : Injective Q := Q.injective
  have ha (y : EuclideanSpace ℝ (Fin 2)) (hy : y ≠ 0) : 0 < a ‖y‖ := by
    by_contra ha
    have hy' := norm_pos_iff.2 hy
    have hc : Continuous fun t : ℝ => inner ℝ (Q (t • y)) y :=
      (Q.continuous.comp (continuous_id.smul continuous_const)).inner continuous_const
    obtain ⟨t, ht, h4⟩ : (0 : ℝ) ∈ (fun t : ℝ => inner ℝ (Q (t • y)) y) ''
        Icc (1 : ℝ) (max 1 (R / ‖y‖)) := by
      refine intermediate_value_Icc (le_max_left _ _) hc.continuousOn ⟨?_, ?_⟩
      · simp only [one_smul, h1, real_inner_smul_left]
        exact mul_nonpos_of_nonpos_of_nonneg (not_lt.1 ha) real_inner_self_nonneg
      · have h5 : 0 < max 1 (R / ‖y‖) := one_pos.trans_le (le_max_left _ _)
        rw [h3, real_inner_smul_left]
        · exact mul_nonneg h5.le real_inner_self_nonneg
        · rw [norm_smul, Real.norm_of_nonneg h5.le, ← div_le_iff₀ hy']
          exact le_max_right _ _
    have ht0 : t ≠ 0 := (one_pos.trans_le ht.1).ne'
    simp only [h1, real_inner_smul_left, mul_eq_zero, inner_self_eq_zero, hy, ht0, or_false] at h4
    refine smul_ne_zero ht0 hy (hi ?_)
    rw [h1, h4, zero_smul, h0]
  obtain ⟨P, hP⟩ := exists_halfPlane_of_radial Q fun x => by
    rcases eq_or_ne x 0 with rfl | hx
    · exact ⟨1, one_pos, by rw [h0, smul_zero]⟩
    · exact ⟨_, ha x hx, h1 x⟩
  exact ⟨P, fun y hy => (hP y).trans (h2 _ hy), fun y hy => Subtype.ext ((hP y).trans (h3 _ hy))⟩

end Manifold
