import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Slide.PushedLoop
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The push read in a coordinate of the whole plane

A coordinate of the plane onto a disc about the origin, radially scaled and possibly reflected,
turns the push near the centre into an isotopy of the plane with compact support.

## Main results

* `Canon.Floer.Heegaard.Slide.exists_capScale`: the coordinate;
* `Canon.Floer.Heegaard.Slide.IsPushParameter.exists_capTwist`: the isotopy.
-/

open Set Filter Function Metric
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Canon.Floer.Heegaard.Slide

open HeegaardFlow.MiddleSurface

/-- A coordinate of the plane onto the disc of radius `1 / π`, in polar coordinates the scale
`openScale s / π` and a change of the sign of the angle by `σ`. -/
theorem exists_capScale {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ j i : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      ContDiff ℝ ∞ j ∧ ContDiffOn ℝ ∞ i (ball 0 π⁻¹) ∧ j 0 = 0 ∧ i 0 = 0 ∧
      (∀ w, j w ∈ ball 0 π⁻¹) ∧ (∀ w, i (j w) = w) ∧ (∀ v ∈ ball 0 π⁻¹, j (i v) = v) ∧
      ∀ x s, 0 < s → j (turnPolar (x, s)) = turnPolar (σ * x, openScale s / π) := by
  obtain ⟨R, hR⟩ : ∃ R : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2),
      ∀ x s, R (turnPolar (x, s)) = turnPolar (σ * x, s) := by
    rcases hσ with rfl | rfl
    · exact ⟨LinearIsometryEquiv.refl ℝ _, fun x s => by simp⟩
    · refine ⟨(Complex.orthonormalBasisOneI.repr.symm.trans Complex.conjLIE).trans
        Complex.orthonormalBasisOneI.repr, fun x s => ?_⟩
      simp only [turnPolar, LinearIsometryEquiv.trans_apply,
        LinearIsometryEquiv.symm_apply_apply, Complex.conjLIE_apply, map_mul,
        Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
      congr 3
      push_cast
      ring
  set u := OpenPartialHomeomorph.univUnitBall (E := EuclideanSpace ℝ (Fin 2))
  have hu : ∀ v, π⁻¹ • u v ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) π⁻¹ := fun v => by
    have h := mem_ball_zero_iff.1 (u.map_source (x := v) (mem_univ v))
    rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    exact mul_lt_of_lt_one_right (inv_pos.2 Real.pi_pos) h
  have hball : ∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) π⁻¹, π • v ∈ u.target := fun v hv => by
    rw [mem_ball_zero_iff] at hv
    show π • v ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    calc π * ‖v‖ < π * π⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ Real.pi_ne_zero
  refine ⟨fun w => π⁻¹ • u (R w), fun v => R.symm (u.symm (π • v)), ?_, ?_, by simp [u],
    by simp [u], fun w => hu _, fun w => ?_, fun v hv => ?_, fun x s hs => ?_⟩
  · exact (contDiff_const_smul π⁻¹).comp
      (OpenPartialHomeomorph.contDiff_univUnitBall.comp R.contDiff)
  · exact R.symm.contDiff.comp_contDiffOn
      (OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.comp
        (contDiff_const_smul π).contDiffOn fun v hv => hball v hv)
  · simp only [smul_inv_smul₀ Real.pi_ne_zero]
    rw [u.left_inv (mem_univ _), R.symm_apply_apply]
  · simp only [R.apply_symm_apply]
    rw [u.right_inv (hball v hv), inv_smul_smul₀ Real.pi_ne_zero]
  · simp only [hR, u, OpenPartialHomeomorph.univUnitBall_apply, norm_turnPolar, sq_abs]
    ext l
    fin_cases l <;>
    · simp [turnPolar_eq_cos_sin, openScale]
      ring

variable {r d η : ℝ}

/-- The push keeps the small disc about the centre. -/
theorem IsPushParameter.norm_pushPoint_lt (h : IsPushParameter r d η)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ < 3 * η) : ‖pushPoint d η v‖ < 3 * η := by
  by_contra! hle
  have e := h.injective (pushPoint_eq_self (d := d) h.scale_pos hle)
  rw [e] at hle
  exact hle.not_gt hv

/-- In a coordinate onto a disc which holds its support, the push is the end of an isotopy of the
plane with compact support, run backwards. -/
theorem IsPushParameter.exists_capTwist (h : IsPushParameter r d η)
    {j i : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hj : ContDiff ℝ ∞ j)
    (hi : ContDiffOn ℝ ∞ i (ball 0 π⁻¹)) (hjb : ∀ w, j w ∈ ball 0 π⁻¹)
    (hij : ∀ w, i (j w) = w) (hji : ∀ v ∈ ball 0 π⁻¹, j (i v) = v) (hη : 3 * η < π⁻¹) :
    ∃ Φ : ℝ → (EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓡 2, 𝓡 2⟯ EuclideanSpace ℝ (Fin 2)),
      ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞
        (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => Φ p.1 p.2) ∧
      ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞
        (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => (Φ p.1).symm p.2) ∧
      (∀ w, Φ 0 w = w) ∧ (∃ C, IsCompact C ∧ ∀ t, ∀ w ∉ C, Φ t w = w) ∧
      ∀ w, j ((Φ 1).symm w) = pushPoint d η (j w) := by
  obtain ⟨T, U, hT, hU, hUT, hTU, hT0, hT1, hfix⟩ := h.exists_isotopy
  have hfixU : ∀ τ q, 3 * η ≤ ‖q‖ → U τ q = q := fun τ q hq => by
    conv_lhs => rw [← hfix τ q hq]
    exact hUT τ q
  have keep : ∀ F G : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      (∀ τ q, G τ (F τ q) = q) → (∀ τ q, 3 * η ≤ ‖q‖ → G τ q = q) →
      ∀ τ, ∀ q ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) π⁻¹, F τ q ∈ ball 0 π⁻¹ :=
    fun F G hGF hG τ q hq => by
      rw [mem_ball_zero_iff] at hq ⊢
      by_contra! hle
      have e := hG τ _ (hη.le.trans hle)
      rw [hGF] at e
      rw [← e] at hle
      exact hle.not_gt hq
  have hTb := keep T U hUT hfixU
  have hUb := keep U T hTU hfix
  have hs : ∀ F : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      ContDiff ℝ ∞ (uncurry F) → (∀ τ, ∀ q ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) π⁻¹,
        F τ q ∈ ball 0 π⁻¹) →
      ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞
        (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => i (F p.1 (j p.2))) := fun F hF hFb => by
    have h' : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => i (F p.1 (j p.2)) :=
      hi.comp_contDiff (hF.comp (contDiff_fst.prodMk (hj.comp contDiff_snd)))
        fun p => hFb _ _ (hjb _)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact h'.contMDiff
  let Φ : ℝ → (EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓡 2, 𝓡 2⟯ EuclideanSpace ℝ (Fin 2)) := fun t =>
    { toFun := fun w => i (U t (j w))
      invFun := fun w => i (T t (j w))
      left_inv := fun w => by beta_reduce; rw [hji _ (hUb t _ (hjb w)), hTU, hij]
      right_inv := fun w => by beta_reduce; rw [hji _ (hTb t _ (hjb w)), hUT, hij]
      contMDiff_toFun := (hs U hU hUb).comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := (hs T hT hTb).comp (contMDiff_const.prodMk contMDiff_id) }
  refine ⟨Φ, hs U hU hUb, hs T hT hTb, fun w => ?_, ⟨i '' closedBall 0 (3 * η), ?_, ?_⟩,
    fun w => ?_⟩
  · show i (U 0 (j w)) = w
    rw [← hij w]
    conv_lhs => rw [hij, ← hT0 (j w), hUT]
  · exact (isCompact_closedBall _ _).image_of_continuousOn
      (hi.continuousOn.mono (closedBall_subset_ball hη))
  · intro t w hw
    show i (U t (j w)) = w
    rw [hfixU t _ ?_, hij]
    by_contra! hlt
    exact hw ⟨j w, mem_closedBall_zero_iff.2 hlt.le, hij w⟩
  · show j (i (T 1 (j w))) = _
    rw [hji _ (hTb 1 _ (hjb w)), hT1]

end Canon.Floer.Heegaard.Slide

end
