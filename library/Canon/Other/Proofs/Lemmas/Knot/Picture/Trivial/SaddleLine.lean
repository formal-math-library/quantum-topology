import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.CriticalSheet
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The line between the branches of a saddle

Let a linear form of the plane take the first coordinate on the projected differential of Morse
coordinates. Near the point its change has the sign of the first coordinate both on the small
hyperbolas with real first axis and, for small values of the squares, at the rim of a disc.

## Main results

* `LinkCobordism.MorseData.exists_linearForm`: such a form, if the projection keeps the tangent
  plane;
* `LinkCobordism.MorseData.exists_saddleLine`: the signs.
-/

noncomputable section

open Set Filter Topology Function

namespace Canon.LinkCobordism.MorseData

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {p : SpaceTime} (D : T.MorseData p)

/-- Where the projection keeps the tangent plane some form takes the first coordinate on it. -/
theorem exists_linearForm
    (hv : ∀ u, (fderiv ℝ D.map 0 u 0, fderiv ℝ D.map 0 u 1) = (0 : ℝ × ℝ) → u = 0) :
    ∃ ψ : ℝ × ℝ →L[ℝ] ℝ, ∀ u, ψ (fderiv ℝ D.map 0 u 0, fderiv ℝ D.map 0 u 1) = u.1 := by
  set P : ℝ × ℝ →L[ℝ] ℝ × ℝ := ((EuclideanSpace.proj (0 : Fin 3)).prod
    (EuclideanSpace.proj (1 : Fin 3))).comp (fderiv ℝ D.map 0)
  let e := LinearEquiv.ofInjectiveEndo P.toLinearMap ((injective_iff_map_eq_zero _).2 hv)
  refine ⟨LinearMap.toContinuousLinearMap ((LinearMap.fst ℝ ℝ ℝ).comp e.symm.toLinearMap),
    fun u => ?_⟩
  show (e.symm (e u)).1 = u.1
  rw [e.symm_apply_apply]

/-- The sign of a form that takes the first coordinate, along small hyperbolas and at the rim. -/
theorem exists_saddleLine {ψ : ℝ × ℝ →L[ℝ] ℝ}
    (hψ : ∀ u, ψ (fderiv ℝ D.map 0 u 0, fderiv ℝ D.map 0 u 1) = u.1) :
    ∃ W ∈ 𝓝 (0 : ℝ × ℝ), ∀ r : ℝ, 0 < r → ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ w ∈ W,
      (|w.1 ^ 2 - w.2 ^ 2| ≤ θ ∧ distSq (shadowPoint p) (D.map w) = r ^ 2 ∨
        w.1 ^ 2 - w.2 ^ 2 = θ) →
      0 < w.1 * (ψ (D.map w 0, D.map w 1) - ψ (shadowPoint p)) := by
  set P : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.proj (0 : Fin 3)).prod (EuclideanSpace.proj (1 : Fin 3))
  set L := P.comp (fderiv ℝ D.map 0)
  have hd : HasFDerivAt (fun w => P (D.map w)) L 0 :=
    P.hasFDerivAt.comp 0 (D.smooth.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have hx : P (D.map 0) = shadowPoint p := by rw [D.map_apply_zero]; rfl
  have hc : (0 : ℝ) < (4 * (‖ψ‖ + 1))⁻¹ := by positivity
  refine ⟨{w | ‖P (D.map w) - P (D.map 0) - L w‖ ≤ (4 * (‖ψ‖ + 1))⁻¹ * ‖w‖},
    (hasFDerivAt_iff_isLittleO_nhds_zero.1 hd).def hc |>.mono fun w hw => by simpa using hw,
    fun r hr => ?_⟩
  have hC : 0 < ‖L‖ + 1 := by positivity
  filter_upwards [Ioo_mem_nhdsGT (show 0 < 3 / 8 * (r / (‖L‖ + 1)) ^ 2 by positivity)]
    with θ hθ w hw hcase
  replace hw : ‖P (D.map w) - P (D.map 0) - L w‖ ≤ (4 * (‖ψ‖ + 1))⁻¹ * ‖w‖ := hw
  have hnorm : ‖w‖ = max |w.1| |w.2| := by simp [Prod.norm_def, Real.norm_eq_abs]
  -- in the cone about the first axis
  have hcone : |w.2| ≤ 2 * |w.1| ∧ w.1 ≠ 0 := by
    have h₁ := sq_abs w.1
    have h₂ := sq_abs w.2
    rcases hcase with ⟨hq, hr'⟩ | hq
    · have hbig : r ^ 2 ≤ 2 * ((‖L‖ + 1) * ‖w‖) ^ 2 := by
        have hle : ‖P (D.map w) - P (D.map 0)‖ ≤ (‖L‖ + 1) * ‖w‖ := by
          have h1 := norm_le_norm_add_norm_sub' (P (D.map w) - P (D.map 0)) (L w)
          have h2 : (4 * (‖ψ‖ + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [norm_nonneg ψ])
          nlinarith [L.le_opNorm w, norm_nonneg w]
        rw [hx] at hle
        rw [← hr', distSq]
        have h0 := (norm_fst_le _).trans hle
        have h1 := (norm_snd_le _).trans hle
        simp only [show P (D.map w) = (D.map w 0, D.map w 1) from rfl, Prod.fst_sub, Prod.snd_sub,
          Real.norm_eq_abs] at h0 h1
        nlinarith [sq_le_sq' (abs_le.1 h0).1 (abs_le.1 h0).2,
          sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2]
      have hfrac : r ^ 2 = (r / (‖L‖ + 1)) ^ 2 * (‖L‖ + 1) ^ 2 := by field_simp
      have hw2 : (r / (‖L‖ + 1)) ^ 2 ≤ 2 * ‖w‖ ^ 2 :=
        le_of_mul_le_mul_right (by linarith [hfrac, hbig, mul_pow (‖L‖ + 1) ‖w‖ 2]) (pow_pos hC 2)
      have hq' := abs_le.1 hq
      constructor
      · by_contra hcon
        have hmax : ‖w‖ = |w.2| := hnorm.trans (max_eq_right (by linarith [abs_nonneg w.1]))
        rw [hmax] at hw2
        nlinarith [hθ.2, abs_nonneg w.1]
      · intro h0
        have hmax : ‖w‖ = |w.2| := hnorm.trans (max_eq_right (by rw [h0]; simp))
        rw [hmax] at hw2
        rw [h0] at hq'
        nlinarith [hθ.2]
    · refine ⟨?_, fun h0 => ?_⟩
      · nlinarith [hθ.1, abs_nonneg w.1, abs_nonneg w.2]
      · rw [h0] at hq
        nlinarith [hθ.1, sq_nonneg w.2]
  have herr : |ψ (D.map w 0, D.map w 1) - ψ (shadowPoint p) - w.1| < |w.1| := by
    have h := (ψ.le_opNorm _).trans (mul_le_mul_of_nonneg_left hw (norm_nonneg ψ))
    rw [map_sub, map_sub, hx, show ψ (L w) = w.1 from hψ w, Real.norm_eq_abs] at h
    refine lt_of_le_of_lt h ?_
    have hw' : ‖w‖ ≤ 2 * |w.1| := hnorm ▸ max_le (by linarith [abs_nonneg w.1]) hcone.1
    have hpos : 0 < |w.1| := abs_pos.2 hcone.2
    have hk : ‖ψ‖ * (4 * (‖ψ‖ + 1))⁻¹ ≤ 1 / 4 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      linarith [norm_nonneg ψ]
    calc ‖ψ‖ * ((4 * (‖ψ‖ + 1))⁻¹ * ‖w‖) = ‖ψ‖ * (4 * (‖ψ‖ + 1))⁻¹ * ‖w‖ := by ring
      _ ≤ 1 / 4 * (2 * |w.1|) := mul_le_mul hk hw' (norm_nonneg _) (by norm_num)
      _ < _ := by linarith
  rcases lt_or_gt_of_ne hcone.2 with h | h
  · rw [abs_of_neg h] at herr
    exact mul_pos_of_neg_of_neg h (by linarith [(abs_lt.1 herr).2])
  · rw [abs_of_pos h] at herr
    exact mul_pos h (by linarith [(abs_lt.1 herr).1])

end Canon.LinkCobordism.MorseData

end
