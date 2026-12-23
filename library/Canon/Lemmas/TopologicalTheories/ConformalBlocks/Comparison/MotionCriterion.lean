/-
Motions whose frames never point opposite to given directions give isotopic diffeomorphisms.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.PlanarLetters

/-!
# A criterion for isotopic ends of motions

If along a motion of the plane the upward vector at a point never points opposite to a given
continuous direction, its final turning angle is that of the direction.  So two motions are
compared by their tracks alone: tracks which can be joined linearly without meeting, frames
never opposite to one set of directions and equal ends give isotopic diffeomorphisms of the
standard marked sphere.

## Main results

* `FarTopology.ConformalBlocks.PlanarMotion.IsMotion.angle_one_eq`: the final angle.
* `BordismB.MarkedSurface.isotopic_of_tracks`: the criterion.
* `BordismB.MarkedSurface.inv_sq_mem_slitPlane`: the squares of the inverses of numbers with
  positive real part are off the negative axis.
-/

open scoped Manifold ContDiff Topology
open Filter Set
open FarTopology.ConformalBlocks.PlanarMotion

noncomputable section

namespace FarTopology.ConformalBlocks.PlanarMotion

/-- **The final angle of a motion**: if the upward vector at a point never points opposite to the
direction turned by a continuous angle `φ` and ends in that direction, the angle ends at `φ 1`. -/
theorem IsMotion.angle_one_eq {ι : Type*} {x : ι → ℂ} {F : ℝ → ℂ → ℂ} {a : ι → ℝ → ℝ}
    (hF : IsMotion x F a) (k : ι) {φ : ℝ → ℝ} (hφ : Continuous φ) (hφ0 : φ 0 = 0)
    (h : ∀ τ ∈ Icc (0 : ℝ) 1, fderiv ℝ (F τ) (x k) Complex.I * -Complex.I *
      Complex.exp (-((φ τ : ℂ) * Complex.I)) ∈ Complex.slitPlane)
    (h1 : Complex.exp ((a k 1 : ℂ) * Complex.I) = Complex.exp ((φ 1 : ℂ) * Complex.I)) :
    a k 1 = φ 1 := by
  set b : ℝ → ℝ := fun τ => a k τ - φ τ
  have hb : Continuous b := (hF.contDiff_angle k).continuous.sub hφ
  have hb0 : b 0 = 0 := by simp [b, hF.angle_zero k, hφ0]
  -- no stage turns by half a turn against the direction
  have hpi : ∀ τ ∈ Icc (0 : ℝ) 1, Complex.exp ((b τ : ℂ) * Complex.I) ≠ -1 := fun τ hτ he => by
    obtain ⟨-, c, hc, hd⟩ := hF.carries τ k
    have hs := h τ hτ
    rw [hd, Complex.real_smul] at hs
    have e : (c : ℂ) * (Complex.exp ((a k τ : ℂ) * Complex.I) * Complex.I) * -Complex.I *
        Complex.exp (-((φ τ : ℂ) * Complex.I)) =
          (c : ℂ) * Complex.exp ((b τ : ℂ) * Complex.I) := by
      rw [show ((b τ : ℂ) * Complex.I) = (a k τ : ℂ) * Complex.I + -((φ τ : ℂ) * Complex.I) by
        simp only [b, Complex.ofReal_sub]; ring, Complex.exp_add]
      linear_combination -((c : ℂ) * Complex.exp ((a k τ : ℂ) * Complex.I) *
        Complex.exp (-((φ τ : ℂ) * Complex.I))) * Complex.I_sq
    rw [e, he, mul_neg, mul_one, Complex.neg_ofReal_mem_slitPlane] at hs
    linarith
  -- so the difference of the angles stays within half a turn
  have hlt : |b 1| < Real.pi := by
    by_contra hge
    rw [not_lt, le_abs] at hge
    have hπ := Real.pi_pos
    rcases hge with hge | hge
    · obtain ⟨τ, hτ, hτ'⟩ := intermediate_value_Icc zero_le_one hb.continuousOn
        (show Real.pi ∈ Icc (b 0) (b 1) by rw [hb0]; exact ⟨hπ.le, hge⟩)
      exact hpi τ hτ (by rw [hτ', Complex.exp_pi_mul_I])
    · obtain ⟨τ, hτ, hτ'⟩ := intermediate_value_Icc' zero_le_one hb.continuousOn
        (show -Real.pi ∈ Icc (b 1) (b 0) by rw [hb0]; exact ⟨by linarith, by linarith⟩)
      refine hpi τ hτ ?_
      rw [hτ', Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
  have hn' : b 1 = 2 * Real.pi * n := by
    have := congrArg Complex.im hn
    simp at this
    simp only [b]
    linarith
  rw [hn'] at hlt
  obtain rfl : n = 0 := by
    rw [abs_mul, abs_of_pos Real.two_pi_pos] at hlt
    have h2 : |(n : ℝ)| < 1 := by nlinarith [Real.pi_pos, abs_nonneg (n : ℝ)]
    exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
  simp only [b, Int.cast_zero, mul_zero] at hn'
  linarith

end FarTopology.ConformalBlocks.PlanarMotion

namespace BordismB

namespace MarkedSurface

/-- The square of the inverse of a number with positive real part is off the negative axis. -/
theorem inv_sq_mem_slitPlane {w : ℂ} (hw : 0 < w.re) : (w⁻¹) ^ 2 ∈ Complex.slitPlane := by
  have h : 0 < (w⁻¹).re := by
    rw [Complex.inv_re]
    exact div_pos hw (Complex.normSq_pos.2 fun h => by simp [h] at hw)
  rw [Complex.mem_slitPlane_iff, sq, Complex.mul_re, Complex.mul_im]
  by_cases hi : (w⁻¹).im = 0
  · left
    rw [hi]
    nlinarith
  · right
    intro h0
    exact hi (by nlinarith [mul_eq_zero.1 (show (w⁻¹).re * (w⁻¹).im = 0 by linarith)])

variable {m : ℕ}

/-- **Motions compared by their tracks**: a motion and a family whose frames never point
opposite to given directions ending at the angles of the motion, with equal ends and with tracks
which can be joined linearly without meeting, give isotopic diffeomorphisms. -/
theorem isotopic_of_tracks {F F' : ℝ → ℂ → ℂ} {a : Fin m → ℝ → ℝ}
    (hF : IsMotion (markPoint m) F a) (hF' : IsPlaneFamily F') (hF'0 : ∀ z, F' 0 z = z)
    (hend : ∀ k, F' 1 (markPoint m k) = F 1 (markPoint m k))
    {θ : Fin m → ℝ → ℝ} (hθ : ∀ k, Continuous (θ k)) (hθ0 : ∀ k, θ k 0 = 0)
    (hθ1 : ∀ k, a k 1 = θ k 1)
    (hd : ∀ k, ∀ τ ∈ Icc (0 : ℝ) 1, fderiv ℝ (F' τ) (markPoint m k) Complex.I * -Complex.I *
      Complex.exp (-((θ k τ : ℂ) * Complex.I)) ∈ Complex.slitPlane)
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, Function.Injective fun k =>
      (1 - s) • F t (markPoint m k) + s • F' t (markPoint m k))
    {φ φ' : Morphism.MarkedDiffeo (standardSphere (m + 1)) (standardSphere (m + 1))}
    (hφ : Extends φ (F 1)) (hφ' : Extends φ' (F' 1)) : Morphism.Isotopic φ φ' := by
  obtain ⟨a', ha'⟩ := exists_isMotion (markPoint m) hF' hF'0
  obtain ⟨σ, hσ, he⟩ := hφ.exists_perm_angle hF
  obtain ⟨-, -, he'⟩ := hφ'.exists_perm_angle ha'
  refine isotopic_of_homotopic hF ha' σ hσ he (fun k => (hend k).trans (hσ k)) (fun k => ?_)
    (fun k p => (1 - p.1) • F p.2 (markPoint m k) + p.1 • F' p.2 (markPoint m k))
    (fun k => ?_) (fun p hp => hinj p.1 hp.1 p.2 hp.2) (fun k t _ => by simp)
    (fun k t _ => by simp)
    (fun k s _ => by
      simp only [hF.apply_zero, hF'0]
      rw [← add_smul, sub_add_cancel, one_smul])
    (fun k s _ => by
      simp only [hσ, hend]
      rw [← add_smul, sub_add_cancel, one_smul]) hφ hφ'
  · rw [hθ1, ha'.angle_one_eq k (hθ k) (hθ0 k) (hd k) ((he' k).trans (hθ1 k ▸ he k).symm)]
  · have h : ∀ G : ℝ → ℂ → ℂ, IsPlaneFamily G →
        Continuous fun p : ℝ × ℝ => G p.2 (markPoint m k) := fun G hG =>
      hG.contDiff.continuous.comp (continuous_snd.prodMk continuous_const)
    exact ((continuous_const.sub continuous_fst).smul (h F hF.toIsPlaneFamily)).add
      (continuous_fst.smul (h F' hF'))

end MarkedSurface

end BordismB

end
