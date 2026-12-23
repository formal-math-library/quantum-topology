/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.CoreFraming
import Canon.Lemmas.SkeinStructure.Spanning.Helix
import Canon.Lemmas.SkeinStructure.Spanning.HelixKnot

/-!
# Helices as closures of braids

The helix with `p > 0` turns around the core lies in a submodule exactly if the closure of the
product of all Artin generators on `p` strands does; the helix with `- p` turns exactly if the
reversed closure does.

## Main results

* `SkeinStructure.Spanning.helixClass_mem_iff_closure`,
  `SkeinStructure.Spanning.helixClass_neg_mem_iff_closureReversed`.
-/

open Set Function Real
open scoped Manifold ContDiff

noncomputable section

namespace SkeinStructure.Spanning

open Skein Skein.Fibred Homfly

variable {R : Type*} [CommRing R] {a z δ : R}
  (S : Submodule R (FramedSkeinAlgebra annulusOrientation a z δ))

/-- The helix can be turned by a quarter about its core. -/
theorem exists_isBandFamily_quarterTurn (ha : IsUnit a) (k : ℤ) :
    ∃ (b : Fin 1 → ℝ × ℝ → (Circle × ℝ) × ℝ)
      (hb : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b),
      (∀ i s, b i (s, 0) = annulusCurve (fun s => k * s)
        (fun s => -(helixSign k * sin (2 * π * s))) (fun s => cos (2 * π * s)) i s) ∧
      (helixClass a z δ k ∈ S ↔ FramedSkein.mk _ a z δ b hb ∈ S) := by
  have hσ := helixSign_mul_self k
  set σ := helixSign k with hσdef
  have hσ0 : σ ≠ 0 := fun h0 => by simp [h0] at hσ
  have hE : Module.finrank ℝ ((EuclideanSpace ℝ (Fin 1) × ℝ) × ℝ) = 3 := by simp
  have hC : IsCoreFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) fun u => annulusCurve
      (fun s => k * s) (fun s => cos (2 * π * s + σ * (u * (π / 2))))
      (fun s => σ * sin (2 * π * s + σ * (u * (π / 2)))) := by
    refine isCoreFamily_annulusCurve (k := k) (by fun_prop) (by fun_prop) (by fun_prop)
      (fun u s => by ring) (fun u s => ?_) (fun u s => ?_)
      (fun u _ s hy hh => ?_) (fun u _ s s' hy hh _ => ?_)
    · rw [show 2 * π * (s + 1) + σ * (u * (π / 2)) = 2 * π * s + σ * (u * (π / 2)) + 2 * π by ring,
        cos_add_two_pi]
    · rw [show 2 * π * (s + 1) + σ * (u * (π / 2)) = 2 * π * s + σ * (u * (π / 2)) + 2 * π by ring,
        sin_add_two_pi]
    · have hθ : HasDerivAt (fun r => 2 * π * r + σ * (u * (π / 2))) (2 * π * 1) s :=
        ((hasDerivAt_id s).const_mul (2 * π)).add_const _
      rw [hθ.cos.deriv] at hy
      rw [(hθ.sin.const_mul _).deriv] at hh
      simp [hσ0, pi_ne_zero] at hy hh
      have h3 := sin_sq_add_cos_sq (2 * π * s + σ * (u * (π / 2)))
      rw [hy, hh] at h3
      norm_num at h3
    · obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
        (Real.Angle.cos_sin_inj hy.symm (mul_left_cancel₀ hσ0 hh).symm)
      exact ⟨m, by nlinarith [pi_pos]⟩
  obtain ⟨b, hb, hbc⟩ := IsCoreSystem.exists_isBandFamily (by simp) (hC.2 1 ⟨zero_le_one, le_rfl⟩)
  have hcore : ∀ i s, b i (s, 0) = annulusCurve (fun s => k * s)
      (fun s => -(σ * sin (2 * π * s))) (fun s => cos (2 * π * s)) i s := fun i s => by
    rw [hbc]
    rcases (mul_self_eq_one_iff.1 hσ) with h | h <;>
      simp [annulusCurve, h, cos_add_pi_div_two, sin_add_pi_div_two, ← sub_eq_add_neg,
        cos_sub_pi_div_two, sin_sub_pi_div_two]
  refine ⟨b, hb, hcore, mk_mem_iff_of_isCoreFamily S hE ha hC (isBandFamily_helixBand k) hb
    (fun i s => ?_) hbc⟩
  rw [helixBand_core]
  simp [annulusCurve, hσdef]

/-- The helix with `p > 0` turns and the closure of the product of all generators. -/
theorem helixClass_mem_iff_closure (ha : IsUnit a) {p : ℕ} (hp : 0 < p) :
    helixClass a z δ p ∈ S ↔
      FramedAnnulus.closure a z δ (List.ofFn fun l : Fin (p - 1) => (l, true)) ∈ S := by
  obtain ⟨b, hb, hcore, hiff⟩ := exists_isBandFamily_quarterTurn S ha p
  rw [hiff, mk_mem_iff_closure_of_helix S ha hp hb fun i s => ?_]
  rw [hcore]
  simp [annulusCurve, helixSign, hp, mul_assoc]

/-- The helix with `- p < 0` turns and the reversed closure of the product of all generators. -/
theorem helixClass_neg_mem_iff_closureReversed (ha : IsUnit a) {p : ℕ} (hp : 0 < p) :
    helixClass a z δ (-p) ∈ S ↔
      FramedAnnulus.closureReversed a z δ (List.ofFn fun l : Fin (p - 1) => (l, true)) ∈ S := by
  obtain ⟨b, hb, hcore, hiff⟩ := exists_isBandFamily_quarterTurn S ha (-p)
  rw [hiff, mk_mem_iff_closureReversed_of_helix S ha hp hb fun i s => ?_]
  rw [hcore]
  rw [helixSign, if_neg (show ¬(0 : ℤ) < -p by omega)]
  simp [annulusCurve, mul_assoc]

end SkeinStructure.Spanning
