/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.CoreFraming
import Canon.Lemmas.SkeinStructure.Spanning.HelixClosure
import Canon.Lemmas.SkeinStructure.Spanning.WindingPowerSum
import Canon.Lemmas.SkeinStructure.TorusSkein.Collinear

/-!
# Decorated helices are polynomials in the elements `P_x`

A helix placed along a curve of slope `x₀` on the torus is a polynomial in the elements `P_(j x₀)`
and `P_(-j x₀)`, `j > 0`: turned over, the helix of `-p` turns becomes that of `p` turns, a
positive closed curve, and these are polynomials in the power sums.

## Main results

* `SkeinStructure.Spanning.map_annulusTurn_helixClass_neg_mem_iff`: the helix turned over.
* `SkeinStructure.Spanning.decorate_helixClass_mem_adjoin`: decorated helices are polynomials in
  the elements `P_x`.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace SkeinStructure.Spanning

open Skein Skein.Fibred Homfly Homfly.FramedAnnulus

/-- The helix of `-p` turns, turned over, is the helix of `p` turns with its phase shifted by a
quarter turn: a submodule contains it exactly if it contains the closed curve with positive
crossings. -/
theorem map_annulusTurn_helixClass_neg_mem_iff {R : Type*} [CommRing R] {a z δ : R}
    (S : Submodule R (FramedSkeinAlgebra Skein.annulusOrientation a z δ)) (ha : IsUnit a) {p : ℕ}
    (hp : 0 < p) :
    FramedSkein.map (o := thickenedOrientation Skein.annulusOrientation)
        (o' := thickenedOrientation Skein.annulusOrientation) a z δ
        (contMDiff_annulusTurn.prodMap contMDiff_id)
        (injective_annulusTurn.prodMap Function.injective_id) preserves_annulusTurn
        (helixClass a z δ (-(p : ℤ))) ∈ S ↔
      closure a z δ (List.ofFn fun l : Fin (p - 1) => (l, true)) ∈ S := by
  set θ : ℝ → ℝ → ℝ :=
    fun u s => 2 * Real.pi * s + Real.pi / 2 * (1 + Real.smoothTransition u) with hθdef
  have hθ : ContDiff ℝ ∞ fun q : ℝ × ℝ => θ q.1 q.2 :=
    (contDiff_const.mul contDiff_snd).add (contDiff_const.mul
      (contDiff_const.add (Real.smoothTransition.contDiff.comp contDiff_fst)))
  have hper : ∀ u s, θ u (s + 1) = θ u s + 2 * Real.pi := fun u s => by simp only [hθdef]; ring
  have hC : IsCoreFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) fun u =>
      annulusCurve (fun s => p * s) (fun s => Real.cos (θ u s)) fun s => Real.sin (θ u s) :=
    isCoreFamily_annulusCurve (k := p) (x := fun _ s => (p : ℝ) * s)
      (y := fun u s => Real.cos (θ u s)) (h := fun u s => Real.sin (θ u s))
      (contDiff_const.mul contDiff_snd) (Real.contDiff_cos.comp hθ) (Real.contDiff_sin.comp hθ)
      (fun _ s => by push_cast; ring) (fun u s => by simp [hper, Real.cos_add_two_pi])
      (fun u s => by simp [hper, Real.sin_add_two_pi]) (fun u _ s _ _ => by simp [hp.ne'])
      fun u _ s s' hy hh _ => by
        obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hy hh)
        simp only [hθdef] at hm
        exact ⟨-m, mul_left_cancel₀ Real.two_pi_pos.ne' (by push_cast; linear_combination -hm)⟩
  obtain ⟨b, hb, hbc⟩ := IsCoreSystem.exists_isBandFamily (by simp) (hC.2 0 ⟨le_rfl, zero_le_one⟩)
  rw [helixClass, FramedSkein.map_mk,
    ← mk_mem_iff_closure_of_helix S ha hp hb fun i s => by
      simp [hbc, annulusCurve, hθdef, Real.smoothTransition.zero, Real.cos_add_pi_div_two,
        Real.sin_add_pi_div_two, mul_assoc]]
  have hmap : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      fun i q => Prod.map annulusTurn id (helixBand (-(p : ℤ)) i q) :=
    (isBandFamily_helixBand _).comp_of_preserves (contMDiff_annulusTurn.prodMap contMDiff_id)
      (injective_annulusTurn.prodMap Function.injective_id) preserves_annulusTurn
  refine (mk_mem_iff_of_isCoreFamily S (by simp) ha hC hb hmap hbc fun i s => ?_).symm
  simp [helixBand_core, annulusCurve, annulusTurn, helixSign, hθdef, Real.smoothTransition.one,
    ← Circle.exp_neg, show Real.pi / 2 * (1 + 1) = Real.pi by ring]

variable {K : Type*} [Field K] [CharZero K] (v s : Kˣ) {z : K}
  (τ : ∀ n, SkeinAlgebra K ((1⁻¹ : Kˣ) : K) z n →ₗ[K] AnnulusAlgebra v s)
  (hτ : ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
    τ n (SkeinAlgebra.ofBraid _ _ (Braid.BraidGroup.mk n (FreeGroup.mk w))) = closure _ _ _ w)
  (htr : ∀ (n : ℕ) (α β : Braid.BraidGroup n),
    τ n (SkeinAlgebra.ofBraid _ _ (α * β)) = τ n (SkeinAlgebra.ofBraid _ _ (β * α)))
  (hblock : ∀ (p m : ℕ) (hp : p ≤ m) (β : Braid.BraidGroup p),
    τ (m + 1) (SkeinAlgebra.ofBraid _ _ (SkeinAlgebra.castBraid (hp.trans (Nat.le_succ m)) β *
      SkeinAlgebra.cycleBraid m p)) =
        τ p (SkeinAlgebra.ofBraid _ _ β) * windingClosure v s ((m - p : ℕ) + 1 : ℕ))
  (hs : ∀ n : ℤ, s ^ n = 1 → n = 0)

include hτ htr hblock hs in
/-- A helix along any curve of the torus is a polynomial in the elements `P_x`. -/
theorem decorate_helixClass_mem_adjoin (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (k : ℤ) :
    TorusAlgebra.decorate _ _ _ γ (helixClass _ _ _ k) ∈
      Algebra.adjoin K {P : TorusAlgebra v s | ∃ x, TorusAlgebra.IsSlopePowerSum v s x P} := by
  set B := Algebra.adjoin K {P : TorusAlgebra v s | ∃ x, TorusAlgebra.IsSlopePowerSum v s x P}
  have ha : IsUnit ((v⁻¹ : Kˣ) : K) := Units.isUnit _
  have hA : ∀ (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) {p : ℕ}, 0 < p →
      closure _ _ _ (List.ofFn fun l : Fin (p - 1) => (l, true)) ∈
        B.comap (decorateAlgHom _ _ _ g) := fun g p hp => by
    have h := windingClosure_mem_adjoin_powerSum v s τ hτ htr hblock hs hp
    rw [windingClosure, if_pos (Int.natCast_nonneg p)] at h
    refine (Algebra.adjoin_le ?_ : _ ≤ B.comap (decorateAlgHom _ _ _ g)) h
    rintro _ ⟨⟨j, hj⟩, rfl⟩
    exact Algebra.subset_adjoin ⟨_, isSlopePowerSum_decorate v s g hj rfl
      fun i hi _ => pow_two_mul_ne_one (fun n hn h => hn (hs n h)) i hi⟩
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · obtain ⟨p, rfl⟩ : ∃ p : ℕ, k = -(p : ℤ) := ⟨k.natAbs, by omega⟩
    obtain ⟨g, hg⟩ : ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℤ, ∀ i j, γ i j = -g i j :=
      ⟨⟨-(γ : Matrix (Fin 2) (Fin 2) ℤ), by simp [Matrix.det_neg]⟩, fun i j => by simp⟩
    rw [decorate_neg _ _ _ g γ (hg 0 0) (hg 1 0)]
    exact (map_annulusTurn_helixClass_neg_mem_iff
      (Subalgebra.toSubmodule (B.comap (decorateAlgHom _ _ _ g))) ha (by omega)).2
      (hA g (by omega))
  · have h := helixClass_zero_mem_span (↑v⁻¹ : K) ((s : K) - ↑s⁻¹)
      (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹)) ha
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h
    rw [← hc, map_smul, decorate_empty]
    exact Subalgebra.smul_mem _ (one_mem _) _
  · obtain ⟨p, rfl⟩ : ∃ p : ℕ, k = (p : ℤ) := ⟨k.natAbs, by omega⟩
    exact (helixClass_mem_iff_closure
      (Subalgebra.toSubmodule (B.comap (decorateAlgHom _ _ _ γ))) ha (by omega)).2
      (hA γ (by omega))

end SkeinStructure.Spanning
