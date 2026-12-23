/-
Formal solutions near closed orbits joined to fields off the orbits.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.FormalSolution
import Canon.Lemmas.SeibergWitten.VortexLine.LinearEstimate
import Canon.Lemmas.SeibergWitten.VortexLine.SmallFamily
import Canon.Lemmas.SeibergWitten.VortexLine.TubeGradient

/-!
# Formal solutions near orbits and fields off the orbits

We cut off the terms of a formal solution near a closed orbit and join them to a field that decays
away from the orbit. In lengths `ρ⁻¹` this gives families of fields that are small for large `ρ`.

## Main definitions

* `SeibergWitten.VortexLine.LinearTube.gluedSeries`: the joined fields.
* `SeibergWitten.VortexLine.LinearTube.nearField`: the vortex with the terms of a formal solution.

## Main results

* `SeibergWitten.VortexLine.LinearTube.isSmallFamily_gluedSeries`: the joined fields are small.
* `SeibergWitten.VortexLine.LinearTube.smul_add_smul_nearField`: the value of a changed field.
-/

open Complex FurtherProofs.MonopoleKnot SeibergWitten.PlaneVortex
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.VortexLine

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} (T : LinearTube e) {κ ρ : ℝ} {q α : ℂ → ℂ}
  {f g : ℝ × ℂ → EuclideanSpace ℂ (Fin 2)} {x y : ℕ → ℝ → ℂ → EuclideanSpace ℂ (Fin 2)} {n : ℕ}
  {p : ℝ × ℂ}

/-- The field `ρ⁻¹ ^ i f` off the orbit and the terms `x k` of order less than `n` of a series near
the orbit, in lengths `ρ⁻¹`. -/
def LinearTube.gluedSeries (i : ℕ) (f : ℝ × ℂ → EuclideanSpace ℂ (Fin 2))
    (x : ℕ → ℝ → ℂ → EuclideanSpace ℂ (Fin 2)) (n : ℕ) (ρ : ℝ) (p : ℝ × ℂ) :
    EuclideanSpace ℂ (Fin 2) :=
  (1 - T.scaledCutoff ρ p) • ρ⁻¹ ^ i • f p +
    T.scaledCutoff ρ p • ∑ k ∈ Finset.range n, ρ⁻¹ ^ k • x k p.1 p.2

theorem LinearTube.gluedSeries_eq (i : ℕ) (hρ : 0 < ρ) (hp : ‖p.2‖ ≤ ρ * (T.radius / 3)) :
    T.gluedSeries i f x n ρ p = ∑ k ∈ Finset.range n, ρ⁻¹ ^ k • x k p.1 p.2 := by
  rw [gluedSeries, T.scaledCutoff_eq_one hρ hp, sub_self, zero_smul, one_smul, zero_add]

theorem LinearTube.isSmallFamily_gluedSeries (i : ℕ) (hf : HasDecay f)
    (hx : ∀ k, IsDecaying (x k)) (hx0 : x 0 = 0) (n : ℕ) :
    IsSmallFamily (T.gluedSeries i f x n) := by
  obtain ⟨M, hM1, hM⟩ := T.exists_scaledCutoff_le
  refine IsSmallFamily.add ?_ (IsSmallFamily.smul (.sum _ fun k _ => ?_) T.contDiff_scaledCutoff hM)
  · simp only [smul_comm (1 - T.scaledCutoff _ _) (_ ^ i)]
    refine (T.isSmallFamily_far hf).smul (M := 1) (fun ρ => contDiff_const) fun ρ hρ p => ?_
    rw [fderiv_const_apply, norm_zero, abs_of_nonneg (by positivity)]
    exact ⟨pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hρ), zero_le_one⟩
  · rcases eq_or_ne k 0 with rfl | hk
    · simp only [hx0, Pi.zero_apply, smul_zero]
      exact IsSmallFamily.zero
    · exact isSmallFamily_pow (isDecaying_iff.1 (hx k)) hk

variable (κ q α x y) in
/-- The vortex along the orbit with the terms of order less than `n` of a formal solution. -/
def LinearTube.nearField (n : ℕ) (ρ : ℝ) (p : ℝ × ℂ) : SpinorPair :=
  vortexSection κ q α ρ (T.rotation p.1) (T.shear p.1) p.2 + (ρ * √(2 * κ)) •
    pairValue (∑ k ∈ Finset.range n, ρ⁻¹ ^ k • x k p.1 (ρ * p.2))
      (∑ k ∈ Finset.range n, ρ⁻¹ ^ k • y k p.1 (ρ * p.2))

variable {T} in
theorem LinearTube.nearField_add (h : IsFormalSolution κ q α T.period T.rotation T.shear x y)
    (n : ℕ) (ρ t : ℝ) (z : ℂ) :
    T.nearField κ q α x y n ρ (t + T.period, z) = T.nearField κ q α x y n ρ (t, z) := by
  simp only [nearField, T.rotation_add, T.shear_add, (h.periodic _ _).1, (h.periodic _ _).2]

theorem LinearTube.contDiff_nearField (h : IsVortex κ q α) (hx : ∀ k, IsDecaying (x k))
    (hy : ∀ k, IsDecaying (y k)) (n : ℕ) (ρ : ℝ) :
    ContDiff ℝ ∞ (T.nearField κ q α x y n ρ) := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℂ => (ρ * p.2 : ℂ) := contDiff_const.mul contDiff_snd
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℂ => (p.1, (ρ * p.2 : ℂ)) := contDiff_fst.prodMk h1
  have hq : ContDiff ℝ ∞ fun p : ℝ × ℂ => (ρ * q (ρ * p.2) : ℂ) :=
    contDiff_const.mul (h.contDiff_connection.comp h1)
  have h3 : ContDiff ℝ ∞ (lineConnection T ρ q) :=
    (reCLM.contDiff.comp ((conjCLE.contDiff.comp hq).mul (T.contDiff_field 0).snd)).add
      ((T.contDiff_rotation.comp contDiff_fst).div_const 2)
  have hs {x : ℕ → ℝ → ℂ → EuclideanSpace ℂ (Fin 2)} (hx : ∀ k, IsDecaying (x k)) :
      ContDiff ℝ ∞ fun p : ℝ × ℂ => ∑ k ∈ Finset.range n, ρ⁻¹ ^ k • x k p.1 (ρ * p.2) :=
    ContDiff.sum fun k _ => (contDiff_const_smul (ρ⁻¹ ^ k)).comp ((hx k).1.comp h2)
  exact (pairEquiv.contDiff.comp ((contDiff_pair_family hq (contDiff_const.mul
    (h.contDiff_section.comp h1))).prodMk (contDiff_pair_family
      (contDiff_const.mul (ofRealCLM.contDiff.comp h3)) contDiff_const))).add
        ((contDiff_const_smul (ρ * √(2 * κ))).comp
          (pairEquiv.contDiff.comp ((hs hx).prodMk (hs hy))))

/-- The value of a changed field in the letters of the tube. -/
theorem LinearTube.smul_add_smul_nearField (hρ : 0 < ρ) (hr : 3 ≤ ρ * T.radius) {V : SpinorPair}
    (hV : 1 ≤ ρ * ‖p.2‖ → V = vortexSection κ q α ρ (T.rotation p.1) (T.shear p.1) p.2 +
      (ρ * √(2 * κ)) • pairValue (f (p.1, ρ * p.2)) (ρ⁻¹ • g (p.1, ρ * p.2))) :
    (1 - T.cutoff p.2) • V + T.cutoff p.2 • T.nearField κ q α x y n ρ p =
      vortexSection κ q α ρ (T.rotation p.1) (T.shear p.1) p.2 + (ρ * √(2 * κ)) •
        pairValue (T.gluedSeries 0 f x n ρ (p.1, ρ * p.2))
          (T.gluedSeries 1 g y n ρ (p.1, ρ * p.2)) := by
  have hc : T.scaledCutoff ρ (p.1, ρ * p.2) = T.cutoff p.2 := by
    rw [scaledCutoff, inv_mul_cancel_left₀ (ofReal_ne_zero.2 hρ.ne')]
  have h1 : pairValue (T.gluedSeries 0 f x n ρ (p.1, ρ * p.2))
      (T.gluedSeries 1 g y n ρ (p.1, ρ * p.2)) =
      (1 - T.cutoff p.2) • pairValue (f (p.1, ρ * p.2)) (ρ⁻¹ • g (p.1, ρ * p.2)) +
        T.cutoff p.2 • pairValue (∑ k ∈ Finset.range n, ρ⁻¹ ^ k • x k p.1 (ρ * p.2))
          (∑ k ∈ Finset.range n, ρ⁻¹ ^ k • y k p.1 (ρ * p.2)) := by
    rw [gluedSeries, gluedSeries, hc, pow_zero, one_smul, pow_one, ← pairEquiv_apply (_, _),
      ← pairEquiv_apply (_, _), ← pairEquiv_apply (_, _), ← map_smul, ← map_smul, ← map_add]
    rfl
  rw [nearField, h1]
  generalize pairValue (∑ k ∈ Finset.range n, ρ⁻¹ ^ k • x k p.1 (ρ * p.2))
    (∑ k ∈ Finset.range n, ρ⁻¹ ^ k • y k p.1 (ρ * p.2)) = P
  rcases le_or_gt 1 (ρ * ‖p.2‖) with h | h
  · rw [hV h]
    module
  · have h2 : T.cutoff p.2 = 1 := by
      refine T.cutoff_eq_one ?_
      have h3 : ρ * ‖p.2‖ ≤ ρ * (T.radius / 3) := by linarith
      exact le_of_mul_le_mul_left h3 hρ
    rw [h2]
    simp

end SeibergWitten.VortexLine
