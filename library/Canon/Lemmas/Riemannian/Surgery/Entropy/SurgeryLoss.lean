/-
The loss of entropy at one surgery of a bubbling-off solution.
-/
import Canon.Lemmas.Riemannian.Surgery.Entropy.History
import Canon.Lemmas.Riemannian.Surgery.Entropy.Horn

/-!
# The loss at a surgery, from coordinates along the horns

Let the metric after a surgery have a coordinate `s` that climbs the horns from the curvature
`R₀` to at least `h⁻² / Λ` and is at most `2N + 1` only on what was there before, and let the
entropy beyond the level `2j` be at least `τ R₀ ρ^j / 2 - C`. Then at every scale `τ ∈ (0, b]`
the surgery lowers a bound `ν ≤ -C - 8` of the entropy by at most `(b R₀ + 2) Λ⁴ R₀⁴ h⁸`. As
there are at most `1 + 326 T Θ` surgeries before a horizon `T` and `Θ` is a fixed multiple of
`h⁻²`, the total loss tends to `0` with `h`.

* `Riemannian.Surgery.entropyGe_of_isSurgery`: the bound.
-/

open scoped Manifold ContDiff
open Bundle Set MeasureTheory

noncomputable section

namespace Riemannian.Surgery

universe u

open Coord (Space)

/-- **The loss of entropy at a surgery.** -/
theorem entropyGe_of_isSurgery {P : SurgeryParams} {A B : Stage.{u}}
    {old : OpenPartialHomeomorph B.space.carrier A.space.carrier} (hsurg : IsSurgery P A B old)
    (hh : 0 < P.h) {C Λ ρ R₀ b ν τ : ℝ} (hρ : 1 ≤ ρ) (hρ3 : ρ ^ 3 ≤ 2)
    (hR₀ : 0 ≤ R₀) (hτ : τ ∈ Ioc 0 b) (hν : ν ≤ -C - 8)
    {N : ℕ} {s : B.space.carrier → ℝ} (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s)
    (hsub : {x | s x ≤ 2 * N + 1} ⊆ old.source) (htop : (P.h ^ 2)⁻¹ ≤ Λ * (R₀ * ρ ^ N))
    (hgrad : ∀ j ≤ N, ∀ x, 2 * (j : ℝ) < s x → s x < 2 * j + 1 →
      32 * angleSpeed * Global.gradInner (B.metric B.start) s s x ≤ R₀ * ρ ^ j)
    (hin : ∀ [MeasurableSpace B.space.carrier] [BorelSpace B.space.carrier], ∀ j ≤ N,
      ∀ v : B.space.carrier → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ v →
        (∀ x, s x ≤ 2 * (j : ℝ) → v x = 0) →
        (τ * R₀ * ρ ^ j / 2 - C) *
            (∫ x, v x ^ 2 ∂(Riemannian.volumeMeasure (B.metric B.start))) +
          Real.negMulLog (∫ x, v x ^ 2 ∂(Riemannian.volumeMeasure (B.metric B.start))) ≤
            Global.entropySq (B.metric B.start) τ v)
    (hA : A.EntropyGe A.finish τ ν) :
    B.EntropyGe B.start τ (ν - (b * R₀ + 2) * Λ ^ 4 * R₀ ^ 4 * P.h ^ 8) := by
  intro w hw hpos _ _ hone
  let _ : MeasurableSpace A.space.carrier := borel _
  have : BorelSpace A.space.carrier := ⟨rfl⟩
  have hb0 : 0 ≤ b * R₀ + 2 :=
    add_nonneg (mul_nonneg (hτ.1.le.trans hτ.2) hR₀) zero_le_two
  refine le_trans ?_ (le_entropy_of_horn (B.metric B.start) (A.metric A.finish) hτ.1.le hν hρ hρ3
    hR₀ hs hsurg.contMDiffOn_old hsurg.contMDiffOn_old_symm hsurg.isometry hsub
    (fun u hu hu0 hu1 => hA u hu hu0 hu1) hgrad hin hw hpos hone)
  refine sub_le_sub_left ?_ ν
  have hρN : 0 < ρ ^ N := pow_pos (one_pos.trans_le hρ) N
  have h1 : 1 ≤ P.h ^ 2 * (Λ * (R₀ * ρ ^ N)) := by
    rw [mul_comm]
    exact (inv_le_iff_one_le_mul₀ (pow_pos hh 2)).1 htop
  rw [mul_comm 4 N, pow_mul, div_le_iff₀ (pow_pos hρN 4)]
  calc τ * R₀ + 2 ≤ (b * R₀ + 2) * 1 ^ 4 := by
        rw [one_pow, mul_one]
        linarith [mul_le_mul_of_nonneg_right hτ.2 hR₀]
    _ ≤ (b * R₀ + 2) * (P.h ^ 2 * (Λ * (R₀ * ρ ^ N))) ^ 4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one h1 4) hb0
    _ = _ := by ring

end Riemannian.Surgery
