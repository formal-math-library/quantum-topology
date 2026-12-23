/-
The spectral curves of torus knots exist.
-/
import Canon.Homfly.TorusKnotSpectralCurve
import Canon.Lemmas.Homfly.TorusKnot.Invariants
import Canon.Lemmas.FurtherNotions.TopologicalRecursion.Meromorphic

/-!
# The spectral curve of a torus knot

## Main results

* `Homfly.TorusKnot.exists_genusZeroCurve`: the curve exists for generic `λ`.
* `Homfly.TorusKnot.mem_ramification`: its ramification points.
-/

noncomputable section

namespace Homfly.TorusKnot

open Filter TopologicalRecursion FurtherNotions.TopologicalRecursion
open scoped Topology

variable {P Q : ℕ} {γ δ : ℤ} {l : ℂˣ}

/-- At a ramification point `dy` is not zero, the determinant of the exponents not being zero. -/
theorem spectralDy_ne_zero {c d : ℤ} (hdet : (P : ℤ) * d + Q * c ≠ 0) {a : ℂ} (h0 : a ≠ 0)
    (h1 : a ≠ 1) (h2 : (l : ℂ) ^ 2 * a ≠ 1) (h3 : spectralDx P Q l a = 0) :
    spectralDy c d l a ≠ 0 := fun h => by
  rw [spectralDy_eq h0 h1 h2] at h
  rw [spectralDx_eq h0 h1 h2] at h3
  have hdet' : (P : ℂ) * d + Q * c ≠ 0 := by exact_mod_cast hdet
  apply hdet'
  have : ((P : ℂ) * d + Q * c) / a = 0 := by linear_combination (d : ℂ) * h3 + (Q : ℂ) * h
  exact (div_eq_zero_iff.1 this).resolve_right h0

/-- The differential of `log Y`, with the sign of the second exponent changed. -/
theorem logDeriv_spectralY (γ δ : ℤ) (l : ℂˣ) :
    logDeriv (spectralY γ δ l) = spectralDy γ (-δ) l := by
  funext s
  have h : spectralY γ δ l = fun t => (l : ℂ) ^ γ * (t ^ γ * (conifoldV l t)⁻¹ ^ (-δ)) := by
    funext t
    rw [spectralY, inv_zpow', neg_neg, mul_zpow, mul_assoc]
  rw [spectralDy, h, logDeriv_const_mul s _ (zpow_ne_zero γ l.ne_zero)]

/-- **Existence** of the spectral curve with the functions `X` and `Y` for generic `λ`. -/
theorem exists_genusZeroCurve (hP : 0 < P) (hQ : 0 < Q) (hl : (l : ℂ) ^ 2 ≠ 1)
    (hD : ((Q : ℂ) * (1 - (l : ℂ) ^ 2) - P * (1 + (l : ℂ) ^ 2)) ^ 2 -
      4 * (l : ℂ) ^ 2 * (P : ℂ) ^ 2 ≠ 0) (hdet : (P : ℤ) * -δ + Q * γ ≠ 0) :
    ∃ S : GenusZeroCurve, S.X = spectralX P Q l ∧ S.Y = spectralY γ δ l := by
  obtain ⟨R, -, hmem, hder⟩ := exists_ramificationPoints hP hQ hl hD
  obtain ⟨σ, hσ⟩ := exists_spectralDeckInvolution hmem hder
  have h := isGenusZeroInvariants_pointInvariant
    (fun _ ha => analyticAt_spectralDx_of_mem hmem ha)
    (fun _ ha => analyticAt_spectralDy_of_mem hmem γ (-δ) ha) hσ
    (mem_iff_analyticAt_spectralDx hmem hP hQ hl) (fun a ha => ?_) (not_tendsto_spectralDx hP Q l)
  · rw [← logDeriv_spectralY] at h
    refine ⟨⟨spectralX P Q l, spectralY γ δ l, _, _, R, σ, _, isMeromorphic_iff.2 ⟨fun a => ?_, ?_⟩,
      isMeromorphic_iff.2 ⟨fun a => ?_, ?_⟩, rfl, rfl, h⟩, rfl, rfl⟩ <;>
      (first | unfold spectralX | unfold spectralY) <;> unfold conifoldV <;> fun_prop
  · obtain ⟨h0, h1, h2, h3⟩ := (hmem a).1 ha
    exact spectralDy_ne_zero hdet h0 h1 h2 h3

/-- The ramification points of a spectral curve with the function `X`. -/
theorem mem_ramification {S : GenusZeroCurve} (h : S.X = spectralX P Q l)
    (hP : 0 < P) (hQ : 0 < Q) (hl : (l : ℂ) ^ 2 ≠ 1)
    (hD : ((Q : ℂ) * (1 - (l : ℂ) ^ 2) - P * (1 + (l : ℂ) ^ 2)) ^ 2 -
      4 * (l : ℂ) ^ 2 * (P : ℂ) ^ 2 ≠ 0) (a : ℂ) :
    a ∈ S.ramification ↔ a ≠ 0 ∧ a ≠ 1 ∧ (l : ℂ) ^ 2 * a ≠ 1 ∧ spectralDx P Q l a = 0 := by
  obtain ⟨R, -, hmem, -⟩ := exists_ramificationPoints hP hQ hl hD
  rw [S.isGenusZeroInvariants.1.1, S.dx_eq, h, ← hmem]
  exact (mem_iff_analyticAt_spectralDx hmem hP hQ hl a).symm

/-- There are two of them. -/
theorem card_ramification {S : GenusZeroCurve} (h : S.X = spectralX P Q l)
    (hP : 0 < P) (hQ : 0 < Q) (hl : (l : ℂ) ^ 2 ≠ 1)
    (hD : ((Q : ℂ) * (1 - (l : ℂ) ^ 2) - P * (1 + (l : ℂ) ^ 2)) ^ 2 -
      4 * (l : ℂ) ^ 2 * (P : ℂ) ^ 2 ≠ 0) : S.ramification.card = 2 := by
  obtain ⟨R, hcard, hmem, -⟩ := exists_ramificationPoints hP hQ hl hD
  rw [← hcard]
  congr 1
  ext a
  rw [mem_ramification h hP hQ hl hD, hmem]

end Homfly.TorusKnot
