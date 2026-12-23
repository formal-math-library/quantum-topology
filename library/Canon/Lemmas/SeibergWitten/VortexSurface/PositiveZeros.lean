/-
Zeros of positive multiples.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.Seam

/-!
# Zeros of positive multiples

A positive multiple of a section has the same zeros.
-/

open scoped Quaternion

namespace SeibergWitten.VortexSurface

variable {Y : Type*}

/-- Positive multiples have the same zeros. -/
theorem IsPositiveMultiple.eq_zero_iff {Ω : Set (ℝ × Y)} {ε : ℝ} {σ σ' : ℝ → Y → ℍ[ℝ]}
    (h : IsPositiveMultiple Ω ε σ σ') {p : ℝ × Y} (hp : p ∈ Ω) :
    σ' p.1 p.2 = 0 ↔ σ p.1 p.2 = 0 := by
  obtain ⟨D, c, hc, h⟩ := h
  obtain ⟨x, hx, -, h1, -⟩ := h p hp
  have hx0 : 0 < x := hc.trans_le hx
  constructor <;> intro h2
  · rw [h2, zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg hx0.le] at h1
    rw [← norm_eq_zero]
    nlinarith [norm_nonneg (σ p.1 p.2)]
  · rwa [h2, smul_zero, sub_zero, norm_zero, mul_zero, norm_le_zero_iff] at h1

end SeibergWitten.VortexSurface
