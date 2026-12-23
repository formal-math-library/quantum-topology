/-
The spectral flow of the multiples of a family of operators.
-/
import Canon.Lemmas.SpectralFlow.Negation

/-!
# The spectral flow of a multiple

A positive multiple of a family of operators has the same spectral flow, and a negative one has the
opposite flow if the operators at the ends are injective.

## Main results

* `SpectralFlow.IsSpectralFlow.smul_family`
* `SpectralFlow.IsSpectralFlow.neg_smul_family`
-/

open Module Set

namespace SpectralFlow

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {c : ℝ}

/-- The eigenvalues of a multiple. -/
theorem eigenspace_toPMap_smul (hc : c ≠ 0) (T : End ℝ V) (μ : ℝ) :
    eigenspace ((c • T).toPMap ⊤) (c * μ) = eigenspace (T.toPMap ⊤) μ := by
  rw [eigenspace_toPMap, eigenspace_toPMap]
  ext v
  rw [End.mem_eigenspace_iff, End.mem_eigenspace_iff, LinearMap.smul_apply, mul_smul]
  exact smul_right_inj hc

/-- **A positive multiple of a family has the same spectral flow.** -/
theorem IsSpectralFlow.smul_family (hc : 0 < c) {T : ℝ → End ℝ V} {α β : ℝ} {n : ℤ}
    (h : IsSpectralFlow (fun t => (T t).toPMap ⊤) α β n) :
    IsSpectralFlow (fun t => (c • T t).toPMap ⊤) α β n := by
  have h1 (t x y : ℝ) : spectralSubspace ((c • T t).toPMap ⊤) (Icc (c * x) (c * y)) =
      spectralSubspace ((T t).toPMap ⊤) (Icc x y) := by
    refine le_antisymm (iSup₂_le fun μ hμ => ?_) (iSup₂_le fun μ hμ => ?_)
    · rw [← mul_div_cancel₀ μ hc.ne', eigenspace_toPMap_smul hc.ne']
      exact le_iSup₂_of_le (μ / c) ⟨(le_div_iff₀' hc).2 hμ.1, (div_le_iff₀' hc).2 hμ.2⟩ le_rfl
    · rw [← eigenspace_toPMap_smul hc.ne']
      exact le_iSup₂_of_le (c * μ) ⟨mul_le_mul_of_nonneg_left hμ.1 hc.le,
        mul_le_mul_of_nonneg_left hμ.2 hc.le⟩ le_rfl
  have h2 (t x y : ℝ) : eigenCount ((c • T t).toPMap ⊤) (Icc (c * x) (c * y)) =
      eigenCount ((T t).toPMap ⊤) (Icc x y) := by rw [eigenCount, eigenCount, h1]
  obtain ⟨k, t, a, ht0, htk, ha, hn⟩ := h.isPartitionCount
  refine IsPartitionCount.isSpectralFlow
    ⟨k, t, fun i => c * a i, ht0, htk, fun i hi => ⟨(ha i hi).1, ?_⟩, ?_⟩
  · obtain ⟨ha0, ha⟩ := (ha i hi).2
    refine ⟨mul_pos hc ha0, fun s hs => ?_⟩
    obtain ⟨e1, e2, e3, e4⟩ := ha s hs
    refine ⟨by rwa [eigenspace_toPMap_smul hc.ne'], by
      rwa [← mul_neg, eigenspace_toPMap_smul hc.ne'], by rwa [← mul_neg, h1], ?_⟩
    intro x hx y hy
    rw [← mul_neg] at hx hy
    obtain ⟨x, rfl⟩ : ∃ x', x = c * x' := ⟨x / c, (mul_div_cancel₀ x hc.ne').symm⟩
    obtain ⟨y, rfl⟩ : ∃ y', y = c * y' := ⟨y / c, (mul_div_cancel₀ y hc.ne').symm⟩
    rw [eigenspace_toPMap_smul hc.ne', eigenspace_toPMap_smul hc.ne']
    simp only [h2]
    exact e4 x ⟨le_of_mul_le_mul_left hx.1 hc, le_of_mul_le_mul_left hx.2 hc⟩ y
      ⟨le_of_mul_le_mul_left hy.1 hc, le_of_mul_le_mul_left hy.2 hc⟩
  · rw [hn]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h3 (s x) := h2 s 0 x
    simp only [mul_zero] at h3
    rw [h3, h3]

/-- A negative multiple of a family has the opposite spectral flow. -/
theorem IsSpectralFlow.neg_smul_family (hc : 0 < c) {T : ℝ → End ℝ V} {α β : ℝ} {n : ℤ}
    (h : IsSpectralFlow (fun t => (T t).toPMap ⊤) α β n) (hα : ∀ v, T α v = 0 → v = 0)
    (hβ : ∀ v, T β v = 0 → v = 0) : IsSpectralFlow (fun t => (-c • T t).toPMap ⊤) α β (-n) := by
  have h0 {T : End ℝ V} (hT : ∀ v, T v = 0 → v = 0) : eigenCount (T.toPMap ⊤) {0} = 0 := by
    have h1 : eigenspace (T.toPMap ⊤) 0 = ⊥ := by
      rw [eigenspace_toPMap, End.eigenspace_zero]
      exact LinearMap.ker_eq_bot'.2 hT
    rw [eigenCount, spectralSubspace, iSup_singleton, h1, finrank_bot]
  have h1 := (h.smul_family hc).neg_family
  have h2 (t) (ht : ∀ v, T t v = 0 → v = 0) (v) (hv : (c • T t) v = 0) : v = 0 :=
    ht v ((smul_eq_zero.1 hv).resolve_left hc.ne')
  rw [h0 (h2 α hα), h0 (h2 β hβ), Nat.cast_zero, add_zero, sub_zero] at h1
  simp only [neg_smul]
  exact h1

end SpectralFlow
