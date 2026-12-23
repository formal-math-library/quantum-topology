/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.PlaneCurve.Truncation
import Canon.Lemmas.SingularHomology.EulerAdditivity

/-!
# Nested punctual Hilbert schemes of a plane curve germ: the elementary facts

A point `(I, J)` of `C^{[l ≤ l+m]}` gives a point of each of the Hilbert schemes of `l` and of
`l + m` points.  As `𝔪^(l+1) ≤ 𝔪 I ≤ J`, the number `m` is at most the dimension of `R/𝔪^(l+1)`;
so for fixed `l` only finitely many of the schemes have non-zero Euler characteristic.

## Main statements

* `SkeinStructure.PlaneCurve.fst_mem_nestedPairs`, `snd_mem_nestedPairs`: the two projections.
* `SkeinStructure.PlaneCurve.le_finrank_truncation`: the bound on `m`.
* `SkeinStructure.PlaneCurve.exists_bound_isEmpty_nestedHilbertSpace`: the empty schemes.
* `SkeinStructure.PlaneCurve.finite_eulerCharacteristic_ne_zero`: finitely many non-zero values.
-/

noncomputable section

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

namespace SkeinStructure.PlaneCurve

open _root_.PlaneCurve AlgebraicTopology

variable {f : convergentSeries} {l m : ℕ} {p : Ideal (LocalRing f) × Ideal (LocalRing f)}

/-- The larger ideal of a nested pair is a point of the Hilbert scheme of `l` points. -/
theorem fst_mem_nestedPairs (hp : p ∈ nestedPairs f l m) : (p.1, p.1) ∈ nestedPairs f l 0 :=
  ⟨le_rfl, Ideal.mul_le_right, hp.2.2.1, by simpa using hp.2.2.1⟩

/-- The smaller ideal of a nested pair is a point of the Hilbert scheme of `l + m` points. -/
theorem snd_mem_nestedPairs (hp : p ∈ nestedPairs f l m) :
    (p.2, p.2) ∈ nestedPairs f (l + m) 0 :=
  ⟨le_rfl, Ideal.mul_le_right, hp.2.2.2, by simpa using hp.2.2.2⟩

/-- The colength `l + m` of the smaller ideal of a nested pair is at most `dim R/𝔪^(l+1)`. -/
theorem le_finrank_truncation (hp : p ∈ nestedPairs f l m) :
    l + m ≤ Module.finrank ℂ (Truncation f (l + 1)) := by
  have := finite_truncation f (l + 1)
  have hle : maximalIdeal f ^ (l + 1) ≤ p.2 := by
    rw [pow_succ']
    exact (Ideal.mul_mono le_rfl (maximalIdeal_pow_le_of_rank_eq hp.2.2.1)).trans hp.2.1
  have h := (truncate f (l + 1) p.2).finrank_quotient_le
  rwa [Module.finrank_eq_of_rank_eq
    ((rank_quotient_truncate hle).trans hp.2.2.2)] at h

variable (f l)

/-- For fixed `l` the schemes `C^{[l ≤ l+m]}` are empty for all large `m`. -/
theorem exists_bound_isEmpty_nestedHilbertSpace :
    ∃ B : ℕ, ∀ m, B < m → IsEmpty (nestedHilbertSpace f l m) := by
  refine ⟨Module.finrank ℂ (Truncation f (l + 1)), fun m hm => ⟨fun W => ?_⟩⟩
  obtain ⟨p, hp, -⟩ := W.2
  have := le_finrank_truncation hp
  omega

/-- For each `l` the Euler characteristic of `C^{[l ≤ l+m]}` is non-zero for finitely many `m`
alone. -/
theorem finite_eulerCharacteristic_ne_zero :
    {m : ℕ | eulerCharacteristic (nestedHilbertSpace f l m) ≠ 0}.Finite := by
  obtain ⟨B, hB⟩ := exists_bound_isEmpty_nestedHilbertSpace f l
  refine (Set.finite_le_nat B).subset fun m (hm : _ ≠ 0) => show m ≤ B from
    le_of_not_gt fun hBm => hm ?_
  have := hB m hBm
  exact eulerCharacteristic_of_isEmpty

end SkeinStructure.PlaneCurve

end
