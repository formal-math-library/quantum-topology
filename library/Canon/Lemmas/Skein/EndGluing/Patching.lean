/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BandPatching

/-!
# Patching smooth maps along a line, with parameters

Versions with parameters of `Skein.exists_contDiff_eqOn_strip` and
`Skein.exists_contDiff_periodic_eqOn_strip`: the maps are defined on `ℝ × T` for a finite
dimensional space `T` of further variables, and their values matter only on `ℝ × C` for a subset
`C` of `T`.  For `T = ℝ` and `C = [-1, 1]` these are the statements about strips; for
`T = ℝ × ℝ` and `C = ℝ × [-1, 1]` they are statements about families of strips.

## Main results

* `Skein.EndGluing.exists_contDiff_eqOn`: a map which is, near every value of the first variable,
  equal on `ℝ × C` to a smooth map, is equal on `ℝ × C` to a smooth map.
* `Skein.EndGluing.exists_contDiff_periodic_eqOn`: a smooth map which has period `1` in the first
  variable on `ℝ × C` is equal there to a smooth map which has period `1` everywhere.
-/

open Set

open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein

namespace EndGluing

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]

/-- A map on `ℝ × T` which is, near every value of the first variable, equal on `ℝ × C` to a
smooth map is equal on `ℝ × C` to a smooth map: the local maps are patched by a partition of
unity in the first variable. -/
theorem exists_contDiff_eqOn (C : Set T) (F : ℝ × T → V)
    (hloc : ∀ s, ∃ U ∈ 𝓝 s, ∃ R : ℝ × T → V, ContDiff ℝ ∞ R ∧
      ∀ s' ∈ U, ∀ τ ∈ C, F (s', τ) = R (s', τ)) :
    ∃ β : ℝ × T → V, ContDiff ℝ ∞ β ∧ ∀ s, ∀ τ ∈ C, β (s, τ) = F (s, τ) := by
  choose U hU R hR hFR using hloc
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℝ × T)
    (isClosed_univ : IsClosed (univ : Set (ℝ × T))) (fun s : ℝ => interior (U s) ×ˢ (univ : Set T))
    (fun s => isOpen_interior.prod isOpen_univ)
    (fun p _ => mem_iUnion.2 ⟨p.1, mem_interior_iff_mem_nhds.2 (hU p.1), mem_univ _⟩)
  refine ⟨fun p => ∑ᶠ i, f i p • R i p, ?_, fun s τ hτ => ?_⟩
  · rw [← contMDiff_iff_contDiff]
    exact f.contMDiff_finsum_smul fun i x _ => (hR i).contMDiff.contMDiffAt
  · have h := f.finsum_smul_mem_convex (g := R) (t := {F (s, τ)}) (mem_univ (s, τ))
      (fun i hi => ?_) (convex_singleton _)
    · exact h
    · have hmem : ((s, τ) : ℝ × T) ∈ interior (U i) ×ˢ (univ : Set T) :=
        hf i (subset_closure (Function.mem_support.2 hi))
      exact (hFR i s (interior_subset hmem.1) τ hτ).symm

omit [FiniteDimensional ℝ T] in
/-- A smooth map on `ℝ × T` which has period `1` in the first variable on `ℝ × C` is equal on
`ℝ × C` to a smooth map which has period `1` in the first variable everywhere. -/
theorem exists_contDiff_periodic_eqOn (C : Set T) {β₀ : ℝ × T → V} (h₀ : ContDiff ℝ ∞ β₀)
    (hper : ∀ s, ∀ τ ∈ C, β₀ (s + 1, τ) = β₀ (s, τ)) :
    ∃ β : ℝ × T → V, ContDiff ℝ ∞ β ∧ (∀ s τ, β (s + 1, τ) = β (s, τ)) ∧
      ∀ s, ∀ τ ∈ C, β (s, τ) = β₀ (s, τ) := by
  -- a cut-off in the first variable: `0` for `s ≤ 1/4` and `1` for `3/4 ≤ s`
  set χ : ℝ → ℝ := fun s => Real.smoothTransition (2 * s - 1 / 2) with hχ
  have hχs : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hχ0 : ∀ s, s ≤ 1 / 4 → χ s = 0 := fun s hs =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hχ1 : ∀ s, 3 / 4 ≤ s → χ s = 1 := fun s hs =>
    Real.smoothTransition.one_of_one_le (by linarith)
  -- `G` is `β₀` for `s ≤ 1/4` and the translate of `β₀` for `3/4 ≤ s`
  set G : ℝ × T → V := fun p => β₀ p + χ p.1 • (β₀ (p.1 - 1, p.2) - β₀ p) with hG
  have hGs : ContDiff ℝ ∞ G := by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × T => β₀ (p.1 - 1, p.2) :=
      h₀.comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)
    exact h₀.add ((hχs.comp contDiff_fst).smul (h1.sub h₀))
  have hG0 : ∀ s τ, s ≤ 1 / 4 → G (s, τ) = β₀ (s, τ) := fun s τ hs => by
    simp only [hG, hχ0 s hs, zero_smul, add_zero]
  have hG1 : ∀ s τ, 3 / 4 ≤ s → G (s, τ) = β₀ (s - 1, τ) := fun s τ hs => by
    simp only [hG, hχ1 s hs, one_smul, add_sub_cancel]
  have hGstrip : ∀ s, ∀ τ ∈ C, G (s, τ) = β₀ (s, τ) := fun s τ hτ => by
    have h1 := hper (s - 1) τ hτ
    rw [sub_add_cancel] at h1
    simp only [hG, ← h1, sub_self, smul_zero, add_zero]
  have hGper : ∀ s τ, |s| ≤ 1 / 4 → G (s + 1, τ) = G (s, τ) := fun s τ hs => by
    rw [hG1 (s + 1) τ (by linarith [(abs_le.1 hs).1]), hG0 s τ (abs_le.1 hs).2,
      add_sub_cancel_right]
  have hfl : ∀ (s : ℝ) (m : ℤ), (m : ℝ) ≤ s → s < m + 1 → ⌊s⌋ = m := fun s m h1 h2 =>
    Int.floor_eq_iff.2 ⟨h1, h2⟩
  -- on every translate of the enlarged period the map `G ∘ (s - ⌊s⌋)` is a translate of `G`
  have key : ∀ (k : ℤ) (s : ℝ) (τ : T), -(1 / 4) ≤ s - k → s - k ≤ 1 + 1 / 4 →
      G (s - ⌊s⌋, τ) = G (s - k, τ) := by
    intro k s τ h1 h2
    rcases lt_or_ge (s - k) 0 with hc1 | hc1
    · rw [hfl s (k - 1) (by push_cast; linarith) (by push_cast; linarith),
        ← hGper (s - k) τ (abs_le.2 ⟨h1, by linarith⟩)]
      push_cast
      congr 2
      ring
    · rcases lt_or_ge (s - k) 1 with hc2 | hc2
      · rw [hfl s k (by linarith) (by linarith)]
      · rw [hfl s (k + 1) (by push_cast; linarith) (by push_cast; linarith)]
        have h3 := hGper (s - k - 1) τ (abs_le.2 ⟨by linarith, by linarith⟩)
        rw [sub_add_cancel] at h3
        rw [h3]
        push_cast
        congr 2
        ring
  refine ⟨fun p => G (p.1 - ⌊p.1⌋, p.2), ?_, fun s τ => ?_, fun s τ hτ => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    rintro ⟨s₀, τ₀⟩
    have hsm : ContDiffAt ℝ ∞ (fun p : ℝ × T => G (p.1 - ⌊s₀⌋, p.2)) (s₀, τ₀) :=
      (hGs.comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)).contDiffAt
    refine hsm.congr_of_eventuallyEq ?_
    have hball : Ioo (s₀ - 1 / 4) (s₀ + 1 / 4) ×ˢ (univ : Set T) ∈ 𝓝 ((s₀, τ₀) : ℝ × T) :=
      prod_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith)) Filter.univ_mem
    filter_upwards [hball] with p hp
    have h1 := Int.floor_le s₀
    have h2 := Int.lt_floor_add_one s₀
    exact key ⌊s₀⌋ p.1 p.2 (by linarith [hp.1.1]) (by linarith [hp.1.2])
  · show G (s + 1 - ⌊s + 1⌋, τ) = G (s - ⌊s⌋, τ)
    rw [Int.floor_add_one]
    push_cast
    congr 2
    ring
  · show G (s - ⌊s⌋, τ) = β₀ (s, τ)
    rw [hGstrip _ _ hτ]
    have hp : Function.Periodic (fun x : ℝ => β₀ (x, τ)) 1 := fun x => hper x τ hτ
    have := hp.sub_int_mul_eq (x := s) ⌊s⌋
    simpa using this

end EndGluing

end Skein
