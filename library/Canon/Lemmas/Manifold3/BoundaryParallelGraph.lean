/-
Graphs over a part of the boundary are boundary-parallel.
-/
import Canon.Manifold3.BoundaryParallel
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Graphs over a part of the boundary

Let the lines `k (r, x)`, `r ∈ [0, 1]`, over a compact space `F` lead from points of `B` into the
rest of a space `M`.  The graph `k (w x, x)` of a height function `w` is parallel into `B`, also
when `w` vanishes somewhere, if `F` can be pushed along itself away from the zeros of `w`.

## Main results

* `Manifold3.isBoundaryParallelRel_range_graph`
-/

open Set Topology Function unitInterval

namespace Manifold3

variable {M F : Type*} [TopologicalSpace M] [T2Space M] [TopologicalSpace F] [CompactSpace F]

/-- **A graph over a part of `B` is parallel into `B`.**  The lines `k (r, x)`, `r ∈ [0, 1]`, are
disjoint and leave `B` at once; the maps `φ (t, ·)` push `F` along itself, upwards for the height
function `w`, and off its zeros. -/
theorem isBoundaryParallelRel_range_graph {B : Set M} {k : ℝ × F → M}
    (hk : ContinuousOn k (Icc 0 1 ×ˢ univ)) (hki : InjOn k (Icc 0 1 ×ˢ univ))
    (hkB : ∀ r ∈ Icc (0 : ℝ) 1, ∀ x, k (r, x) ∈ B ↔ r = 0) {w : F → ℝ} (hw : Continuous w)
    (hw01 : ∀ x, w x ∈ Icc (0 : ℝ) 1) {φ : ℝ × F → F} (hφ : ContinuousOn φ (Icc 0 1 ×ˢ univ))
    (hφ0 : ∀ x, φ (0, x) = x) (hφi : ∀ t ∈ Icc (0 : ℝ) 1, Injective fun x => φ (t, x))
    (hφw : ∀ s t x y, 0 ≤ s → s < t → t ≤ 1 → φ (t, x) = φ (s, y) → w x ≤ w y ∧ w y ≠ 0) :
    IsBoundaryParallelRel B (range fun x => k (w x, x)) := by
  have hg : IsEmbedding fun x => k (w x, x) :=
    (Continuous.isClosedEmbedding (hk.comp_continuous (hw.prodMk continuous_id)
      fun x => ⟨hw01 x, mem_univ x⟩) fun x y h =>
        congrArg Prod.snd (hki ⟨hw01 x, mem_univ x⟩ ⟨hw01 y, mem_univ y⟩ h)).isEmbedding
  have hmem : ∀ p : F × I, (1 - (p.2 : ℝ)) * w p.1 ∈ Icc (0 : ℝ) 1 := fun p =>
    ⟨mul_nonneg (sub_nonneg.2 p.2.2.2) (hw01 _).1,
      mul_le_one₀ (sub_le_self _ p.2.2.1) (hw01 _).1 (hw01 _).2⟩
  have hcont : Continuous fun p : F × I => k ((1 - (p.2 : ℝ)) * w p.1, φ (p.2, p.1)) := by
    have h1 : Continuous fun p : F × I => φ (p.2, p.1) :=
      hφ.comp_continuous (by fun_prop) fun p => ⟨p.2.2, mem_univ _⟩
    have h2 : Continuous fun p : F × I => (1 - (p.2 : ℝ)) * w p.1 := by fun_prop
    exact hk.comp_continuous (h2.prodMk h1) fun p => ⟨hmem p, mem_univ _⟩
  have hinj : Injective fun p : F × I => k ((1 - (p.2 : ℝ)) * w p.1, φ (p.2, p.1)) := by
    have key : ∀ p q : F × I, (p.2 : ℝ) < q.2 → (1 - (p.2 : ℝ)) * w p.1 = (1 - (q.2 : ℝ)) * w q.1 →
        φ (p.2, p.1) ≠ φ (q.2, q.1) := fun p q hpq h1 h2 => by
      obtain ⟨h3, h4⟩ := hφw p.2 q.2 q.1 p.1 p.2.2.1 hpq q.2.2.2 h2.symm
      have h5 : 0 < w p.1 := lt_of_le_of_ne (hw01 _).1 (Ne.symm h4)
      nlinarith [q.2.2.2]
    intro p q h
    obtain ⟨h1, h2⟩ := Prod.mk.inj (hki ⟨hmem p, mem_univ _⟩ ⟨hmem q, mem_univ _⟩ h)
    rcases lt_trichotomy (p.2 : ℝ) q.2 with h3 | h3 | h3
    · exact absurd h2 (key p q h3 h1)
    · have h4 : p.2 = q.2 := Subtype.ext h3
      rw [h3] at h2
      exact Prod.ext (hφi _ q.2.2 h2) h4
    · exact absurd h2.symm (key q p h3 h1.symm)
  refine ⟨fun p => k ((1 - (p.2 : ℝ)) * w (hg.toHomeomorph.symm p.1),
    φ (p.2, hg.toHomeomorph.symm p.1)), ?_, fun s => ?_, fun s => ?_, fun s hs t => ?_⟩
  · exact (hcont.isClosedEmbedding hinj).isEmbedding.comp
      (hg.toHomeomorph.symm.prodCongr (Homeomorph.refl I)).isEmbedding
  · obtain ⟨x, rfl⟩ := hg.toHomeomorph.surjective s
    simp [hφ0]
  · simp [hkB 0 ⟨le_rfl, zero_le_one⟩]
  · obtain ⟨x, rfl⟩ := hg.toHomeomorph.surjective s
    have h0 : w x = 0 := (hkB _ (hw01 x) x).1 hs
    simp [h0, hkB 0 ⟨le_rfl, zero_le_one⟩]

end Manifold3
