/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.ExactVertical
import Canon.Lemmas.Skein.Wall.RealisationUnique
import Canon.Lemmas.Skein.Wall.TwistWindow

/-!
# Thin bands which differ by a change of the parameter along a window

Two germs of tangles which coincide off a window of one component, and a map of the thickened
surface which fixes the thin bands of the first germ off the window and carries its transversals
along the window to those of the second germ, after an increasing change of the parameter of the
window: the map takes the points of the thin bands of the first germ onto the points of the thin
bands of the second germ.

## Main results

* `Skein.KRel.image_bandSystemSet_thinBand_of_window_reparam`: the image of the thin bands, and
  the equality of the ends.
-/

open scoped Manifold ContDiff Topology
open Set Function

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n m : ℕ}

/-- **Thin bands which differ by a change of the parameter along a window.**  Let two germs of
tangles coincide off the window `[s₁, s₂]` of the component `k₀`, and let `Θ` be a map of the
thickened surface which fixes the points of the thin bands of width `w` of the first germ off
the window, and takes the transversal of the first germ at the parameter `s` of the window to
the transversal of the second germ at the parameter `φ s`, `φ` an increasing bijection of the
window.  Then `Θ` takes the points of the thin bands of the first germ onto the points of the
thin bands of the second germ, and the two systems of thin bands have the same ends. -/
theorem image_bandSystemSet_thinBand_of_window_reparam
    {c₁ c₂ : Fin n → ℝ × ℝ → S × ℝ} {a₁ a₂ : Fin m → ℝ × ℝ → S × ℝ}
    (hg₁ : IsTangleGerm I (I.boundary S) c₁ a₁) (hg₂ : IsTangleGerm I (I.boundary S) c₂ a₂)
    {k₀ : Fin n ⊕ Fin m} {s₁ s₂ w : ℝ} (h12 : s₁ < s₂)
    (hwin : Icc s₁ s₂ ⊆ interior (coreDom (n := n) (m := m) k₀))
    (hoff : EqOffArc c₁ c₂ a₁ a₂ k₀ s₁ s₂)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc s₁ s₂)) (hφ₁ : φ s₁ = s₁) (hφ₂ : φ s₂ = s₂)
    (hmono : StrictMonoOn φ (Icc s₁ s₂)) (Θ : S × ℝ → S × ℝ)
    (hΘwin : ∀ s ∈ Icc s₁ s₂, ∀ t ∈ Icc (-1 : ℝ) 1,
      Θ (Sum.elim c₁ a₁ k₀ (s, w * t)) = Sum.elim c₂ a₂ k₀ (φ s, w * t))
    (hΘoff : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
      (¬∃ s' ∈ Icc s₁ s₂, SameParam k k₀ s s') → ∀ t ∈ Icc (-1 : ℝ) 1,
      Θ (Sum.elim c₁ a₁ k (s, w * t)) = Sum.elim c₁ a₁ k (s, w * t))
    (σ : Fin m → Bool → ℤˣ) :
    Θ '' bandSystemSet (thinBand w c₁) (thinBand w a₁) =
        bandSystemSet (thinBand w c₂) (thinBand w a₂) ∧
      bandEnds (thinBand w a₂) σ = bandEnds (thinBand w a₁) σ := by
  have hs₁ : s₁ ∈ Icc s₁ s₂ := left_mem_Icc.2 h12.le
  have hs₂ : s₂ ∈ Icc s₁ s₂ := right_mem_Icc.2 h12.le
  have hdom : Icc s₁ s₂ ⊆ coreDom (n := n) (m := m) k₀ := hwin.trans interior_subset
  -- the change of the parameter maps the window onto itself
  have hφmem : ∀ s ∈ Icc s₁ s₂, φ s ∈ Icc s₁ s₂ := fun s hs =>
    ⟨hφ₁ ▸ hmono.monotoneOn hs₁ hs hs.1, hφ₂ ▸ hmono.monotoneOn hs hs₂ hs.2⟩
  have hφsurj : ∀ s' ∈ Icc s₁ s₂, ∃ s ∈ Icc s₁ s₂, φ s = s' := fun s' hs' =>
    intermediate_value_Icc h12.le hφ (by rwa [hφ₁, hφ₂])
  refine ⟨Subset.antisymm ?_ ?_, ?_⟩
  · -- the image lies in the thin bands of the second germ
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨k, s, hs, t, ht, rfl⟩ := mem_bandSystemSet_iff_elim.1 hx
    rw [elim_thinBand_apply]
    by_cases hw : ∃ s' ∈ Icc s₁ s₂, SameParam k k₀ s s'
    · obtain ⟨s', hs', hp⟩ := hw
      rw [hp.sumElim_eq hg₁, hΘwin s' hs' t ht]
      exact mem_bandSystemSet_iff_elim.2 ⟨k₀, φ s', hdom (hφmem s' hs'), t, ht,
        elim_thinBand_apply w c₂ a₂ k₀ (φ s') t⟩
    · rw [hΘoff k s hs hw t ht, hoff k s hs hw]
      exact mem_bandSystemSet_iff_elim.2 ⟨k, s, hs, t, ht, elim_thinBand_apply w c₂ a₂ k s t⟩
  · -- every point of the thin bands of the second germ is in the image
    intro x hx
    obtain ⟨k, s, hs, t, ht, rfl⟩ := mem_bandSystemSet_iff_elim.1 hx
    rw [elim_thinBand_apply]
    by_cases hw : ∃ s' ∈ Icc s₁ s₂, SameParam k k₀ s s'
    · obtain ⟨s', hs', hp⟩ := hw
      obtain ⟨r, hr, rfl⟩ := hφsurj s' hs'
      refine ⟨Sum.elim c₁ a₁ k₀ (r, w * t), mem_bandSystemSet_iff_elim.2
        ⟨k₀, r, hdom hr, t, ht, elim_thinBand_apply w c₁ a₁ k₀ r t⟩, ?_⟩
      rw [hΘwin r hr t ht, hp.sumElim_eq hg₂]
    · refine ⟨Sum.elim c₁ a₁ k (s, w * t), mem_bandSystemSet_iff_elim.2
        ⟨k, s, hs, t, ht, elim_thinBand_apply w c₁ a₁ k s t⟩, ?_⟩
      rw [hΘoff k s hs hw t ht, hoff k s hs hw]
  · -- the ends are not parameters of the window
    have hend : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), ∀ s, a₂ j (t, s) = a₁ j (t, s) := by
      intro j t ht s
      refine (hoff (Sum.inr j) t ?_ ?_ s).symm
      · rw [coreDom_inr]
        rcases ht with rfl | rfl
        · exact left_mem_Icc.2 zero_le_one
        · exact right_mem_Icc.2 zero_le_one
      · rintro ⟨s', hs', rfl, rfl | ⟨hl, -⟩⟩
        · have h := hwin hs'
          rw [coreDom_inr, interior_Icc] at h
          rcases ht with rfl | rfl
          · exact lt_irrefl _ h.1
          · exact lt_irrefl _ h.2
        · exact Bool.false_ne_true hl
    funext l
    ext p
    simp only [bandEnds, mem_ofPred_eq, thinBand_apply]
    refine exists_congr fun j => exists_congr fun s => and_congr_right fun _ => ?_
    rw [hend j 0 (Or.inl rfl), hend j 1 (Or.inr rfl)]

end Skein.KRel
