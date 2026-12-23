/-
A simple diagram as a finite union of paths.
-/
import Canon.Lemmas.MarkedSurface.GeneralPosition.Basic
import Canon.Lemmas.MarkedSurface.SimpleCurves
import Canon.Lemmas.MarkedSurface.LoopPath
import Mathlib.Tactic.IntervalCases

/-!
# The paths of a simple diagram

* `MarkedSurface.IsSimpleDiagram.exists_paths`: a simple diagram is a finite union of paths on
  `[0, 1]`: the simple closed curves and the simple arcs between marked points of
  `MarkedSurface.IsCurveDiagram.exists_finite_simple_curves`, each parametrised by the unit
  interval.  A path is injective except that its two ends may agree, two paths meet only in
  their ends, and no path has a marked point inside.
-/

open scoped Topology

open Set

noncomputable section

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] {M L : Set S}

/-- **The paths of a simple diagram.**  A simple diagram is a finite union of paths on `[0, 1]`,
each injective except that its two ends may agree, which meet one another only in their ends
and have no marked point inside.

The paths are the components of `MarkedSurface.IsCurveDiagram.exists_finite_simple_curves`: a
simple closed curve `γ` is run once by `MarkedSurface.loopPath γ`, and a simple arc between
marked points is its own path; two components meet in marked points only, a closed curve
contains none, and an arc has them only at its ends. -/
theorem IsSimpleDiagram.exists_paths [T2Space S] (hL : IsSimpleDiagram M L) :
    ∃ (n : ℕ) (p : Fin n → ℝ → S),
      (∀ i, ContinuousOn (p i) (Icc 0 1)) ∧ ⋃ i, p i '' Icc 0 1 = L ∧
      (∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, p i s = p i t →
        s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) ∧
      (∀ i j, i ≠ j → ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, p i s = p j t →
        (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1)) ∧
      ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, p i t ∉ M := by
  obtain ⟨𝒞, hfin, hU, hmeet, hC⟩ := hL.1.exists_finite_simple_curves hL.2
  -- each component is a path
  have key : ∀ C ∈ 𝒞, ∃ q : ℝ → S, ContinuousOn q (Icc 0 1) ∧ q '' Icc 0 1 = C ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, q s = q t →
        s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, q t ∈ M → t = 0 ∨ t = 1 := by
    intro C hCm
    rcases hC C hCm with ⟨hCM, γ, hγ, rfl⟩ | ⟨γ, hγc, rfl, -, -, hint, hinj⟩
    · refine ⟨loopPath γ, (continuous_loopPath hγ.continuous).continuousOn, ?_, ?_, ?_⟩
      · apply Subset.antisymm
        · rintro _ ⟨t, -, rfl⟩
          exact loopPath_mem_range γ t
        · rintro _ ⟨z, rfl⟩
          obtain ⟨t, ht, rfl⟩ := exists_mem_Ico_circleExp_eq z 0
          exact ⟨t, ⟨ht.1, by linarith [ht.2]⟩, rfl⟩
      · intro s hs t ht h
        obtain ⟨n, hn⟩ := (loopPath_eq_iff hγ.injective).1 h
        have h1 : (-2 : ℝ) < n := by linarith [hs.1, ht.2]
        have h2 : (n : ℝ) < 2 := by linarith [hs.2, ht.1]
        have h1' : (-2 : ℤ) < n := by exact_mod_cast h1
        have h2' : n < 2 := by exact_mod_cast h2
        interval_cases n
        · push_cast at hn
          exact Or.inr (Or.inl ⟨by linarith [hs.1, ht.2], by linarith [hs.1, ht.2]⟩)
        · push_cast at hn
          exact Or.inl (by linarith)
        · push_cast at hn
          exact Or.inr (Or.inr ⟨by linarith [hs.2, ht.1], by linarith [hs.2, ht.1]⟩)
      · intro t _ htM
        have h3 : loopPath γ t ∈ range γ ∩ M := ⟨loopPath_mem_range γ t, htM⟩
        rw [hCM] at h3
        exact h3.elim
    · have hq : ∀ t (ht : t ∈ Icc (0 : ℝ) 1), γ (projIcc 0 1 zero_le_one t) = γ ⟨t, ht⟩ :=
        fun t ht => by rw [projIcc_of_mem zero_le_one ht]
      refine ⟨fun t => γ (projIcc 0 1 zero_le_one t),
        (hγc.comp continuous_projIcc).continuousOn, ?_, ?_, ?_⟩
      · apply Subset.antisymm
        · rintro _ ⟨t, -, rfl⟩
          exact mem_range_self _
        · rintro _ ⟨u, rfl⟩
          refine ⟨u, u.2, ?_⟩
          show γ (projIcc 0 1 zero_le_one (u : ℝ)) = γ u
          rw [projIcc_val]
      · intro s hs t ht h
        simp only [hq s hs, hq t ht] at h
        rcases hinj _ _ h with h | ⟨h, h'⟩ | ⟨h, h'⟩
        · exact Or.inl (congrArg Subtype.val h)
        · exact Or.inr (Or.inl ⟨congrArg Subtype.val h, congrArg Subtype.val h'⟩)
        · exact Or.inr (Or.inr ⟨congrArg Subtype.val h, congrArg Subtype.val h'⟩)
      · intro t ht htM
        simp only [hq t ht] at htM
        by_contra hne
        push Not at hne
        exact hint ⟨t, ht⟩ (fun h => hne.1 (congrArg Subtype.val h))
          (fun h => hne.2 (congrArg Subtype.val h)) htM
  choose q hqc hqi hqinj hqM using fun C : ↥𝒞 => key C.1 C.2
  have : Finite ↥𝒞 := hfin
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ↥𝒞
  refine ⟨n, fun i => q (e.symm i), fun i => hqc _, ?_, fun i => hqinj _, ?_, ?_⟩
  · rw [← hU]
    ext y
    simp only [mem_iUnion, mem_sUnion]
    constructor
    · rintro ⟨i, hy⟩
      rw [hqi] at hy
      exact ⟨_, (e.symm i).2, hy⟩
    · rintro ⟨C, hC', hy⟩
      refine ⟨e ⟨C, hC'⟩, ?_⟩
      rw [hqi, Equiv.symm_apply_apply]
      exact hy
  · intro i j hij s hs t ht h
    replace h : q (e.symm i) s = q (e.symm j) t := h
    have hne : ((e.symm i : ↥𝒞) : Set S) ≠ (e.symm j : ↥𝒞) := fun h' =>
      hij (e.symm.injective (Subtype.ext h'))
    have hyM : q (e.symm i) s ∈ M := by
      refine hmeet _ (e.symm i).2 _ (e.symm j).2 hne ⟨?_, ?_⟩
      · rw [← hqi (e.symm i)]
        exact mem_image_of_mem _ hs
      · rw [← hqi (e.symm j), h]
        exact mem_image_of_mem _ ht
    exact ⟨hqM _ s hs hyM, hqM _ t ht (by rw [← h]; exact hyM)⟩
  · intro i t ht htM
    rcases hqM _ t ⟨ht.1.le, ht.2.le⟩ htM with h | h
    · exact ht.1.ne' h
    · exact ht.2.ne h

end MarkedSurface
