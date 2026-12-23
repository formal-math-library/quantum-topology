/-
Cut-off functions of compact sets.
-/
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# Cut-off functions of compact sets

In a Hausdorff manifold, which need not be σ-compact, each compact set has smooth cut-off functions
with compact support in a given neighbourhood.

## Main result

* `Manifold.exists_contMDiff_eq_one_nhdsSet`: the cut-off functions.
-/

open Filter Function Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Cut-off functions** of compact sets. -/
theorem exists_contMDiff_eq_one_nhdsSet {K U : Set M} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) : ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ U ∧
      (∀ᶠ x in 𝓝ˢ K, f x = 1) ∧ ∀ x, f x ∈ Icc (0 : ℝ) 1 := by
  refine hK.induction_on (p := fun K => ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧ HasCompactSupport f ∧
    tsupport f ⊆ U ∧ (∀ᶠ x in 𝓝ˢ K, f x = 1) ∧ ∀ x, f x ∈ Icc (0 : ℝ) 1) ?_ ?_ ?_ fun x hx => ?_
  · exact ⟨fun _ => 0, contMDiff_const, .zero, by simp [tsupport], by simp, by simp⟩
  · exact fun s t hst ⟨f, h1, h2, h3, h4, h5⟩ =>
      ⟨f, h1, h2, h3, h4.filter_mono (nhdsSet_mono hst), h5⟩
  · rintro s t ⟨f, f1, f2, f3, f4, f5⟩ ⟨g, g1, g2, g3, g4, g5⟩
    have h1 : tsupport (fun x => f x + (1 - f x) * g x) ⊆ tsupport f ∪ tsupport g := by
      refine closure_minimal (fun x hx => ?_) ((isClosed_tsupport f).union (isClosed_tsupport g))
      by_contra h
      rw [mem_union, not_or] at h
      have h2 := image_eq_zero_of_notMem_tsupport h.1
      exact hx (by simp [h2, image_eq_zero_of_notMem_tsupport h.2])
    refine ⟨fun x => f x + (1 - f x) * g x, f1.add ((contMDiff_const.sub f1).mul g1),
      (f2.union g2).of_isClosed_subset (isClosed_tsupport _) h1, h1.trans (union_subset f3 g3), ?_,
      fun x => ?_⟩
    · rw [nhdsSet_union]
      exact eventually_sup.2 ⟨f4.mono fun x hx => by simp [hx], g4.mono fun x hx => by simp [hx]⟩
    · obtain ⟨h2, h3⟩ := f5 x
      obtain ⟨h4, h5⟩ := g5 x
      constructor <;> nlinarith
  · obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.1
      (hU.mem_nhds (hKU hx))
    refine ⟨interior {y | f y = 1}, mem_nhdsWithin_of_mem_nhds
      (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 f.eventuallyEq_one)), f, f.contMDiff,
      f.hasCompactSupport, hf, ?_, fun y => ⟨f.nonneg, f.le_one⟩⟩
    exact mem_nhdsSet_iff_forall.2 fun y hy => mem_interior_iff_mem_nhds.1 hy

end Manifold
