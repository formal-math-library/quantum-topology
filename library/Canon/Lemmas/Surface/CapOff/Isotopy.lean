/-
Isotopies of circles moved into a capped surface.
-/
import Canon.FloerAnalysis.Moves
import Canon.Lemmas.Surface.CapOff.Curves
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Isotopies of circles in a capped surface

The tracks of an isotopy of circles over the unit interval fill a compact set.  Whenever a capped
surface holds that set, the isotopy is one on the capped surface and avoids every point of the cap:
the time is first reparametrised so that the whole family stays on the tracks.

## Main results

* `Surface.CapOff.exists_isCompact_isSmoothCircleIsotopy_comp`
-/

noncomputable section

open Set Topology Function
open scoped Manifold ContDiff

namespace Surface.CapOff

universe u

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- **An isotopy of circles lives on every capped surface that holds its tracks**, and there it
avoids each point of the cap. -/
theorem exists_isCompact_isSmoothCircleIsotopy_comp {n m : ℕ} {γ : Fin n → Circle → S}
    {γ' : Fin m → Circle → S}
    (h : FloerAnalysis.IsSmoothCircleIsotopy (∅ : Set S) γ γ') :
    ∃ K : Set S, IsCompact K ∧ (∀ i, range (γ i) ⊆ K) ∧ (∀ i, range (γ' i) ⊆ K) ∧
      ∀ {Y : Type u} [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] {L : Set S}
        {ι : OpenPartialHomeomorph S Y}, IsCapOff L ι → K ⊆ ι.source → ∀ b ∉ ι.target,
        FloerAnalysis.IsSmoothCircleIsotopy {b} (fun i => ι ∘ γ i) (fun i => ι ∘ γ' i) := by
  obtain ⟨F, hF, h0, h1, ht⟩ := h
  set K := ⋃ i, F i '' (Icc (0 : ℝ) 1 ×ˢ univ) with hKdef
  have htrack : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (range fun u => F i (t, u)) ⊆ K := by
    rintro i t htI _ ⟨u, rfl⟩
    exact mem_iUnion.2 ⟨i, (t, u), ⟨htI, mem_univ _⟩, rfl⟩
  refine ⟨K, isCompact_iUnion fun i => (isCompact_Icc.prod isCompact_univ).image (hF i).continuous,
    fun i => ?_, fun i => ?_, fun {Y} _ _ _ {L ι} hι hK b hb => ?_⟩
  · obtain ⟨j, hj⟩ := h0.symm.subset (mem_range_self (f := range ∘ γ) i)
    exact hj.symm.subset.trans (htrack j 0 (by simp))
  · obtain ⟨j, hj⟩ := h1.symm.subset (mem_range_self (f := range ∘ γ') i)
    exact hj.symm.subset.trans (htrack j 1 (by simp))
  set σ := Real.smoothTransition with hσdef
  have hσ : ∀ t, σ t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have hsrc : ∀ i t, (range fun u => F i (σ t, u)) ⊆ ι.source := fun i t =>
    (htrack i _ (hσ t)).trans hK
  refine ⟨fun i q => ι (F i (σ q.1, q.2)), fun i => ?_, ?_, ?_, fun t _ => ⟨fun i => ⟨?_, ?_⟩, ?_⟩⟩
  · exact hι.contMDiffOn.1.comp_contMDiff
      ((hF i).comp ((Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).prodMk
        contMDiff_snd)) fun q => hsrc i q.1 (mem_range_self q.2)
  · simp only [hσdef, Real.smoothTransition.zero]
    have h' := congrArg (fun A => (fun s => ι '' s) '' A) h0
    simpa only [← range_comp, Function.comp_def] using h'
  · simp only [hσdef, Real.smoothTransition.one]
    have h' := congrArg (fun A => (fun s => ι '' s) '' A) h1
    simpa only [← range_comp, Function.comp_def] using h'
  · exact hι.isSmoothEmbedding_comp ((ht _ (hσ t)).1 i).1 (hsrc i t)
  · rw [disjoint_singleton_right]
    rintro ⟨u, rfl⟩
    exact hb (ι.map_source (hsrc i t (mem_range_self u)))
  · intro i j hij
    refine disjoint_left.2 ?_
    rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
    exact disjoint_left.1 ((ht _ (hσ t)).2 hij) (mem_range_self u)
      ⟨v, ι.injOn (hsrc j t (mem_range_self v)) (hsrc i t (mem_range_self u)) hv⟩

end Surface.CapOff
