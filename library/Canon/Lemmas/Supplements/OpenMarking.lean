/-
Bundles marked by one submanifold are isomorphic over the marked region.
-/
import Canon.Lemmas.GaugeAnalysis.Marking.OpenPart
import Canon.Lemmas.GaugeAnalysis.MarkedExamples.Compatible
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.MarkedUnique

/-!
# Bundles marked by one submanifold

Two bundles over a bifold with lifts to `SU(2)` off one submanifold `w`, of monodromy `-1` around
it, are isomorphic over the marked region, together with the lifts: in dimension at most three, and
in dimension four if no component of the region is compact.

## Main results

* `Supplements.exists_isBundleIso_openLift`: the isomorphism.
-/

open scoped Manifold ContDiff
open Set Module TopologicalSpace InstantonWeb GaugeAnalysis GaugeAnalysis.Marking FurtherTheorems.DottedFoams

namespace Supplements

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M] {S : Set M}
  {A : BifoldAtlas n I M S} {P Q : BifoldBundle A} {R U w : Set M}

/-- **Bundles marked by one submanifold are isomorphic** over the marked region `O = U \ S`,
together with the lifts, in dimension at most three, and in dimension four if no part of `O` but the
empty one is compact and open. -/
theorem exists_isBundleIso_openLift (hE : finrank ℝ E < 4 ∨
      finrank ℝ E = 4 ∧ ∀ K ⊆ U \ S, IsCompact K → IsOpen K → K = ∅)
    {L : SpinLift P R} {L' : SpinLift Q R} (h : L.IsMarking U w) (h' : L'.IsMarking U w)
    {O : Opens M} (hO : Disjoint (O : Set M) S) (hOU : (O : Set M) = U \ S) :
    ∃ τ, (openBundle hO P).IsBundleIso (openBundle hO Q) τ ∧
      (openLift hO L).IsCompatible (openLift hO L') (((↑) : O → M) ⁻¹' R) τ := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  have := O.isOpen.locallyCompactSpace
  have h₁ := isMarking_openLift h hO (hOU.subset.trans sdiff_subset)
  have hw : ∀ m ∈ ((↑) : O → M) ⁻¹' w, IsCodimTwoAt n (univ \ ∅) (((↑) : O → M) ⁻¹' w) m :=
    fun m hm => (h₁.2 m ⟨⟨hm, trivial⟩, notMem_empty m⟩).1
  refine exists_isBundleIso_of_isMarking (F := Coord (n - 2))
    (hE.imp_right fun h => ⟨h.1, fun K hK hKo => image_eq_empty.1 (h.2 _
      ((Subtype.coe_image_subset (O : Set M) K).trans hOU.subset)
        (hK.image continuous_subtype_val) (O.isOpen.isOpenMap_subtype_val K hKo))⟩)
    ⟨?_⟩ (fun m hm => ?_) h₁ (isMarking_openLift h' hO (hOU.subset.trans sdiff_subset))
  · have hR := (MarkedExamples.isOpen_range L).preimage (continuous_subtype_val (p := (· ∈ O)))
    rwa [h₁.1, empty_union, ← compl_eq_univ_sdiff] at hR
  · obtain ⟨k, hk, -⟩ := (hw m hm).2
    exact isLocallyStraight_of_isCodimTwoAt (fun m hm => ⟨_, hw m hm⟩) (by simp; omega) m hm

end Supplements
