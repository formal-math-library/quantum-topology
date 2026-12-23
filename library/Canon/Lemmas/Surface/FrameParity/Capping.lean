/-
Embedding a compact orientable surface in a closed one with discs as complement.
-/
import Canon.Lemmas.FloerApplications.Contact.BandedDisc.Type
import Canon.Lemmas.Surface.BorderedClassification
import Canon.Lemmas.Surface.FrameParity.DiscComplement
import Canon.Lemmas.Surface.FrameParity.FormalImmersion
import Canon.Lemmas.Surface.StandardSmooth

/-!
# Capping a compact orientable surface

A compact connected orientable surface embeds smoothly in a standard closed surface of `ℝ³` as the
complement of disjoint open discs.

## Main definitions and results

* `Surface.standardImmersion g`: the standard surface as a formal immersion.
* `Surface.exists_capping`: the embedding.
-/

open Set Function Metric Topology Manifold
open scoped ContDiff

noncomputable section

namespace Surface

/-- The standard surface of genus `g` with its embedding in `ℝ³`, as a formal immersion. -/
def standardImmersion (g : ℕ) : FormalImmersion (𝓡 2) (standard g) :=
  .ofImmersion (contMDiff_standard_val g) (continuous_standardNormal g)
    (injective_mfderiv_standard_val g) (standardNormal_notMem_range g)

/-- A compact connected orientable surface is the complement of disjoint smooth open discs in a
standard closed surface. -/
theorem exists_capping {F : Type} [TopologicalSpace F] [T2Space F] [CompactSpace F]
    [ConnectedSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
    (hF : IsOrientableB (𝓡∂ 2) F) :
    ∃ (g m : ℕ) (D : Fin m → OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (standard g))
      (e : F → standard g),
      ((∀ i, (D i).source = univ ∧ ContMDiff (𝓡 2) (𝓡 2) ∞ (D i) ∧
        ContMDiffOn (𝓡 2) (𝓡 2) ∞ (D i).symm (D i).target) ∧
        Pairwise fun i j => Disjoint (range (D i)) (range (D j))) ∧
      ContMDiff (𝓡∂ 2) (𝓡 2) ∞ e ∧ (∀ x, Injective (mfderiv (𝓡∂ 2) (𝓡 2) e x)) ∧
      IsEmbedding e ∧ range e = (⋃ i, D i '' ball 0 1)ᶜ ∧
      ∀ x, (𝓡∂ 2).IsBoundaryPoint x ↔ e x ∈ ⋃ i, D i '' sphere 0 1 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨by simp⟩
  obtain ⟨o⟩ := hF
  obtain ⟨g, hg⟩ := FarFloer.Contact.exists_isOfType_of_orientation o
  have hg' := hg
  obtain ⟨D₀, -, hD₀, hd₀, -⟩ := hg'
  obtain ⟨D, hD, hd⟩ := exists_planes (p := fun i => D₀ i 0) fun i j hij => by
    by_contra h
    exact disjoint_left.1 (hd₀ h) ⟨0, by simp, rfl⟩ ⟨0, by simp, hij.symm⟩
  obtain ⟨cs, hm, hval, hbij, hb⟩ := exists_isManifold_compl_balls hD hd
  have hK : IsOfType ↥(⋃ i, D i '' ball 0 1)ᶜ g
      (Nat.card (ConnectedComponents ((𝓡∂ 2).boundary F))) 0 :=
    ⟨fun i => D i, ∅, fun i => (D i).isOpenEmbedding (hD i).1,
      fun i j hij => (hd hij).mono (image_subset_range _ _) (image_subset_range _ _), by simp,
      Finset.card_empty, ⟨Homeomorph.setCongr (by simp)⟩⟩
  obtain ⟨o'⟩ := ((standardImmersion g).comap hval fun x => (hbij x).1).isOrientable
  obtain ⟨Φ, -⟩ := exists_diffeomorph_of_isOfType_bordered o o' hg hK
  refine ⟨g, _, D, fun x => Φ x, ⟨hD, hd⟩, hval.comp Φ.contMDiff, fun x => ?_,
    IsEmbedding.subtypeVal.comp Φ.toHomeomorph.isEmbedding, ?_, fun x => ?_⟩
  · have h := mfderiv_comp x (hval.mdifferentiableAt (by simp))
      (Φ.contMDiff.mdifferentiableAt (x := x) (by simp))
    rw [show (fun x => (Φ x : standard g)) = Subtype.val ∘ Φ from rfl, h]
    exact (hbij _).1.comp ((Φ.isLocalDiffeomorph x).bijective_mfderiv (by simp)).1
  · exact (Φ.toHomeomorph.surjective.range_comp Subtype.val).trans Subtype.range_coe
  · rw [← hb, ← (Φ.isLocalDiffeomorph x).isBoundaryPoint_iff (by simp)]

end Surface
