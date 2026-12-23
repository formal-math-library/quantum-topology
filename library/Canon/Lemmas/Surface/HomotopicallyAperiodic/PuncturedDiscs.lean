/-
The punctured discs of a punctured surface and the compact part between them.
-/
import Canon.Lemmas.Surface.PuncturedBasis.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Punctured discs round the punctures

A punctured surface is a compact part and finitely many disjoint open sets, each inside a closed
embedded punctured disc.  A closed curve missing the compact part lies in one of the discs.

## Main results

* `Surface.IsPuncturedSurface.exists_isCompact_isClosedEmbedding`: the compact part.
-/

open Set Function Topology Metric

namespace Surface

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ}

/-- **The compact part.** Some compact set is missed by no closed curve that does not lie in a
closed embedded punctured disc. -/
theorem IsPuncturedSurface.exists_isCompact_isClosedEmbedding (hS : IsPuncturedSurface ι g n) :
    ∃ K : Set S, IsCompact K ∧ ∀ c : C(Circle, S), (∀ z, c z ∉ K) →
      ∃ f : ↥(closedBall (0 : ℂ) 1 \ {0}) → S, IsClosedEmbedding f ∧ ∀ z, c z ∈ range f := by
  have hι := hS.2.1
  have := hS.1.t2Space
  have := hS.1.compactSpace
  obtain ⟨D, hD, hdis, hrange⟩ := hS.exists_centred_discs
  let v : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  have hv : Continuous v := v.continuous
  -- the open discs
  let W : Fin n → Set Sbar := fun k => D k '' ball 0 1
  have hW : ∀ k, IsOpen (W k) := fun k => (hD k).isOpenMap _ isOpen_ball
  have hWdis : Pairwise fun i j => Disjoint (W i) (W j) := fun i j hij =>
    (hdis hij).mono (image_subset_range _ _) (image_subset_range _ _)
  have hC : IsClosed (⋃ k, W k)ᶜ := (isOpen_iUnion hW).isClosed_compl
  have hCι : (⋃ k, W k)ᶜ ⊆ range ι := by
    rw [compl_subset_comm, hrange, compl_compl]
    rintro _ ⟨k, rfl⟩
    exact mem_iUnion.2 ⟨k, 0, mem_ball_self one_pos, rfl⟩
  refine ⟨ι ⁻¹' (⋃ k, W k)ᶜ, hι.isInducing.isCompact_preimage' hC.isCompact hCι, fun c hc => ?_⟩
  -- the connected curve lies in one open disc
  have hsub : range (ι ∘ c) ⊆ ⋃ k, W k := range_subset_iff.2 fun z => not_not.1 (hc z)
  obtain ⟨k, hk⟩ := mem_iUnion.1 (hsub (mem_range_self 1))
  have hin : range (ι ∘ c) ⊆ W k := by
    refine (isPreconnected_range (hι.continuous.comp c.continuous)).subset_left_of_subset_union
      (hW k) (isOpen_iUnion fun j : {j // j ≠ k} => hW j) ?_ ?_ ⟨_, mem_range_self 1, hk⟩
    · exact disjoint_iUnion_right.2 fun j => hWdis (Ne.symm j.2)
    · refine hsub.trans (iUnion_subset fun j => ?_)
      by_cases hj : j = k
      · exact hj ▸ subset_union_left
      · exact fun x hx => Or.inr (mem_iUnion.2 ⟨⟨j, hj⟩, hx⟩)
  -- the closed disc without its centre
  have hne : ∀ z : ↥(closedBall (0 : ℂ) 1 \ {0}), D k (v z) ∈ range ι := fun z => by
    rw [hrange]
    rintro ⟨j, hj⟩
    obtain rfl : j = k := by
      by_contra hjk
      exact Set.disjoint_left.1 (hdis hjk) ⟨0, rfl⟩ ⟨_, hj.symm⟩
    exact z.2.2 (v.map_eq_zero_iff.1 ((hD j).injective hj).symm)
  choose f hf using hne
  have hcomp : ι ∘ f = fun z : ↥(closedBall (0 : ℂ) 1 \ {0}) => D k (v z) := funext hf
  have hfc : Continuous f :=
    hι.isInducing.continuous_iff.2 (hcomp ▸ (hD k).continuous.comp
      (hv.comp continuous_subtype_val))
  have hfe : IsEmbedding f := by
    refine IsEmbedding.of_comp hfc hι.continuous ?_
    rw [hcomp]
    exact (hD k).isEmbedding.comp (v.toHomeomorph.isEmbedding.comp IsEmbedding.subtypeVal)
  have hrf : range f = ι ⁻¹' (D k '' closedBall 0 1) := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨v z, by simpa using z.2.1, (hf z).symm⟩
    · rintro ⟨w, hw, hwx⟩
      have hw0 : v.symm w ≠ 0 := by
        intro h0
        have : w = 0 := by simpa using congrArg v h0
        have hx : ι x ∈ range ι := mem_range_self x
        rw [← hwx, this, hrange] at hx
        exact hx ⟨k, rfl⟩
      exact ⟨⟨v.symm w, by simpa using hw, hw0⟩, hι.injective ((hf _).trans (by simpa using hwx))⟩
  refine ⟨f, ⟨hfe, ?_⟩, fun z => hrf ▸ ?_⟩
  · rw [hrf]
    exact ((isCompact_closedBall 0 1).image (hD k).continuous).isClosed.preimage hι.continuous
  · exact image_mono ball_subset_closedBall (hin (mem_range_self z))

end Surface
