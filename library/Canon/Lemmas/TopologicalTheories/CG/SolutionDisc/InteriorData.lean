/-
The plane of a slice disc in the interior of a filling.
-/
import Canon.Lemmas.Manifold3.ClopenPiece
import Canon.Lemmas.TopManifold.FullDimensionClopen
import Canon.Lemmas.TopManifold.SliceDiscBasic

/-!
# The interior of a filling with a slice disc

A slice disc meets the interior in a closed flat plane.

## Main results

* `FarTopology.CG.exists_interiorPlane`: the plane.
-/

open CategoryTheory AlgebraicTopology Set Metric Topology Function TopManifold

noncomputable section

namespace FarTopology.CG

variable {Q : Type} [TopologicalSpace Q] {D K : Set Q}

/-- **The interior of a slice disc is a closed flat plane of the interior.** -/
theorem exists_interiorPlane [T2Space Q] (hD : IsSliceDisc D K) :
    ∃ f : ℝ × ℝ → ↥(boundary 4 Q)ᶜ, IsClosedEmbedding f ∧
      range f = Subtype.val ⁻¹' D ∧
      (IsOpen (boundary 4 Q)ᶜ → ∀ q, HasFlatChartAt 4 2 (range f) (f q)) := by
  have hKb := hD.boundary_eq_inter_boundary
  obtain ⟨hprop, d, hd⟩ := id hD
  have hmem : ∀ p, ((d p : D) : Q) ∈ boundary 4 Q ↔ ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    intro p
    constructor
    · intro hp
      obtain ⟨q, hq, hqe⟩ := hd.superset (hKb.superset ⟨(d p).2, hp⟩)
      exact d.injective (Subtype.ext hqe) ▸ hq
    · exact fun hp => (hKb.subset (hd.subset ⟨p, hp, rfl⟩)).2
  let ψ : ℝ × ℝ ≃ₜ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ((Complex.equivRealProdCLM.toHomeomorph.symm.trans
      Complex.orthonormalBasisOneI.repr.toHomeomorph)).trans Homeomorph.unitBall
  let inc : ball (0 : EuclideanSpace ℝ (Fin 2)) 1 → closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    Set.inclusion ball_subset_closedBall
  have hinc : ∀ y, (inc y : EuclideanSpace ℝ (Fin 2)) = y := fun _ => rfl
  have hint : ∀ q, ((d (inc (ψ q)) : D) : Q) ∈ (boundary 4 Q)ᶜ := fun q h => by
    have h₁ := (hmem (inc (ψ q))).1 h
    rw [hinc] at h₁
    exact (mem_ball_zero_iff.1 (ψ q).2).ne h₁
  have hemb : IsEmbedding fun q => ((d (inc (ψ q)) : D) : Q) :=
    IsEmbedding.subtypeVal.comp (d.isEmbedding.comp
      ((IsEmbedding.inclusion ball_subset_closedBall).comp ψ.isEmbedding))
  let f : ℝ × ℝ → ↥(boundary 4 Q)ᶜ := fun q => ⟨_, hint q⟩
  have hrange : range f = Subtype.val ⁻¹' D := by
    ext x
    refine ⟨fun ⟨q, hq⟩ => hq ▸ (d (inc (ψ q))).2, fun hx => ?_⟩
    have hlt : ‖(d.symm ⟨x.1, hx⟩ : EuclideanSpace ℝ (Fin 2))‖ < 1 := by
      refine lt_of_le_of_ne (mem_closedBall_zero_iff.1 (d.symm ⟨x.1, hx⟩).2) fun h => x.2 ?_
      have := (hmem _).2 h
      rwa [Homeomorph.apply_symm_apply] at this
    refine ⟨ψ.symm ⟨_, mem_ball_zero_iff.2 hlt⟩, Subtype.ext ?_⟩
    show ((d (inc (ψ (ψ.symm _))) : D) : Q) = x
    rw [Homeomorph.apply_symm_apply]
    exact congrArg Subtype.val (d.apply_symm_apply ⟨x.1, hx⟩)
  refine ⟨f, ⟨hemb.codRestrict _ hint, ?_⟩, hrange, fun hopen q => ?_⟩
  · rw [hrange]
    exact hprop.2.1.preimage continuous_subtype_val
  · have hxD : ((d (inc (ψ q)) : D) : Q) ∈ D := (d _).2
    have hxK : ((d (inc (ψ q)) : D) : Q) ∉ K := fun h => hint q (hKb.subset h).2
    rw [hrange]
    refine HasFlatChartAt.of_image_of_isOpenEmbedding hopen.isOpenEmbedding_subtypeVal ?_
    refine ((hD.notMem_boundary_iff_hasFlatChartAt hxD).1 hxK).of_inter_eq hopen (hint q) ?_
    rw [Subtype.image_preimage_coe, inter_comm (boundary 4 Q)ᶜ, inter_assoc, inter_self]

end FarTopology.CG
