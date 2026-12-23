/-
Closed surfaces in orientable 3-manifolds: two-sided is the same as orientable.
-/
import Canon.Bridge.Proofs.Export.Waldhausen.Orientation
import Canon.Bridge.Proofs.Manifold.OrientableHalfSpace
import Canon.Bridge.Proofs.Manifold3.OrientableTwoSided
import Canon.Bridge.Proofs.Manifold3.TwoSided
import Canon.Lemmas.Manifold3.ClopenPiece
import Canon.Lemmas.NormalEfficiency.OrientedTypes
import Canon.Lemmas.TopManifold.Closed
import Canon.Lemmas.TopManifold.SubmanifoldBoundary

/-!
# Two-sided closed surfaces

A closed surface embedded in an orientable 3-manifold is two-sided exactly when it is orientable.
The manifold may have a boundary, which the surface misses, and need not be compact.  So projective
planes and Klein bottles are one-sided there.

## Main results

* `ComparisonTheorems.NormalEfficiency.isTwoSided_iff_nonempty_orientation`
* `ComparisonTheorems.NormalEfficiency.isTwoSided_iff_of_isClosedManifold`
-/

open Set Topology TopManifold

noncomputable section

namespace ComparisonTheorems.NormalEfficiency

variable {X : Type} [TopologicalSpace X] {F : Set X}

/-- A closed orientable surface in the interior of an orientable 3-manifold is two-sided. -/
theorem isTwoSided_of_orientation (hX : IsTopologicalManifold 3 X) (o : Orientation 3 X)
    (hFc : IsCompact F) (hF : IsProperSubmanifold 3 2 F) (hFX : Disjoint F (boundary 3 X))
    (oF : Orientation 2 F) : Manifold3.IsTwoSided F := by
  rcases isEmpty_or_nonempty F with hE | ⟨⟨x₀, hx₀⟩⟩
  · obtain rfl : F = ∅ := isEmpty_coe_sort.1 hE
    exact Manifold3.isTwoSided_empty
  let U : Set X := (boundary 3 X)ᶜ
  have hi : IsOpenEmbedding (Subtype.val : U → X) :=
    hX.isClosed_boundary.isOpen_compl.isOpenEmbedding_subtypeVal
  have hFU : F ⊆ U := fun x hx hb => disjoint_left.1 hFX hx hb
  have himg : (Subtype.val : U → X) '' (Subtype.val ⁻¹' F) = F := by
    rw [Subtype.image_preimage_coe, inter_eq_right.2 hFU]
  let e : (Subtype.val ⁻¹' F : Set U) ≃ₜ F :=
    (hi.isEmbedding.homeomorphImage _).trans (Homeomorph.setCongr himg)
  have : Nonempty U := ⟨⟨x₀, hFU hx₀⟩⟩
  have : Nonempty (Subtype.val ⁻¹' F : Set U) := ⟨e.symm ⟨x₀, hx₀⟩⟩
  have hXo := (Export.isOrientableManifold_of_orientation (by norm_num) hX o).of_isOpenEmbedding hi
  have hFo := Export.isOrientableManifold_of_orientation le_rfl (hF.isTopologicalManifold hX) oF
  rw [← himg]
  refine (Canon.isTwoSided_of_isOrientableManifold hXo ?_ ?_ (fun x hx => ?_)
    (hFo.of_isOpenEmbedding e.isOpenEmbedding)).toManifold3.image_of_isOpenEmbedding hi
  · refine eq_univ_of_forall fun x => ?_
    rw [Canon.OpenPartialHomeomorph.mem_manifoldInterior_iff
      (hi.toOpenPartialHomeomorph _) (mem_univ x), ← hX.compl_boundary_eq_other]
    exact x.2
  · exact isCompact_iff_compactSpace.2 (have := isCompact_iff_compactSpace.1 hFc
      e.symm.compactSpace)
  · obtain ⟨Φ, hxΦ, hΦ⟩ := (hF.hasFlatChartAt_iff_notMem_boundary hx).2 x.2
    refine ⟨(hi.toOpenPartialHomeomorph _).trans Φ, ⟨mem_univ x, hxΦ⟩, fun y hy => ?_⟩
    have hyΦ : (y : X) ∈ Φ.source := hy.2
    exact (mem_iff_of_image_source_inter_eq Φ hΦ hyΦ).trans (mem_coordPlane_three_two_iff _)

/-- **A closed surface embedded in an orientable 3-manifold is two-sided exactly when it is
orientable.** -/
theorem isTwoSided_iff_nonempty_orientation (hX : IsTopologicalManifold 3 X)
    (o : Nonempty (Orientation 3 X)) (hFc : IsCompact F) (hF : IsProperSubmanifold 3 2 F)
    (hFX : Disjoint F (boundary 3 X)) :
    Manifold3.IsTwoSided F ↔ Nonempty (Orientation 2 F) := by
  obtain ⟨o⟩ := o
  refine ⟨fun h => ?_, fun ⟨oF⟩ => isTwoSided_of_orientation hX o hFc hF hFX oF⟩
  have hF2 := hF.isTopologicalManifold hX
  obtain ⟨c, hc, -⟩ := h.toOther hX hF2
  rcases isEmpty_or_nonempty F with hE | hE
  · exact ⟨⟨fun x => hE.elim x, fun x => hE.elim x⟩⟩
  · exact Export.nonempty_orientation_of_isOrientableManifold
      (Canon.isOrientableManifold_two_of_prod_real hF2.toOther
        ((Export.isOrientableManifold_of_orientation (by norm_num) hX o).of_isOpenEmbedding
          (hc.comp ((Homeomorph.refl F).prodCongr
            (orderIsoIooNegOneOne ℝ).toHomeomorph).isOpenEmbedding)))

/-- **A closed surface embedded in an orientable 3-manifold is two-sided exactly when it is
orientable**, so projective planes and Klein bottles are one-sided there. -/
theorem isTwoSided_iff_of_isClosedManifold (hX : IsTopologicalManifold 3 X)
    (o : Nonempty (Orientation 3 X)) (hFc : IsClosedManifold 2 F) (hF : IsProperSubmanifold 3 2 F) :
    (Manifold3.IsTwoSided F ↔ Nonempty (Orientation 2 F)) ∧
      (Surface.IsProjectivePlane F ∨ Surface.IsNonorientableOfGenus F 2 →
        ¬Manifold3.IsTwoSided F) := by
  have := hFc.compactSpace
  have := hFc.t2Space
  have h := isTwoSided_iff_nonempty_orientation hX o (isCompact_iff_compactSpace.2 inferInstance) hF
    (disjoint_left.2 fun x hx hb => by
      have hb' := (hF.mem_boundary_subtype_iff ⟨x, hx⟩).2 hb
      rwa [hFc.boundary_eq_empty] at hb')
  refine ⟨h, fun hPK hF2 => ?_⟩
  obtain ⟨g, hg⟩ : ∃ g, Surface.IsNonorientableOfGenus F g := hPK.elim
    (fun hP => ⟨1, Checks.ClosedSurfaces.isNonorientableOfGenus_one_of_isProjectivePlane hP⟩)
    fun hK => ⟨2, hK⟩
  have : ConnectedSpace F := by
    obtain ⟨-, f, hf, -⟩ := hg
    have : ConnectedSpace (Metric.closedBall (0 : ℂ) 1) := isConnected_iff_connectedSpace.1
      ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩, (convex_closedBall 0 1).isPreconnected⟩
    exact hf.surjective.connectedSpace hf.continuous
  let _ := hFc.chartedSpace
  exact not_isNonorientableOfGenus_of_orientation (h.1 hF2) g hg

end ComparisonTheorems.NormalEfficiency
