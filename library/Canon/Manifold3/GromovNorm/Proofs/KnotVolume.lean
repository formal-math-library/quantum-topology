/-
The volume of a knot complement and its simplicial volume.
-/
import Canon.Bridge.Proofs.JSJ.Decompositions
import Canon.Lemmas.Knot.TubeExistenceCompact
import Canon.Lemmas.Manifold3.HyperbolicPieces
import Canon.Lemmas.NormalSurfaces.CutAlongCollar
import Canon.Manifold3.GeometricDecomposition.Proofs.OpenInterior
import Canon.Manifold3.GeometricDecomposition.Proofs.SeifertPiece
import Canon.Manifold3.GromovNorm.Proofs.KnotPieces

/-!
# The volume of a knot complement

The sum of the volumes of the hyperbolic pieces of a knot complement is `v₃` times the simplicial
volume of the knot exterior, and `v₃` times the simplicial volume of the open complement.

## Main results

* `RefinedNotions.jsjVolume_complement_eq`: the exterior.
* `RefinedNotions.jsjVolume_complement_eq_openSimplicialVolume`: the open complement.
-/

noncomputable section

open Set Topology Metric NormalSurfaces Manifold3 TopManifold
open scoped Manifold ContDiff ENNReal

namespace RefinedNotions

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- A finite sum of finite extended numbers, as a real number. -/
private theorem tsum_coe_eq_ofReal_finsum {α : Type*} {B : Set α} (hB : B.Finite) {F : α → ℝ≥0∞}
    (hF : ∀ a ∈ B, F a ≠ ⊤) : ∑' a : B, F a = ENNReal.ofReal (∑ᶠ a ∈ B, (F a).toReal) := by
  lift B to Finset α using hB
  rw [Finset.tsum_subtype', finsum_mem_coe_finset, ← ENNReal.toReal_sum hF,
    ENNReal.ofReal_toReal (ENNReal.sum_ne_top.2 hF)]

/-- The exterior of a knot with Seifert fibred complement is Seifert fibred. -/
theorem nonempty_seifertFibration_exterior (T : Knot.Tube K)
    (F : SeifertFibration ↥(TopManifold.boundary 3 ↥T.exterior)ᶜ) :
    Nonempty (SeifertFibration ↥T.exterior) := by
  by_cases hU : Canon.IsUnknotInSphere K.carrier
  · exact GromovThurston.nonempty_seifertFibration_exterior_of_isUnknot T hU
  obtain ⟨cs, hM, hor⟩ := GromovThurston.exists_orientable_smoothStructure_exterior T
  have : CompactSpace ↥T.exterior := isCompact_iff_compactSpace.1 T.isCompact_exterior
  have := T.connectedSpace_exterior_link
  exact SeifertInterior.nonempty_seifertFibration
    (TorusUniqueness.isToralPiece_of_torus_boundary hor
      T.isIrreducible_exterior_other.toManifold3 T.nonempty_homeomorph_boundary_exterior
      (T.isPi1Injective_boundary_exterior_of_not_isUnknot hU)).isBorderedPiece
    (GromovThurston.isOrientableManifold_exterior T)
    (F.map (Homeomorph.setCongr T.isTopologicalManifold_exterior.compl_boundary_eq_other))

/-- **The volume of a knot complement** is `v₃` times the simplicial volume of the exterior. -/
theorem jsjVolume_complement_eq (hE : K.IsCompactComplement E)
    (μ : ROrientation ℤ 3 ↥(TopManifold.boundary 3 ↥E)ᶜ) :
    jsjVolume ↥K.complement = ENNReal.ofReal (Hyperbolic.v3 * simplicialVolume μ) := by
  obtain ⟨hcpt, -, -, -, ⟨cs, hM, -⟩, -, hform⟩ :=
    simplicialVolume_knotExterior_eq_sum_volume_proved K E hE
  obtain ⟨T, rfl⟩ := id hE
  obtain ⟨⟨𝒯, h𝒯⟩, -, hsum⟩ := hform
  have := T.connectedSpace_exterior_link
  have hfin := TorusFamily.finite h𝒯.1
  have hdis := TorusFamily.pairwiseDisjoint h𝒯.1
  have hinc := fun S (hS : S ∈ 𝒯) => TorusFamily.isIncompressibleTorus_of_mem h𝒯.1 hS
  obtain ⟨c, hc, h0, hcl, -⟩ := TorusFamily.exists_closed_band h𝒯.1
  have hN := isCutAlong_of_collar hc h0 hcl
  have hint : range c ⊆ (𝓡∂ 3).interior ↥T.exterior := range_subset_iff.2 fun p => by
    rw [← ModelWithCorners.compl_boundary, ← Canon.manifoldBoundary_eq_boundary]
    exact fun hp => hp (TorusUniqueness.collar_mem_interior hfin hdis hinc hc p)
  obtain ⟨-, hfinP, hvol⟩ := hsum μ 𝒯 _ h𝒯 hN
  obtain ⟨g⟩ := T.nonempty_complement_homeomorph_interior_exterior
  let h : ↥(TopManifold.boundary 3 ↥T.exterior)ᶜ ≃ₜ ↥K.complement :=
    (T.isOpenEmbedding_interior_exterior.isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (T.range_interior_exterior.trans T.interior_exterior.symm))).trans g.symm
  let f : ↥K.complement → ↥T.exterior := fun x => h.symm x
  have hf : IsOpenEmbedding f := (isClosed_boundary_of_forall_exists_chart fun x =>
    T.isTopologicalManifold_exterior.exists_halfSpace_chart x
      ).isOpen_compl.isOpenEmbedding_subtypeVal.comp h.symm.isOpenEmbedding
  have hr : range f = (TopManifold.boundary 3 ↥T.exterior)ᶜ := by
    rw [show f = Subtype.val ∘ h.symm from rfl, range_comp, h.symm.surjective.range_eq, image_univ,
      Subtype.range_coe]
  have hgeo := isGeometricDecomposition_preimage hfin hdis hinc hc h0 hint hf hr fun y hy =>
    GromovThurston.exterior_piece_kind T (fun P _ _ _ _ _ _ _ =>
      homeomorph_torusProduct_or_kleinBundle_or_carriesFiniteVolumeStructure_proved P) h𝒯.1 hN hy
  have htsum := tsum_volume_hyperbolicPieces_preimage hfin hdis hinc hc h0 hint hf hr
  have hb := K.boundary_complement_eq_empty
  have hor' := K.isOrientableManifold_complement
  have := Knot.Link.pathConnectedSpace_complement_knot K
  by_cases hns : Canon.IsSeifertFibred ↥K.complement
  · obtain ⟨F⟩ : Nonempty (SeifertFibration ↥K.complement) :=
      hns.2.choose_spec.nonempty_seifertFibration K.isOrientableManifold3_complement
    obtain ⟨F'⟩ := nonempty_seifertFibration_exterior T (F.map h.symm)
    rw [(simplicialVolume_eq_zero_of_seifertFibration_proved F' μ).2.2, mul_zero,
      ENNReal.ofReal_zero]
    have := K.locallyConnectedSpace_complement
    refine iInf_minimal_tsum_eq_zero_of_seifertFibration ⟨F⟩
      (fun P => ∃ S : Hyperbolic.CompleteStructure
        ↥(P \ TopManifold.boundary 3 ↥K.complement), S.volume < ⊤)
      (fun P => Hyperbolic.volume ↥(P \ TopManifold.boundary 3 ↥K.complement)) fun hV => ?_
    obtain ⟨v, hv⟩ := (exists_completeStructure_iff hb).1 hV
    exact hv.not_isSeifertFibred (hns.of_homeomorph (Homeomorph.Set.univ _).symm)
  · have hsumV : jsjVolume ↥K.complement =
        ∑' P : hyperbolicPieces (preimage f '' 𝒯), Hyperbolic.volume ↥P.1 := by
      obtain ⟨U, -, hU⟩ := hgeo.exists_minimal_subset
      rw [jsjVolume_eq_iInf hb]
      exact le_antisymm (iInf₂_le_of_le U hU (hU.1.tsum_volume_eq hgeo hb hor' hns).le)
        (le_iInf₂ fun V hV => (hV.1.tsum_volume_eq hgeo hb hor' hns).ge)
    rw [hsumV, htsum, hvol, ← mul_assoc, mul_one_div_cancel GromovThurston.v3_pos.ne', one_mul]
    refine tsum_coe_eq_ofReal_finsum (F := fun P : Set ↥T.exterior =>
      Hyperbolic.volume ↥(TopManifold.boundary 3 ↥P)ᶜ) (hfinP.subset fun P hP => hP.1) ?_
    rintro P ⟨-, H, hH⟩
    exact ne_top_of_le_ne_top hH (iInf_le _ H)

/-- **The volume of a knot complement** is `v₃` times the simplicial volume of the open
complement. -/
theorem jsjVolume_complement_eq_openSimplicialVolume (ν : ROrientation ℤ (2 + 1) ↥K.complement) :
    jsjVolume ↥K.complement = ENNReal.ofReal Hyperbolic.v3 * openSimplicialVolume ν := by
  obtain ⟨T⟩ := K.nonempty_tube_of_compactSpace (Manifold.sphereOrientation 3)
  have hE : K.IsCompactComplement T.exterior := ⟨T, rfl⟩
  obtain ⟨-, -, -, ⟨μ⟩, -, hν, -⟩ := simplicialVolume_knotExterior_eq_sum_volume_proved K _ hE
  rw [jsjVolume_complement_eq hE μ, ENNReal.ofReal_mul GromovThurston.v3_pos.le, hν μ ν]

end RefinedNotions

end
