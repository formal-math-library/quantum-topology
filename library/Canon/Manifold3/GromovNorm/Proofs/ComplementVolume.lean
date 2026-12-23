/-
The volume of a knot complement is `v₃` times its simplicial volume.
-/
import Canon.Bridge.Proofs.JSJ.Complement
import Canon.Bridge.Proofs.Knot.TorusKnotTypes
import Canon.Lemmas.Knot.TubeExistenceCompact
import Canon.Lemmas.Manifold3.HyperbolicPieces
import Canon.Lemmas.FurtherTheorems.GraphKnot.FibredExterior
import Canon.Manifold3.GromovNorm.Proofs.ComplementVolume.Interior
import Canon.Manifold3.GromovNorm.Proofs.KnotPieces
import Canon.Manifold3.SeifertFibred.Proofs

/-!
# The volume and the simplicial volume of a knot complement

The volume conjecture is about `v₃` times the simplicial volume of a knot complement.  In the
library its right-hand side is `Manifold3.jsjVolume`, the sum of the hyperbolic volumes of the
hyperbolic pieces of the torus decomposition.  The two numbers agree for every knot of the 3-sphere.

## Main results

* `Manifold3.jsjVolume_complement_eq_v3_mul_openSimplicialVolume`: the complement.
* `Manifold3.jsjVolume_complement_eq_v3_mul_simplicialVolume`: the same for a compact complement.
-/

noncomputable section

open Set Topology NormalSurfaces Metric TopManifold
open scoped Manifold ENNReal ContDiff

namespace Manifold3

/-- A sum of finitely many finite volumes. -/
theorem tsum_volume_eq_ofReal_finsum {M : Type*} [TopologicalSpace M] {A : Set (Set M)}
    (hA : A.Finite) (f : Set M → ℝ≥0∞) (hf : ∀ P ∈ A, f P ≠ ⊤) :
    ∑' P : A, f P = ENNReal.ofReal (∑ᶠ P ∈ A, (f P).toReal) := by
  have := hA.fintype
  rw [finsum_mem_eq_toFinset_sum, ENNReal.ofReal_sum_of_nonneg fun _ _ => ENNReal.toReal_nonneg,
    tsum_fintype, Finset.sum_congr rfl fun P hP => ENNReal.ofReal_toReal (hf P (mem_toFinset.1 hP))]
  exact Finset.sum_subtype _ (fun P => mem_toFinset) f |>.symm

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The complement of a knot is the interior of its exterior. -/
theorem nonempty_interior_exterior_homeomorph (T : Knot.Tube K) :
    Nonempty (↥(TopManifold.boundary 3 ↥T.exterior)ᶜ ≃ₜ ↥K.complement) := by
  obtain ⟨f⟩ := T.nonempty_complement_homeomorph_interior_exterior
  exact ⟨(T.isOpenEmbedding_interior_exterior.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (T.range_interior_exterior.trans T.interior_exterior.symm))).trans f.symm⟩

/-- If the complement of a knot is not Seifert fibred, its volume is `v₃` times the simplicial
volume of the exterior. -/
theorem jsjVolume_complement_of_isEmpty_seifertFibration (T : Knot.Tube K)
    (hns : IsEmpty (SeifertFibration ↥K.complement))
    (μ : ROrientation ℤ 3 ↥(TopManifold.boundary 3 ↥T.exterior)ᶜ) :
    jsjVolume ↥K.complement = ENNReal.ofReal (Hyperbolic.v3 * simplicialVolume μ) := by
  obtain ⟨hcomp, -, -, -, ⟨cs, hs, hor⟩, -, h⟩ :=
    simplicialVolume_knotExterior_eq_sum_volume_proved K T.exterior ⟨T, rfl⟩
  obtain ⟨⟨𝒯, h𝒯⟩, -, hsum⟩ := h
  have hdec := h𝒯.prop
  obtain ⟨-, -, -, N, hN, -⟩ := id hdec
  obtain ⟨-, hpfin, hμ⟩ := hsum μ 𝒯 N h𝒯 hN
  have hkind := fun (x : ↥T.exterior) (hx : x ∈ N) => GromovThurston.exterior_piece_kind T
    (fun P _ _ _ _ _ _ _ =>
      homeomorph_torusProduct_or_kleinBundle_or_carriesFiniteVolumeStructure_proved P) hdec hN hx
  obtain ⟨c, hc, h0, -, rfl⟩ := hN
  have hfin := TorusFamily.finite hdec
  have hd := TorusFamily.pairwiseDisjoint hdec
  have hinc := fun S (hS : S ∈ 𝒯) => TorusFamily.isIncompressibleTorus_of_mem hdec hS
  have hint : range c ⊆ (𝓡∂ 3).interior ↥T.exterior := range_subset_iff.2 fun p => by
    rw [← ModelWithCorners.compl_boundary, ← Canon.manifoldBoundary_eq_boundary]
    exact fun hp => hp (TorusUniqueness.collar_mem_interior hfin hd hinc hc p)
  obtain ⟨e⟩ := nonempty_interior_exterior_homeomorph T
  have hcl : IsClosed (TopManifold.boundary 3 ↥T.exterior) :=
    isClosed_boundary_of_forall_exists_chart fun y =>
      T.isTopologicalManifold_exterior.exists_halfSpace_chart y
  let i : ↥K.complement → ↥T.exterior := Subtype.val ∘ e.symm
  have hi : IsOpenEmbedding i := hcl.isOpen_compl.isOpenEmbedding_subtypeVal.comp
    e.symm.isOpenEmbedding
  have hr : range i = (TopManifold.boundary 3 ↥T.exterior)ᶜ := by
    rw [range_comp, e.symm.surjective.range_eq, image_univ, Subtype.range_coe]
  have hb := K.boundary_complement_eq_empty
  have hgeo := OpenPieces.isGeometricDecomposition_interiorFamily hfin hd hinc hc h0 hint hi hr
    K.isTopologicalManifold_complement hb fun y hy =>
      (hkind y hy).imp id fun ⟨S, hS⟩ => ⟨S, hS.lt_top⟩
  have := Knot.Link.pathConnectedSpace_complement_knot K
  have hor : Canon.IsOrientableManifold 3 ↥K.complement := by
    obtain ⟨_, _, _, _, ho⟩ := K.isOrientableManifold3_complement
    exact Bridge.isOrientableManifold_of_isOrientableB_halfSpace ho
  have hsum : ∑' P : OpenPieces.hyperbolicCutPieces c,
      Hyperbolic.volume ↥(TopManifold.boundary 3 ↥P.1)ᶜ =
        ENNReal.ofReal (Hyperbolic.v3 * simplicialVolume μ) := by
    refine (tsum_volume_eq_ofReal_finsum (hpfin.subset fun P hP => hP.1)
      (fun P => Hyperbolic.volume ↥(TopManifold.boundary 3 ↥P)ᶜ) ?_).trans ?_
    · rintro P ⟨-, S, hS⟩
      exact ((iInf_le _ S).trans_lt hS.lt_top).ne
    · rw [hμ, ← mul_assoc, mul_one_div_cancel GromovThurston.v3_pos.ne', one_mul]
      rfl
  have hall : ∀ U : Set (Set ↥K.complement), IsGeometricDecomposition U →
      ∑' P : hyperbolicPieces U, Hyperbolic.volume ↥P.1 =
        ENNReal.ofReal (Hyperbolic.v3 * simplicialVolume μ) := fun U hU =>
    (hU.tsum_volume_eq hgeo hb hor fun ⟨_, _, hF⟩ => hns.false
      (hF.nonempty_seifertFibration K.isOrientableManifold3_complement).some).trans
        ((OpenPieces.tsum_volume_interiorFamily hfin hd hinc hc h0 hint hi hr hb).trans hsum)
  obtain ⟨𝒯', -, h𝒯'⟩ := hgeo.exists_minimal_subset
  rw [jsjVolume_eq_iInf hb]
  exact le_antisymm (iInf₂_le_of_le 𝒯' h𝒯' (hall 𝒯' h𝒯'.1).le)
    (le_iInf₂ fun U hU => (hall U hU.1).ge)

/-- If the complement of a knot is Seifert fibred, its volume is zero. -/
theorem jsjVolume_complement_eq_zero (h : Nonempty (SeifertFibration ↥K.complement)) :
    jsjVolume ↥K.complement = 0 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have := Knot.locallyConnectedSpace_opens_sphere K.complement
  have := Knot.Link.pathConnectedSpace_complement_knot K
  have hor : Canon.IsOrientableManifold 3 ↥K.complement := by
    obtain ⟨_, _, _, _, ho⟩ := K.isOrientableManifold3_complement
    exact Bridge.isOrientableManifold_of_isOrientableB_halfSpace ho
  unfold jsjVolume
  exact iInf_minimal_tsum_eq_zero_of_seifertFibration h
    (fun P => ∃ S : Hyperbolic.CompleteStructure
      ↥(P \ TopManifold.boundary 3 ↥K.complement), S.volume < ⊤)
    (fun P => Hyperbolic.volume ↥(P \ TopManifold.boundary 3 ↥K.complement))
    (not_exists_completeStructure_univ_diff_of_boundary_eq_empty K.boundary_complement_eq_empty
      fun S => not_lt_top_iff.1 fun hS => (S.hasHyperbolicVolume hS).not_isSeifertFibred
        (h.some.isSeifertFibred hor))

/-- If a knot has a Seifert fibred exterior, a knot with a homeomorphic complement has simplicial
volume zero. -/
theorem openSimplicialVolume_eq_zero_of_exterior
    {K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Knot.Tube K')
    (h : Nonempty (SeifertFibration ↥T.exterior)) (e : ↥K'.complement ≃ₜ ↥K.complement)
    (ν : ROrientation ℤ (2 + 1) ↥K.complement) :
    openSimplicialVolume ν = 0 := by
  obtain ⟨hcomp, -, -, ⟨μ⟩, -⟩ := GromovThurston.knotExterior_topology ⟨T, rfl⟩
  obtain ⟨f⟩ := nonempty_interior_exterior_homeomorph T
  have := Knot.Link.pathConnectedSpace_complement_knot K
  have := T.connectedSpace_exterior_link
  refine le_antisymm ((OpenVolume.openSimplicialVolume_mem T.isTopologicalManifold_exterior
    (GromovThurston.hasToroidalBoundary_exterior T) (f.trans e) μ ν).2.trans_eq ?_) zero_le
  rw [GromovThurston.smallBoundaryVolume_exterior_eq GromovThurston.normsAgree T μ,
    (simplicialVolume_eq_zero_of_seifertFibration_proved h.some μ).2.2, ENNReal.ofReal_zero]

/-- If the complement of a knot is Seifert fibred, its simplicial volume is zero. -/
theorem openSimplicialVolume_complement_eq_zero (h : Nonempty (SeifertFibration ↥K.complement))
    (ν : ROrientation ℤ (2 + 1) ↥K.complement) :
    openSimplicialVolume ν = 0 := by
  obtain ⟨T⟩ := K.nonempty_tube_of_compactSpace (Manifold.sphereOrientation 3)
  have hK : Knot.IsTorusKnot K.carrier :=
    (nonempty_seifertFibration_compl_iff_isTorusKnot_proved.1 K.carrier
      (Knot.isTame_iff_isTameKnot.2 K.isSmoothKnot_carrier.isTameKnot)).1 h
  rcases hK.isotopicB_unknot_or_exists_coarseEquivalent with hU | ⟨p, q, hpq, hp, hq, φ, hφ⟩
  · exact openSimplicialVolume_eq_zero_of_exterior T
      (GromovThurston.nonempty_seifertFibration_exterior_of_isUnknot T
        (Knot.Link.isotopicB_unknot_toSphere_iff_isUnknotInSphere.1 hU)) (Homeomorph.refl _) ν
  · have hset : φ '' (K.complement : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =
        ((Knot.torusKnot p q hpq).complement : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
      change φ '' K.carrierᶜ = (Knot.torusKnot p q hpq).carrierᶜ
      rw [image_compl_eq φ.bijective, hφ]
    exact openSimplicialVolume_eq_zero_of_exterior _
      (FurtherTheorems.GraphKnot.nonempty_seifertFibration_exterior_torusKnot hpq
        (abs_pos.1 (by omega)) (abs_pos.1 (by omega)))
      ((φ.image _).trans (Homeomorph.setCongr hset)).symm ν

/-- The complement of a knot has an orientation. -/
theorem nonempty_rOrientation_complement
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    Nonempty (ROrientation ℤ (2 + 1) ↥K.complement) := by
  obtain ⟨T⟩ := K.nonempty_tube_of_compactSpace (Manifold.sphereOrientation 3)
  obtain ⟨_, -, -, ⟨μ⟩, -⟩ := GromovThurston.knotExterior_topology (K := K) ⟨T, rfl⟩
  obtain ⟨e⟩ := nonempty_interior_exterior_homeomorph T
  have := Knot.Link.pathConnectedSpace_complement_knot K
  obtain ⟨ν, -⟩ := OpenVolume.openSimplicialVolume_le_smallBoundaryVolume
    T.isTopologicalManifold_exterior (GromovThurston.hasToroidalBoundary_exterior T) e μ
  exact ⟨ν⟩

/-- **The volume of a compact complement.**  For a knot `K` of the 3-sphere the sum of the
hyperbolic volumes of the hyperbolic pieces of the torus decomposition of the complement is `v₃`
times the simplicial volume, relative to the boundary, of each compact complement `E` of `K`. -/
theorem jsjVolume_complement_eq_v3_mul_simplicialVolume
    {E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hE : K.IsCompactComplement E)
    (μ : ROrientation ℤ 3 ↥(TopManifold.boundary 3 ↥E)ᶜ) :
    jsjVolume ↥K.complement = ENNReal.ofReal (Hyperbolic.v3 * simplicialVolume μ) := by
  obtain ⟨T, rfl⟩ := hE
  rcases isEmpty_or_nonempty (SeifertFibration ↥K.complement) with h | h
  · exact jsjVolume_complement_of_isEmpty_seifertFibration T h μ
  · obtain ⟨ν⟩ := nonempty_rOrientation_complement K
    have h0 := (GromovThurston.openSimplicialVolume_knotComplement_eq GromovThurston.normsAgree
      ⟨T, rfl⟩ μ ν).trans (openSimplicialVolume_complement_eq_zero h ν)
    rw [jsjVolume_complement_eq_zero h, ENNReal.ofReal_mul GromovThurston.v3_pos.le, h0, mul_zero]

/-- **The volume of a knot complement.**  For a knot `K` of the 3-sphere the sum of the hyperbolic
volumes of the hyperbolic pieces of the torus decomposition of the complement is finite, and it is
`v₃` times the simplicial volume of the complement, for each orientation; and there is one. -/
theorem jsjVolume_complement_eq_v3_mul_openSimplicialVolume
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    jsjVolume ↥K.complement ≠ ⊤ ∧ Nonempty (ROrientation ℤ (2 + 1) ↥K.complement) ∧
      ∀ ν : ROrientation ℤ (2 + 1) ↥K.complement,
        jsjVolume ↥K.complement = ENNReal.ofReal Hyperbolic.v3 * openSimplicialVolume ν := by
  obtain ⟨T⟩ := K.nonempty_tube_of_compactSpace (Manifold.sphereOrientation 3)
  obtain ⟨-, -, -, ⟨μ⟩, -⟩ := GromovThurston.knotExterior_topology (K := K) ⟨T, rfl⟩
  have h := jsjVolume_complement_eq_v3_mul_simplicialVolume ⟨T, rfl⟩ μ
  refine ⟨h ▸ ENNReal.ofReal_ne_top, nonempty_rOrientation_complement K, fun ν => ?_⟩
  rw [h, ENNReal.ofReal_mul GromovThurston.v3_pos.le,
    GromovThurston.openSimplicialVolume_knotComplement_eq GromovThurston.normsAgree ⟨T, rfl⟩ μ ν]

end Manifold3

end
