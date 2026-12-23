import Canon.Manifold3.GromovNorm.Statements
import Canon.Lemmas.Manifold3.SeifertVolume.Vanishing
import Canon.Lemmas.Manifold3.SeifertVolume.ToroidalBoundary
import Canon.Lemmas.TopManifold.RelativeFundamentalClassExists
import Canon.Manifold3.GromovNorm.Proofs.Assembly
import Canon.Manifold3.GromovNorm.Proofs.LocalClass

/-!
# Proofs of proportionality and of the vanishing on Seifert fibred manifolds

* `Manifold3.volume_eq_v3_mul_simplicialVolume_proved`: proportionality of Gromov and Thurston.
* `Manifold3.simplicialVolume_eq_zero_of_seifertFibration_proved`: Seifert fibred manifolds.
-/

open TopManifold Hyperbolic SingularSubdivision

universe u

namespace Manifold3

/-- **Gromov–Thurston proportionality.**

Route: as in Thurston's notes, Lemma 6.5.4, with the departures named here.  The group preserves
orientation because the local degree of a straight simplex is constant
(`Manifold3.Straighten.le_orientationPreserving_of_rOrientation`).  The compact manifold and its
tori come from the Margulis lemma (`Canon.IsUniformizingGroup.exists_pos_commute_of_dist_lt`), the
cusps that it gives (`Hyperbolic.CompleteStructure.exists_cuspBasis_of_le`) and their truncation
(`Manifold3.GromovThurston.exists_compact_with_interior_homeomorph`).  Any other compact manifold
with this interior has product ends interleaved with the cusps
(`Manifold3.GromovThurston.nonempty_homotopyEquiv_of_interleaved`), so by the classification of
surfaces (`Manifold3.GromovThurston.nonempty_homeomorph_torus`) its boundary consists of tori
(`Manifold3.GromovThurston.hasToroidalBoundary_of_interior_homeomorph`), and is empty for a
compact interior (`Manifold3.GromovThurston.boundary_eq_empty_of_compactSpace`); the fundamental
class exists for every compact oriented manifold (`TopManifold.exists_isRelativeFundamentalClass`).

For `Vol ≤ v₃ ‖M, ∂M‖`, straightening is chain homotopic to the identity
(`Manifold3.Straighten.sbdry_homotopyBase`).  Horoball neighbourhoods of the cusps, which lift
into convex sets (`Manifold3.Straighten.exists_cuspNeighbourhoods`), stand for the thin part, so a
relative cycle becomes straight without gain of norm
(`Manifold3.Straighten.exists_straight_cycle`).  Instead of integrating the volume form over it,
almost every point outside them is covered at least once by its simplices
(`Manifold3.Straighten.volume_le_v3_mul_of_cycles`), each of volume at most `v₃`
(`Manifold3.Straighten.volume_range_straightSimplex_le_v3`).

For `v₃ ‖M, ∂M‖ ≤ Vol`, regular tetrahedra have volume near `v₃`
(`Manifold3.GromovThurston.exists_lt_straightVolume`).  In place of measure chains and their
comparison with singular homology, smearing is made discrete by moving vertices to orbit points
(`Manifold3.GromovThurston.exists_snap`), and the faces still cancel
(`Manifold3.GromovThurston.oddAverage_comp_face`).  The simplices that miss a compact core are
left out, in place of a retraction to the thick part, and the class of the chain is read off from
the degree of the weights, in place of an integral of the volume form
(`Manifold3.GromovThurston.exists_degree_one_tuples`,
`Manifold3.Straighten.exists_sign_relativeClass_straightSimplex`,
`Manifold3.GromovThurston.exists_smeared_cycle`).

Both bounds pass to `M` along its collar, which stands for the isometry of relative chain
complexes (`Manifold3.GromovThurston.exists_chain_relativeChainNorm_le`,
`Manifold3.GromovThurston.exists_isCompact_simplicialVolume_le`); the norm with small boundary,
through which Thurston proves both, is not used. -/
theorem volume_eq_v3_mul_simplicialVolume_proved {X : Type u} [TopologicalSpace X]
    [ConnectedSpace X] (S : Hyperbolic.CompleteStructure X) (hX : Nonempty (ROrientation ℤ 3 X))
    (hvol : S.volume ≠ ⊤) :
    (∃ (M : Type u) (_ : TopologicalSpace M), CompactSpace M ∧ IsTopologicalManifold 3 M ∧
      Nonempty (↥(TopManifold.boundary 3 M)ᶜ ≃ₜ X) ∧
      Nonempty (ROrientation ℤ 3 ↥(TopManifold.boundary 3 M)ᶜ)) ∧
    ∀ (M : Type u) [TopologicalSpace M] [CompactSpace M], IsTopologicalManifold 3 M →
      Nonempty (↥(TopManifold.boundary 3 M)ᶜ ≃ₜ X) →
        HasToroidalBoundary M ∧ (CompactSpace X → TopManifold.boundary 3 M = ∅) ∧
        ∀ μ : ROrientation ℤ 3 ↥(TopManifold.boundary 3 M)ᶜ,
          (∃ z : AlgebraicTopology.relativeHomology ℤ (Set.univ : Set M)
              (TopManifold.boundary 3 M) (Set.subset_univ _) 3,
            IsRelativeFundamentalClass μ z) ∧
            S.volume.toReal = Hyperbolic.v3 * simplicialVolume μ := by
  obtain ⟨μ₀⟩ := hX
  have hΓ := Straighten.le_orientationPreserving_of_rOrientation S μ₀
  refine ⟨GromovThurston.exists_compact_with_interior_homeomorph S hΓ hvol ⟨μ₀⟩,
    fun M _ _ hM ⟨h⟩ => ⟨GromovThurston.hasToroidalBoundary_of_interior_homeomorph S hΓ hvol hM h,
      fun _ => (have := h.symm.compactSpace
        GromovThurston.boundary_eq_empty_of_compactSpace hM),
      fun μ => ⟨exists_isRelativeFundamentalClass hM μ,
        GromovThurston.toReal_volume_eq_of_localClass S hΓ hvol (fun μX => ?_) hM h μ⟩⟩⟩
  obtain ⟨e, he, hloc⟩ := Straighten.exists_sign_relativeClass_straightSimplex S μX
  refine ⟨e, he, fun v => ?_⟩
  filter_upwards [MeasureTheory.ae_all_iff.2 fun i => GromovThurston.ae_proj_notMem_image S
    (GromovThurston.volume_straightSimplex_face_eq_zero v i)] with q hq
  exact hloc v q fun i t h => hq i ⟨_, ⟨_, AlgebraicTopology.stdFace_apply_self i t, rfl⟩, h⟩

/-- Seifert fibred manifolds have zero simplicial volume.

Route: Thurston, Corollary 6.5.3, cuts into circle bundles that cover themselves and solid tori
and glues by means of a filling bound for cycles on the torus (Propositions 6.5.1 and 6.5.2);
neither the cutting nor these propositions are used.  Instead, as in Gromov's vanishing theorem for
amenable covers of small multiplicity, small fibred tubes have bounded primitives
(`Manifold3.SeifertFibration.exists_hasBoundedPrimitives_preimage`), the space of fibres has
covers no four of which meet (`exists_open_refinement_no_four_of_planar`), so a bounded cocycle
is a coboundary on small simplices (`SingularSubdivision.exists_cobdry_eq_of_isSmall`) and, by
duality, the norm vanishes (`SingularSubdivision.gromovNorm_changeCoeff_eq_zero`,
`Manifold3.SeifertFibration.simplicialVolume_eq_zero`).  The fundamental class exists for every
compact oriented manifold (`TopManifold.exists_isRelativeFundamentalClass`), and the boundary is
foliated by fibres, so consists of tori (`Manifold3.SeifertFibration.hasToroidalBoundary`). -/
theorem simplicialVolume_eq_zero_of_seifertFibration_proved {S : Type u} [TopologicalSpace S]
    [CompactSpace S] [ConnectedSpace S] (F : SeifertFibration S)
    (μ : ROrientation ℤ 3 ↥(TopManifold.boundary 3 S)ᶜ) :
    HasToroidalBoundary S ∧
      (∃ z : AlgebraicTopology.relativeHomology ℤ (Set.univ : Set S)
          (TopManifold.boundary 3 S) (Set.subset_univ _) 3, IsRelativeFundamentalClass μ z) ∧
      simplicialVolume μ = 0 :=
  ⟨F.hasToroidalBoundary μ,
    exists_isRelativeFundamentalClass (isTopologicalManifold_iff_nonempty_chartedSpace.2
      ⟨F.isOrientableManifold.2.1, F.isOrientableManifold.1,
        ⟨F.isOrientableManifold.2.2.choose⟩⟩) μ,
    F.simplicialVolume_eq_zero μ⟩

end Manifold3
