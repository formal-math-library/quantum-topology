/-
Closed atoroidal manifolds are Seifert fibred or cocompact lattices.
-/
import Canon.Bridge.Proofs.Hyperbolic.CuspData
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Hyperbolic.Cocompact
import Canon.Manifold3.GeometricDecomposition.Proofs.Existence
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Hyperbolic.PieceLattice

/-!
# Closed manifolds without incompressible tori

A closed orientable irreducible manifold that is atoroidal is Seifert fibred, or its group is
rigid and is a cocompact lattice, without free abelian subgroups of rank two.  So the group of a
minimal decomposition without tori gives a lattice vertex without ends.

## Main results

* `LowDimensionalTopology.ClosedSplit.isGeomAtoroidal_of_isAtoroidal`
* `LowDimensionalTopology.ClosedSplit.seifertFibration_or_cocompactLattice`
-/

noncomputable section

open Set Function Topology Hyperbolic Hyperbolic.HalfSpaceModel
open scoped Manifold ContDiff
open NormalSurfaces.TorusUniqueness (IsGeomAtoroidal)

namespace LowDimensionalTopology.ClosedSplit

/-- An atoroidal space without boundary has no inner torus. -/
theorem isGeomAtoroidal_of_isAtoroidal {X : Type} [TopologicalSpace X]
    (hb : TopManifold.boundary 3 X = ∅) (ha : Manifold3.IsAtoroidal X) : IsGeomAtoroidal X := by
  rintro F ⟨⟨c, hc, -, rfl⟩, hinj⟩
  let i : C(Circle × Circle, range fun p => c (p, (0 : ℝ))) :=
    ⟨fun p => ⟨c (p, 0), p, rfl⟩,
      (hc.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩
  have hi : IsEmbedding i := IsEmbedding.of_comp i.continuous continuous_subtype_val
    (hc.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ)))
  let e : Circle × Circle ≃ₜ range fun p => c (p, (0 : ℝ)) := hi.toHomeomorphOfSurjective
    fun ⟨y, p, hp⟩ => ⟨p, Subtype.ext hp⟩
  let f : C(Circle × Circle, X) := ⟨fun p => c (p, 0),
    hc.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have hf : ∀ p, Injective (FundamentalGroup.map f p) := fun p => by
    have h1 := (hinj (e p)).comp (Canon.fundamentalGroup_map_bijective_of_homeomorph e p).1
    refine fun u v huv => h1 ?_
    induction u using Path.Homotopic.Quotient.ind with | mk a => ?_
    induction v using Path.Homotopic.Quotient.ind with | mk b => ?_
    exact huv
  obtain ⟨g, -, hg⟩ := ha f hf
  exact absurd (hg (1, 1)) (by simp [hb])

variable {M : Type} [TopologicalSpace M] [CompactSpace M] [ConnectedSpace M]

/-- **A closed atoroidal manifold is Seifert fibred or its group is a cocompact lattice.** -/
theorem seifertFibration_or_cocompactLattice (hor : Canon.IsOrientableManifold 3 M)
    (hirr : Canon.IsIrreducible M) (hb : TopManifold.boundary 3 M = ∅)
    (ha : Manifold3.IsAtoroidal M) (x : M) :
    Nonempty (Manifold3.SeifertFibration M) ∨
      Splitting.IsRigid (FundamentalGroup M x) ∧
      ∃ ρ : FundamentalGroup M x →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2),
        Injective ρ ∧ IsTorsionFreeLattice ρ.range ∧
        (∀ a, ∀ g ∈ cuspStab ρ.range a, (∀ p, (a (g p)).height = (a p).height) →
          ∃ v, ∀ p, a (g p) = similarity 1 one_pos (.refl ℝ _) v (a p)) ∧
        ∀ H : Subgroup (FundamentalGroup M x), IsEmpty (H ≃* Multiplicative (ℤ × ℤ)) := by
  have := hor.1.locallyPathConnectedSpace
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hb' : Canon.manifoldBoundary 3 M = ∅ := by
    rw [← TopManifold.boundary_eq_other_of_other hor.1, hb]
  refine (Manifold3.GeometricDecompositionExistence.seifertFibration_or_completeStructure_of_toral
    hor hirr (fun z hz => absurd hz (by simp [hb']))
    (isGeomAtoroidal_of_isAtoroidal hb ha)).imp_right fun ⟨H, hH⟩ => ?_
  set S := H.transport (((Homeomorph.setCongr (by rw [hb, compl_empty])).trans
    (Homeomorph.Set.univ M)).symm)
  have hS : S.volume < ⊤ := hH
  obtain ⟨hrigid, ρ, hρ, hrange, hΓ, htrans⟩ := exists_latticeRep_fundamentalGroup S hS
    (S.le_orientationPreserving_of_isOrientableManifold hor) x
  obtain ⟨o, R, hR⟩ := exists_dist_orbit_le S
  exact ⟨hrigid, ρ, hρ, hΓ, htrans,
    isEmpty_mulEquiv_of_cobounded hρ hΓ htrans o R fun p => hrange ▸ hR p⟩

end LowDimensionalTopology.ClosedSplit

end
