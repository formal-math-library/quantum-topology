/-
The groups of hyperbolic pieces are rigid and lattices.
-/
import Canon.Bridge.Proofs.Hyperbolic.FiniteVolume
import Canon.Bridge.Proofs.Hyperbolic.Truncation
import Canon.Bridge.Proofs.Manifold3.ResiduallyFinite.Hyperbolic
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Hyperbolic.Structure
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Splitting.LatticeRigid

/-!
# Lattices and rigidity of hyperbolic pieces

The fundamental group of a piece whose interior has finite volume is, through its holonomy, a
torsion-free lattice of the half-space with translations at the cusps, and it is rigid.  The same
holds for a space that itself carries such a structure and preserves orientation.

## Main results

* `LowDimensionalTopology.Splitting.isRigid_of_completeStructure`
* `LowDimensionalTopology.exists_latticeRep_toralPiece`, `LowDimensionalTopology.isRigid_toralPiece`
* `LowDimensionalTopology.exists_latticeRep_fundamentalGroup`
-/

open Hyperbolic Hyperbolic.HalfSpaceModel

noncomputable section

namespace LowDimensionalTopology

/-- A group isomorphic to that of an orientation preserving structure of finite volume is
rigid. -/
theorem Splitting.isRigid_of_completeStructure {X : Type*} [TopologicalSpace X]
    (S : CompleteStructure X) (hS : S.volume < ⊤) (hor : S.Γ ≤ orientationPreserving) {G : Type*}
    [Group G] (e : G ≃* S.Γ) : Splitting.IsRigid G := by
  obtain ⟨s, -, hs, hsf⟩ := S.exists_isFundamentalDomain_ne_top hS
  exact (Splitting.isRigid_of_finite_covolume S.isUniformizingGroup
    (S.exists_toIsometryEquiv_eq_of_le hor) hs hsf).congr
      (e.trans (otherGroupEquiv S.Γ)).symm

/-- The fundamental group of a space with an orientation preserving structure of finite volume
is a lattice with translations at the cusps, and it is rigid. -/
theorem exists_latticeRep_fundamentalGroup {X : Type} [TopologicalSpace X] [PathConnectedSpace X]
    (S : CompleteStructure X) (hS : S.volume < ⊤) (hor : S.Γ ≤ orientationPreserving) (x : X) :
    Splitting.IsRigid (FundamentalGroup X x) ∧
      ∃ ρ : FundamentalGroup X x →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2), Function.Injective ρ ∧
        ρ.range = S.Γ.map conjUpperHalfSpace ∧ IsTorsionFreeLattice ρ.range ∧
        ∀ a, ∀ g ∈ cuspStab ρ.range a, (∀ p, (a (g p)).height = (a p).height) →
          ∃ v, ∀ p, a (g p) = HalfSpaceModel.similarity 1 one_pos (.refl ℝ _) v (a p) := by
  set q := UpperHalfSpace.mk 0 1 one_pos
  let f : FundamentalGroup X x ≃* S.Γ :=
    ((FundamentalGroup.fundamentalGroupMulEquivOfPath
      (PathConnectedSpace.somePath (S.proj q) x)).symm.trans
        (S.proj_isQuotientCoveringMap.fundamentalGroupEquiv ⟨q, rfl⟩)).trans
          (MulEquiv.inv' S.Γ).symm
  refine ⟨Splitting.isRigid_of_completeStructure S hS hor f, ?_⟩
  obtain ⟨ρ, hρ, -, hrange, hΓ, htrans⟩ := exists_latticeRep S hS.ne hor
    (r := (pslOfMem hor).comp f.toMonoidHom)
    (fun a b h => f.injective (Subtype.ext (by
      simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, pslIsometry_pslOfMem] using
        congrArg pslIsometry h)))
    (fun g => by
      rw [MonoidHom.comp_apply, pslIsometry_pslOfMem]
      exact SetLike.coe_mem _)
    fun g hg => ⟨f.symm ⟨g, hg⟩, by
      rw [MonoidHom.comp_apply, pslIsometry_pslOfMem, MulEquiv.coe_toMonoidHom,
        f.apply_symm_apply]⟩
  exact ⟨ρ, hρ, hrange, hΓ, htrans⟩

open NormalSurfaces.TorusUniqueness

variable {X : Type} [TopologicalSpace X]

/-- The group of a piece with interior of finite volume is a lattice with translations at the
cusps. -/
theorem exists_latticeRep_toralPiece (hX : IsToralPiece X)
    (S : CompleteStructure ↥(TopManifold.boundary 3 X)ᶜ) (hS : S.volume < ⊤) (x : X) :
    ∃ ρ : FundamentalGroup X x →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2), Function.Injective ρ ∧
      IsTorsionFreeLattice ρ.range ∧
      ∀ a, ∀ g ∈ cuspStab ρ.range a, (∀ p, (a (g p)).height = (a p).height) →
        ∃ v, ∀ p, a (g p) = HalfSpaceModel.similarity 1 one_pos (.refl ℝ _) v (a p) := by
  obtain ⟨hor, r, hr, hmem, hsurj⟩ := hX.exists_holonomy S x
  obtain ⟨ρ, hρ, -, -, hΓ, htrans⟩ := exists_latticeRep S hS.ne hor hr hmem hsurj
  exact ⟨ρ, hρ, hΓ, htrans⟩

/-- The group of a piece with interior of finite volume is rigid. -/
theorem isRigid_toralPiece (hX : IsToralPiece X)
    (S : CompleteStructure ↥(TopManifold.boundary 3 X)ᶜ) (hS : S.volume < ⊤) (x : X) :
    Splitting.IsRigid (FundamentalGroup X x) := by
  obtain ⟨hor, r, hr, hmem, hsurj⟩ := hX.exists_holonomy S x
  let f : FundamentalGroup X x →* S.Γ := (pslIsometry.comp r).codRestrict S.Γ hmem
  have hf : Function.Bijective f :=
    ⟨fun g h e => hr (pslIsometry_injective_of_moebius (congrArg Subtype.val e)),
      fun γ => (hsurj γ.1 γ.2).imp fun h e => Subtype.ext e⟩
  exact Splitting.isRigid_of_completeStructure S hS hor (MulEquiv.ofBijective f hf)

end LowDimensionalTopology
