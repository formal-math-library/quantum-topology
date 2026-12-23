/-
The monopole Floer groups of a spin-c structure exist and are unique up to isomorphism.
-/
import Canon.Lemmas.Supplements.Monopole.UniqueModTwo
import Canon.Lemmas.MonopoleFloer.BlownUp.Proofs.Groups

/-!
# Existence and uniqueness of the monopole Floer groups

The monopole Floer groups of a spin-c structure on a closed connected oriented three-manifold are
defined as a relation, since they depend on data. This file shows that over every commutative ring
the relation holds exactly for the modules isomorphic to one module.

## Main results

* `MonopoleFloer.exists_forall_isCheckHomology_iff`: the “to” homology.
* `MonopoleFloer.exists_forall_isHatCohomology_iff`: the “from” cohomology.
* `MonopoleFloer.exists_forall_isCheckHomologyModTwo_iff`,
  `MonopoleFloer.exists_forall_isHatCohomologyModTwo_iff`: the groups defined without signs.
-/

open FurtherProofs.MonopoleKnot
open scoped ContDiff Manifold Polynomial

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  (o : Manifold.Orientation (𝓡 3) Y) (s : Manifold.VectorFieldClass (𝓡 3) Y)

/-- **The “to” monopole Floer homology** of a spin-c structure exists over every commutative ring,
and it is unique up to isomorphism. -/
theorem exists_forall_isCheckHomology_iff (R : Type) [CommRing R] :
    ∃ V : ModuleCat.{0} R[X], ∀ W : ModuleCat.{0} R[X],
      IsCheckHomology o s W ↔ Nonempty (V ≃ₗ[R[X]] W) := by
  borelize Y
  obtain ⟨e⟩ := FurtherProofs.SurgeryFrame.nonempty_orientedFrame o
  obtain ⟨u, hu, hus, hs⟩ := exists_contMDiff_mk_eq e.isFrame s
  obtain ⟨q, hq, hq'⟩ := exists_isAdmissiblePerturbation (he := e.isFrame) hus hu.2.1
  have h : IsFloerDatum o s e.isFrame u q := ⟨e.positive, ⟨hu, hs⟩, hus, hq, hq'⟩
  obtain ⟨d⟩ := nonempty_orientationData hus hu.2.1 hq hq'.1
  obtain ⟨σ, hσ⟩ := exists_isGenericSection hus hu.2.1 hq hq' (Classical.arbitrary Y)
  refine ⟨_, fun W => ⟨fun hW => nonempty_linearEquiv_of_isCheckHomology
    ⟨inferInstance, _, e.isFrame, u, q, h, d, _, ⟨σ, hσ⟩, ⟨LinearEquiv.refl _ _⟩⟩ hW,
    fun hW => ⟨inferInstance, _, e.isFrame, u, q, h, d, _, ⟨σ, hσ⟩, hW⟩⟩⟩

/-- **The “from” monopole Floer cohomology** of a spin-c structure exists over every commutative
ring, and it is unique up to isomorphism. -/
theorem exists_forall_isHatCohomology_iff (R : Type) [CommRing R] :
    ∃ V : ModuleCat.{0} R, ∀ W : ModuleCat.{0} R,
      IsHatCohomology o s W ↔ Nonempty (V ≃ₗ[R] W) := by
  borelize Y
  obtain ⟨e⟩ := FurtherProofs.SurgeryFrame.nonempty_orientedFrame o
  obtain ⟨u, hu, hus, hs⟩ := exists_contMDiff_mk_eq e.isFrame s
  obtain ⟨q, hq, hq'⟩ := exists_isAdmissiblePerturbation (he := e.isFrame) hus hu.2.1
  have h : IsFloerDatum o s e.isFrame u q := ⟨e.positive, ⟨hu, hs⟩, hus, hq, hq'⟩
  obtain ⟨d⟩ := nonempty_orientationData hus hu.2.1 hq hq'.1
  exact ⟨_, fun W => ⟨fun hW => nonempty_linearEquiv_of_isHatCohomology
    ⟨inferInstance, _, e.isFrame, u, q, h, d, ⟨LinearEquiv.refl _ _⟩⟩ hW,
    fun hW => ⟨inferInstance, _, e.isFrame, u, q, h, d, hW⟩⟩⟩

/-- **The “to” monopole Floer homology modulo two** of a spin-c structure exists, and it is unique
up to isomorphism. -/
theorem exists_forall_isCheckHomologyModTwo_iff :
    ∃ V : ModuleCat.{0} (ZMod 2)[X], ∀ W : ModuleCat.{0} (ZMod 2)[X],
      IsCheckHomologyModTwo o s W ↔ Nonempty (V ≃ₗ[(ZMod 2)[X]] W) := by
  simpa only [Supplements.Monopole.isCheckHomology_zmodTwo_iff] using
    exists_forall_isCheckHomology_iff o s (ZMod 2)

/-- **The “from” monopole Floer cohomology modulo two** of a spin-c structure exists, and it is
unique up to isomorphism. -/
theorem exists_forall_isHatCohomologyModTwo_iff :
    ∃ V : ModuleCat.{0} (ZMod 2), ∀ W : ModuleCat.{0} (ZMod 2),
      IsHatCohomologyModTwo o s W ↔ Nonempty (V ≃ₗ[ZMod 2] W) := by
  simpa only [Supplements.Monopole.isHatCohomology_zmodTwo_iff] using
    exists_forall_isHatCohomology_iff o s (ZMod 2)

end MonopoleFloer
