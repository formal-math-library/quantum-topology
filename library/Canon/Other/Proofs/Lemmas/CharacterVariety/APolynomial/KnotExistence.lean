import Canon.Other.Proofs.CharacterVariety.KnotAPolynomial
import Canon.Other.Proofs.Lemmas.CharacterVariety.APolynomial.Existence
import Canon.Other.Proofs.Lemmas.CharacterVariety.Eigenvalue.Derivation
import Canon.Other.Proofs.Lemmas.Knot.ExteriorGroup.CoreComplementHomology
import Canon.Other.Proofs.Lemmas.Knot.TameComplement
import Canon.Other.Proofs.Lemmas.Topology.FundamentalGroupFG
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.GroupCocycle
import Canon.Other.Proofs.Lemmas.Topology.SphereConnectivity

/-!
# Every tame knot has an A-polynomial

The complement of a knot has no second homology, so the torus at its boundary makes the cocycles
of its group symmetric on meridian and longitude, and the eigenvalue pairs are not dense.
-/

noncomputable section

open Polynomial Topology
open scoped Manifold

namespace Canon.CharacterVariety

open SphereThree

variable {τ : SolidTorus → SphereThree}

/-- The group of a tame knot is finitely generated. -/
theorem fg_fundamentalGroup_compl_tubeCore (hτ : IsTube τ) (x₀ : ↥(tubeCore τ)ᶜ) :
    Group.FG (FundamentalGroup ↥(tubeCore τ)ᶜ x₀) := by
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  have : LocallyPathConnectedSpace SphereThree :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree
  have := isPathConnected_iff_pathConnectedSpace.1 hτ.isPathConnected_compl_tubeCore
  obtain ⟨r, -, hom⟩ := hτ.exists_exteriorRetraction
  have hopen : IsOpen ((tubeCore τ)ᶜ : Set SphereThree) :=
    (isCompact_range (hτ.isEmbedding.continuous.comp
      (Continuous.prodMk continuous_id continuous_const : Continuous SolidTorus.core))).isClosed
      |>.isOpen_compl
  have : LocallyCompactSpace ↥(tubeCore τ)ᶜ := hopen.locallyCompactSpace
  have : CompactSpace (knotExterior τ) :=
    isCompact_iff_compactSpace.1 hτ.isClosed_knotExterior.isCompact
  refine fundamentalGroup_fg_of_homotopic (fun x O hO => ?_)
    (isCompact_range (knotExteriorToCompl τ).continuous) ((knotExteriorToCompl τ).comp r)
    (Set.range_comp_subset_range r (knotExteriorToCompl τ)) hom.symm
  exact exists_isOpen_isSimplyConnected_subset (𝓡 3)
    (N := (⟨(tubeCore τ)ᶜ, hopen⟩ : TopologicalSpace.Opens SphereThree)) x O hO

/-- A tame knot, with an orientation-preserving Seifert-framed tube, has an A-polynomial. -/
theorem exists_isKnotAPolynomial (hτ : IsTube τ) (hor : IsOrientationPreservingTube τ)
    (hS : IsSeifertFramed τ) : ∃ A : ℂ[X][X], IsKnotAPolynomial (tubeCore τ) A := by
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  have : LocallyPathConnectedSpace SphereThree :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree
  have := isPathConnected_iff_pathConnectedSpace.1 hτ.isPathConnected_compl_tubeCore
  have := fg_fundamentalGroup_compl_tubeCore hτ (hτ.torusToCompl (1, 1))
  have := hτ.subsingleton_singularHomology_compl_tubeCore (n := 2) le_rfl
  obtain ⟨A, hA⟩ := exists_isAPolynomialOf (μ := hτ.meridianClass) (lam := hτ.longitudeClass)
    (planeVanishingIdeal_eigenvalueSet_ne_bot fun _ _ _ hf =>
      (GroupCocycle.apply_comm_of_torus hτ.torusToCompl hf).symm)
  exact ⟨A, τ, hτ, hor, hS, rfl, hA⟩

end Canon.CharacterVariety
