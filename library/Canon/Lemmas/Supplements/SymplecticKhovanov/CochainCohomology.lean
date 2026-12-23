/-
Symplectic Khovanov cohomology as the homology of a cochain complex.
-/
import Canon.Lemmas.Supplements.SymplecticKhovanov.GradedComplex
import Canon.Lemmas.FurtherNotions.KahlerFloer.OrientationSigns
import Canon.Lemmas.FurtherProofs.SeidelSmith.Braids.SignedData
import Canon.Lemmas.SymplecticKhovanov.InvariantModels
import Canon.SymplecticKhovanov.Invariant.GradedCohomology

/-!
# Symplectic Khovanov cohomology as the homology of a cochain complex

For every coherent system of orientations of the data of a braid the Floer complex is a cochain
complex, and the isomorphism class of its homology does not depend on the system.

## Main results

* `Supplements.isCohomologyOver_iff`
-/

open EmbeddedKahler SymplecticKhovanov SeidelSmith FurtherNotions.KahlerFloer
open FurtherTheory.SymplecticKhovanov (isSpherePower_of_isNested simplyConnected_of_isSpherePower)
open HeegaardFloer (CoherentOrientation)

namespace Supplements

variable {n : ℕ} {β : Braid.BraidGroup n} (D : InvariantData n β)

/-- The transported Lagrangian submanifold of data is a product of two-spheres, for no strands
too. -/
theorem isSpherePower_transport : IsSpherePower n
    ((fun x => D.transport x (1 + D.rescaling)) '' D.lagrangian) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · have := Models.subsingleton_slice_zero
    have h : D.lagrangian = Set.univ := D.isNestedMatchingLagrangian.2
    have h' := isSpherePower_of_isNested D.isNestedMatchingLagrangian
    rw [h] at h' ⊢
    rwa [Set.image_univ, (Function.surjective_to_subsingleton _).range_eq]
  · exact isSpherePower_image hn D

/-- **Every coherent system of orientations decides** whether a graded module is the symplectic
Khovanov cohomology of data. -/
theorem isCohomologyOver_iff {R : Type} [CommRing R] {V : ℤ → ModuleCat.{0} R}
    (o : CoherentOrientation {D.floer.J} D.floer.firstSet D.floer.secondSet) :
    D.IsCohomologyOver R V ↔ ∀ k, Nonempty (D.cohomologyOver R o k ≃ₗ[R] V k) := by
  have h₀ := isSpherePower_of_isNested D.isNestedMatchingLagrangian
  have h₁ := isSpherePower_transport D
  have := (simplyConnected_of_isSpherePower h₀).1
  have := (simplyConnected_of_isSpherePower h₁).1
  constructor
  · rintro ⟨o', C, e, he, hV⟩ k
    obtain ⟨f⟩ := nonempty_cohomologyOver_equiv o o' R (floerDegree β k)
    obtain ⟨g⟩ := nonempty_homology_equiv_gradedCohomology e he (floerDegree β k)
    exact (hV k).map fun i => f.trans (g.symm.trans i.toLinearEquiv)
  · intro hV
    obtain ⟨C, e, he⟩ := exists_cochainComplex (differentialOver_comp_self
      (isStablyFramed_of_isSpherePower h₀) (isStablyFramed_of_isSpherePower h₁) o R)
      (map_differentialOver_le o R)
    refine ⟨o, C, e, he, fun k => (hV k).map fun i => LinearEquiv.toModuleIso ?_⟩
    exact (nonempty_homology_equiv_gradedCohomology e he (floerDegree β k)).some.trans i

end Supplements
