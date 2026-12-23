import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.HomologyEquiv
import Canon.Other.Proofs.Lemmas.LinkHomology.DifferentialDegree
import Canon.Other.Proofs.Lemmas.LinkHomology.EulerCharUnnormalizedJones

/-!
# The graded Euler characteristic of disoriented homology

Where a comparison with the formal bracket exists and seamless discs are unambiguous, disoriented
homology is Khovanov's: it lies in the finitely many bidegrees of the generators and, over a
Noetherian domain, its graded Euler characteristic is the unnormalised Jones polynomial.

## Main results

* `ClarkMorrisonWalker.FormalComparison.finite_setOf_nontrivial_khHomology`;
* `ClarkMorrisonWalker.FormalComparison.khEulerChar_eq_unnormalizedJones`.
-/

noncomputable section

namespace Canon.ClarkMorrisonWalker.FormalComparison

open LinkHomology
open VirtualTangleDiagram (ofLinkDiagram)

variable {R : Type} [CommRing R] {ω : Rˣ} {D : LinkDiagram} {hD : (ofLinkDiagram D).IsPlanar}
  (κ : FormalComparison (plainFunctor R ω) hD)
  (hinj : ∀ (C : Type) [Fintype C] [DecidableEq C], Function.Injective
    (plainHom (S := DisorientedSmoothing.empty) (T := DisorientedSmoothing.ofCircles C) R ω))
  (hP : D.IsPlanar)

include κ hinj hP

/-- Disoriented homology is nonzero in finitely many bidegrees only. -/
theorem finite_setOf_nontrivial_khHomology :
    ({p : ℤ × ℤ | Nontrivial (KhHomology R ω D p.1 p.2)}).Finite := by
  refine (generatorDegrees D).finite_toSet.subset fun p (hp : Nontrivial _) => ?_
  have : Nontrivial (khovanovHomology R D p.1 p.2) :=
    (κ.homologyEquiv hinj hP p.1 p.2).toEquiv.nontrivial
  obtain ⟨g, h₁, h₂⟩ := exists_generator_of_nontrivial R D p.1 p.2
  exact Finset.mem_image.2 ⟨g, Finset.mem_univ _, by rw [h₁, h₂]⟩

/-- The graded Euler characteristic is the unnormalised Jones polynomial. -/
theorem khEulerChar_eq_unnormalizedJones [IsDomain R] [IsNoetherianRing R] :
    khEulerChar R ω D = D.unnormalizedJones := by
  rw [← finsum_finrank_eq_unnormalizedJones R (khovanovBoundaries_le_cycles R hP)]
  exact finsum_congr fun p => by rw [(κ.homologyEquiv hinj hP p.1 p.2).finrank_eq]

end Canon.ClarkMorrisonWalker.FormalComparison

end
