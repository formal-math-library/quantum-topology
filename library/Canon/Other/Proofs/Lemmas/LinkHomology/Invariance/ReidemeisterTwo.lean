import Canon.Other.Proofs.Lemmas.LinkHomology.Invariance.Renumbering
import Canon.Other.Proofs.Lemmas.LinkHomology.ReidemeisterTwo.Normalise
import Canon.Other.Proofs.Lemmas.LinkHomology.ReidemeisterTwo.Homology

/-!
# Khovanov homology under an oriented second Reidemeister move

A second move in any position and with any orientations is brought to normal form by renumbering.
-/

namespace Canon.LinkHomology

/-- Taking a removable bigon out of a planar oriented diagram does not change its Khovanov
homology in any bidegree. -/
theorem nonempty_khovanovHomology_equiv_of_isReidemeisterTwo (R : Type*) [CommRing R]
    {D D' : LinkDiagram} (hD : D.IsPlanar) (hD' : D'.IsPlanar) (h : D.IsReidemeisterTwo D')
    (i j : ℤ) : Nonempty (khovanovHomology R D i j ≃ₗ[R] khovanovHomology R D' i j) := by
  obtain ⟨E, hE, ⟨M⟩⟩ := exists_reidemeisterTwoData h
  obtain ⟨e, -⟩ := M.exists_linearEquiv (R := R) (hE.toUnoriented.isPlanar_iff.1 hD) hD' i j
    (ε := 1) (one_mul 1)
  obtain ⟨e'⟩ := nonempty_khovanovHomology_equiv_of_isIso R hE hD i j
  exact ⟨e'.trans e.symm⟩

end Canon.LinkHomology
