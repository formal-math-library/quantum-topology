import Canon.Other.Proofs.Lemmas.Knot.Isotopy.Surgery
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Assembly.SmoothKnot
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.GeneralPosition.Main
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.MinimalSphere.Marks
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Width

/-!
# Reducible zero surgery puts a minimal sphere on a thin knot

A nontrivial tame knot with reducible zero surgery is ambient isotopic to a thin nontrivial smooth
knot, on which a reducing sphere of fewest meridian discs meets the new core at least twice. So a
theorem that excludes such a sphere makes zero surgery on nontrivial knots irreducible.

## Main results

* `Canon.PropertyR.exists_thin_isMinimal_of_not_isIrreducible`
-/

noncomputable section

namespace Canon.PropertyR

/-- A nontrivial tame knot with reducible zero surgery gives a thin nontrivial knot with a
minimal reducing sphere, which meets the new core at least twice. -/
theorem exists_thin_isMinimal_of_not_isIrreducible {K : Set SphereThree} (hK : IsTameKnot K)
    (hnt : ¬IsUnknotInSphere K) {N : Type} [TopologicalSpace N] (hN : IsZeroSurgery K N)
    (hred : ¬IsIrreducible N) :
    ∃ (L : Knot) (S : SurgerySphere L), ThinPosition.IsThin L ∧
      ¬IsUnknotInSphere L.1.sphereImage ∧ S.IsMinimal ∧ 2 ≤ S.marks.card := by
  obtain ⟨L₀, h₀⟩ := hK.exists_knot_areAmbientIsotopic
  obtain ⟨L, h₁, hL⟩ := ThinPosition.exists_isThin L₀
  have hKL : AreAmbientIsotopic K L.1.sphereImage := h₀.trans h₁
  have hLu : ¬IsUnknotInSphere L.1.sphereImage := fun h => hnt (h.trans hKL.symm)
  obtain ⟨S₀, hS₀⟩ := exists_isReducing (K := L)
    (IsRationalSurgery.of_areAmbientIsotopic hN hKL) hred
  obtain ⟨S, hS⟩ := hS₀.exists_isMinimal
  exact ⟨L, S, hL, hLu, hS, hS.1.two_le_card_marks hLu⟩

end Canon.PropertyR

end
