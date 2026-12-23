/-
The polynomials of a diagram as values of the determinant of its classical code.
-/
import Canon.Lemmas.Alexander.Multivariable
import Canon.Lemmas.Virtual.Alexander.Classical
import Canon.Lemmas.Virtual.Alexander.Sawollek
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors

/-!
# The polynomials up to units

The generalised Alexander polynomial at `(s, t)` and Sawollek's polynomial at `x = (s t)⁻¹`,
`y = -t⁻¹` are, up to units, the determinant of the classical code at the inverses and at `(s, t)`;
the units of `ℤ[s, s⁻¹, t, t⁻¹]` are the monomials with coefficient `±1`.

## Main results

* `Virtual.Alexander.exists_monomial_of_associated`: the form of the units.
* `Virtual.Alexander.associated_generalizedAlexanderPolynomial`,
  `Virtual.Alexander.associated_sawollekPolynomial`: the two polynomials.
-/

open Diagram Reidemeister GaussCode

namespace Virtual.Alexander

/-- Associated elements of the ring differ by a monomial with a sign. -/
theorem exists_monomial_of_associated {f g : AlexanderRing} (h : Associated g f) :
    ∃ (ε : ℤˣ) (i j : ℤ), f = AddMonoidAlgebra.single (i, j) (ε : ℤ) * g := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨⟨i, j⟩, h1 | h1⟩ := AddMonoidAlgebra.int_isUnit_iff.1 u.isUnit
  · exact ⟨1, i, j, by rw [← hu, h1, Units.val_one, mul_comm]⟩
  · exact ⟨-1, i, j, by rw [← hu, h1, Units.val_neg, Units.val_one, mul_comm]⟩

variable (X : OrientedDiagram)

/-- The generalised Alexander polynomial. -/
theorem associated_generalizedAlexanderPolynomial {R : Type*} [CommRing R] (s t : Rˣ) :
    Associated (X.generalizedAlexanderPolynomial s t)
      (codeAlexander s⁻¹ t⁻¹ (Arrow.diagramCode X)) := by
  unfold OrientedDiagram.generalizedAlexanderPolynomial codeAlexander
  rw [numCrossingFreeComponents_eq]
  split_ifs
  · exact associated_det_squareMatrix X s t
  · exact Associated.refl 0

/-- A diagram with a component and none without classical crossings has a classical crossing. -/
theorem numClassical_pos (hX : 0 < X.code.numComponentsB)
    (hm : X.numCrossingFreeComponents = 0) : 0 < X.numClassical := by
  by_contra h
  have hV : ∀ c, X.isVirtual c = true := fun c => by
    by_contra hc
    exact h (Finset.card_pos.2 ⟨c, by simpa using hc⟩)
  have hpos := (Arrow.componentCount_diagramCode_pos X).2 hX
  have : IsEmpty X.ClassicalCrossing := ⟨fun c => by simpa [hV c.1] using c.2⟩
  rw [Arrow.componentCount, ← numCrossingFreeComponents_eq, hm] at hpos
  simp [Diagram.numCycles] at hpos

/-- Sawollek's polynomial at `x = (s t)⁻¹`, `y = -t⁻¹`. -/
theorem associated_sawollekPolynomial {R : Type*} [CommRing R] (hX : 0 < X.code.numComponentsB)
    (s t : Rˣ) : Associated (X.sawollekPolynomial (s * t)⁻¹ (-t⁻¹))
      (codeAlexander s t (Arrow.diagramCode X)) := by
  unfold OrientedDiagram.sawollekPolynomial codeAlexander
  by_cases hm : X.numCrossingFreeComponents = 0
  · rw [if_pos ⟨hm, numClassical_pos X hX hm⟩, if_pos (by rwa [← numCrossingFreeComponents_eq])]
    exact (associated_unit_mul_left _ _ (Units.isUnit _)).trans
      (associated_det_blockMatrix_sub_joinMatrix X s t)
  · rw [if_neg fun h => hm h.1, if_neg (by rwa [← numCrossingFreeComponents_eq])]

end Virtual.Alexander
