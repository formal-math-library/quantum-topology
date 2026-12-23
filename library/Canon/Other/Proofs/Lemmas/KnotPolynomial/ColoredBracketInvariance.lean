import Canon.Other.Proofs.Lemmas.Knot.GridCable.Moves
import Canon.Other.Proofs.Lemmas.Knot.ReidemeisterInvariance
import Canon.Other.Proofs.Lemmas.KnotPolynomial.AdequateColoredJones
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ColoredJonesSymmetry

/-!
# The coloured bracket under regular isotopy

The bracket of the cable of a knot diagram with any number of parallels is unchanged by the second
and third moves, so the coloured bracket and the coloured Jones polynomial are invariants of
regular isotopy of knot diagrams.
-/

namespace Canon.LinkDiagram

variable {D D' : LinkDiagram}

/-- Diagrams whose cables with the same number of parallels of every component have equal
brackets have equal coloured brackets, if they are knot diagrams. -/
theorem coloredBracket_eq_of_cable_eq (hD : D.IsKnotDiagram) (hD' : D'.IsKnotDiagram)
    (h : ∀ m : ℕ, 0 < m →
      (D.cable fun _ => m).kauffmanBracket = (D'.cable fun _ => m).kauffmanBracket)
    (N : ℤ) : (D.coloredBracket fun _ => N) = D'.coloredBracket fun _ => N := by
  rw [coloredBracket_eq_sum_cable hD, coloredBracket_eq_sum_cable hD', Polynomial.sum_def,
    Polynomial.sum_def]
  refine Finset.sum_congr rfl fun m _ => ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [cable_zero_kauffmanBracket, cable_zero_kauffmanBracket]
  · rw [h m hm]

/-- A second move of knot diagrams keeps the coloured bracket. -/
theorem IsReidemeisterTwo.coloredBracket_eq (h : D.IsReidemeisterTwo D') (hD : D.IsKnotDiagram)
    (N : ℤ) : (D.coloredBracket fun _ => N) = D'.coloredBracket fun _ => N :=
  coloredBracket_eq_of_cable_eq hD (h.toUnoriented.numComponents_eq.trans hD) (fun m hm =>
    haveI : NeZero m := ⟨hm.ne'⟩
    h.kauffmanBracket_gridCable_eq (D.isGridCable_cable m) (D'.isGridCable_cable m)) N

/-- A third move of knot diagrams keeps the coloured bracket. -/
theorem IsReidemeisterThree.coloredBracket_eq (h : D.IsReidemeisterThree D')
    (hD : D.IsKnotDiagram) (N : ℤ) :
    (D.coloredBracket fun _ => N) = D'.coloredBracket fun _ => N :=
  coloredBracket_eq_of_cable_eq hD (h.toUnoriented.numComponents_eq.trans hD) (fun m hm =>
    haveI : NeZero m := ⟨hm.ne'⟩
    h.kauffmanBracket_gridCable_eq (D.isGridCable_cable m) (D'.isGridCable_cable m)) N

/-- A second move of knot diagrams keeps the coloured Jones polynomial. -/
theorem IsReidemeisterTwo.coloredJones_eq (h : D.IsReidemeisterTwo D') (hD : D.IsKnotDiagram)
    (n : ℤ) : D.coloredJones n = D'.coloredJones n := by
  rw [coloredJones, coloredJones, h.writhe_eq, h.coloredBracket_eq hD]

/-- A third move of knot diagrams keeps the coloured Jones polynomial. -/
theorem IsReidemeisterThree.coloredJones_eq (h : D.IsReidemeisterThree D') (hD : D.IsKnotDiagram)
    (n : ℤ) : D.coloredJones n = D'.coloredJones n := by
  rw [coloredJones, coloredJones, h.writhe_eq, h.coloredBracket_eq hD]

/-- Regularly isotopic knot diagrams have the same coloured Jones polynomials. -/
theorem RegularEquiv.coloredJones_eq (h : D.RegularEquiv D') (hD : D.IsKnotDiagram) (n : ℤ) :
    D.coloredJones n = D'.coloredJones n := by
  let f : LinkDiagram → ℕ × LaurentPolynomial ℤ := fun E =>
    (E.numComponents, if E.numComponents = 1 then E.coloredJones n else 0)
  have hf : f D = f D' := by
    refine eqvGen_planarStep_invariant f (fun E E' hi => ?_) (fun E E' hr => ?_) h
    · simp only [f, hi.toUnoriented.numComponents_eq, hi.coloredJones_eq]
    · have hc : E'.numComponents = E.numComponents := by
        rcases hr with h | h
        exacts [h.toUnoriented.numComponents_eq, h.toUnoriented.numComponents_eq]
      simp only [f, hc]
      split_ifs with hE
      · rcases hr with h | h
        exacts [by rw [h.coloredJones_eq hE n], by rw [h.coloredJones_eq hE n]]
      · rfl
  have hD' : D'.numComponents = 1 := (congrArg Prod.fst hf).symm.trans hD
  have h2 := congrArg Prod.snd hf
  simpa [f, show D.numComponents = 1 from hD, hD'] using h2

end Canon.LinkDiagram
