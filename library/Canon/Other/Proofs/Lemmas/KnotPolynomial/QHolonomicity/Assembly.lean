import Canon.Other.Proofs.Lemmas.KnotPolynomial.QHolonomicity.ColoredValue
import Canon.Other.Proofs.Lemmas.KnotPolynomial.QHolonomicity.GrowthBridge

/-!
# The coloured Jones function from the state sums of the cables

If the brackets of the cables are the cabled state sums and the Chebyshev combinations of these are
the state sums on irreducible modules, the coloured Jones function is q-holonomic: it is the
restriction of the coloured value to natural dimensions.
-/

noncomputable section

open Polynomial

namespace Canon.QHolonomicity

theorem bracketUnit_zpow_inj : ∀ k : ℤ, bracketUnit ^ k = 1 → k = 0 :=
  fun _ => bracketUnit_zpow_eq_one

/-- The coloured Jones function of a diagram whose decorated brackets are the state sums on
irreducible modules is q-holonomic. -/
theorem isQHolonomic_coloredJonesFunction_of {p : ℕ} (D : LinkDiagram) (e : Fin p ≃ D.Component)
    (s : Fin D.numCrossings × Bool → ℤ)
    (h : ∀ n : D.Component → ℕ,
      intLaurentToRatFunc (D.coloredBracket fun i => (n i : ℤ) - 1) =
        irreducibleStateSum bracketUnit D s (fun i => (n i : ℤ)) *
          ∏ k, qInt (-bracketUnit ^ 2) (n (Sum.inr k) : ℤ)) :
    IsQHolonomic (D.coloredJonesFunction e) := by
  refine isQHolonomic_of_isQBounded rootToRatFunc_injective
    ((isQBounded_coloredValue bracketUnit_zpow_inj D s).reindex e.symm) (k := 4)
    rootToRatFunc_algebraMap_T fun n => ?_
  rw [rootToRatFunc_apply]
  rw [LinkDiagram.coloredJonesFunction, RingEquiv.symm_apply_apply,
    LinkDiagram.framedColoredJones, map_mul, h, coloredValue, mul_assoc]
  congr 1
  rw [map_prod, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [eq_intCast, map_intCast, Function.comp_apply, ← zpow_mul, mul_comm]
  rcases Int.even_or_odd ((D.selfWrithe i + 1) * ((n (e.symm i) : ℤ) - 1)) with hev | hodd
  · rw [Int.negOnePow_even _ hev, Even.neg_one_zpow hev]
    simp
  · rw [Int.negOnePow_odd _ hodd, Odd.neg_one_zpow hodd]
    simp

end Canon.QHolonomicity

end
