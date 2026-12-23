/-
Ends beside the linearised monopole equations which turn near static limits.
-/
import Canon.Lemmas.MonopoleFloer.Signs.CarriedTerms
import Canon.Lemmas.MonopoleFloer.Signs.OppositeTurns
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.TurningEnds

/-!
# Ends which gauge transformations turn near static limits

Static limits of a line stand beside the linearised monopole equations, which are read backwards. A
path of gauge transformations begins at the identity and turns the terms of these equations. The
turned terms stay near given static limits, and the couplings may change as well.

## Main definition

* `FurtherProofs.MonopoleKnot.SliceDatum.IsNearTurn`: such ends.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.IsNearTurn.isTurningEnd`: **they turn near static
  limits.**
-/

open MeasureTheory UniformSpace
open FurtherProofs.InstantonKnot
open private continuous_turnValues turnValues_one from
  Canon.Lemmas.MonopoleFloer.Signs.OppositeTurns

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {H₁ : Type} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [CompleteSpace H₁]

/-- **The gauge transformations `u` turn the end `a` near the static limits `a₀`.** The end `s` is
the turned end with other couplings, and `t` is the limit at the beginning of `a`. -/
structure IsNearTurn (ε M : ℝ) (R₁ : PathOperator H₁) (β : D.ZeroTerm) (t : D.Limit)
    (u : unitInterval → D.turns) (a s : MovedEnd H₁ (Completion (SmoothSection D.pairs)))
    (a₀ : CoupledEnd H₁ (Completion (SmoothSection D.pairs))) : Prop where
  turn_zero : u 0 = 1
  continuous_turn : Continuous fun z : unitInterval × D.Slice => ((u z.1).1 z.2 : ℂ)
  continuous_limit : Continuous fun z => Limit.term (u z • t)
  fst_eq : s.β₁ = a.β₁
  carriesOpposite (z : unitInterval) : CarriesOpposite β (u 1) (a.terms z) (s.terms z)
  fst_eq' : a₀.β₁ = a.β₁
  coupling_eq : a₀.n = a.n
  coupling_eq' : a₀.n' = a.n'
  isSmallTermWith {z : unitInterval} {b : D.ZeroTerm} (h : CarriesOpposite β (u z) a.β₂ b) :
    IsSmallTermWith ε M (oppositeOperator (D.green β)) (a₀.β₂.compLpL 2 volume)
      ((b - a₀.β₂).compLpL 2 volume)
  areNearCouplings : a₀.AreNearCouplings ε R₁ s.n s.n'

variable {ε M : ℝ} {R₁ : PathOperator H₁} {β : D.ZeroTerm} {t : D.Limit}
  {u : unitInterval → D.turns} {a s : MovedEnd H₁ (Completion (SmoothSection D.pairs))}
  {a₀ : CoupledEnd H₁ (Completion (SmoothSection D.pairs))}

/-- **Gauge transformations turn ends** near static limits. -/
theorem IsNearTurn.isTurningEnd (h : IsNearTurn ε M R₁ β t u a s a₀)
    (hβ : (D.line (.const ℝ β)).IsInvertible) (ha : a.start = β - t.term)
    (hi : ∀ z, (greenOperator (oppositeOperator (D.green β)) (.const ℝ (a.terms z))).IsInvertible) :
    IsTurningEnd ε M R₁ (oppositeOperator (D.green β)) a₀ a s (fun z => turnValues (u z))
      (fun z => (turnTerm (u z) β - β) ∘L turnValues (u z)) fun z => β - Limit.term (u z • t) where
  fst_eq := h.fst_eq'.symm
  fst_eq' := h.fst_eq.trans h.fst_eq'.symm
  coupling_eq := h.coupling_eq.symm
  coupling_eq' := h.coupling_eq'.symm
  areNearCouplings := h.areNearCouplings
  isInvertible := hi
  continuous_turn := continuous_turnValues h.continuous_turn
  continuous_start := continuous_const.sub h.continuous_limit
  turn_zero := by rw [h.turn_zero]; exact turnValues_one
  start_eq := by rw [h.turn_zero, one_smul, ha]
  isTurn z := isTurn_opposite hβ (u z)
  comp_start z := ha ▸ turnValues_comp_opposite (u z) t
  comp_terms := h.carriesOpposite
  isSmallTermWith := h.isSmallTermWith

end FurtherProofs.MonopoleKnot.SliceDatum
