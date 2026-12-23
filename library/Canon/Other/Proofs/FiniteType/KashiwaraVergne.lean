import Canon.Other.Proofs.FiniteType.KashiwaraVergne.Derivation

/-!
# The generalised Kashiwara–Vergne problem

We define solutions of the generalised Kashiwara–Vergne problem and their Duflo functions, and
the automorphism in three variables that such a solution gives, which solves the pentagon
equation.
-/

namespace Canon

noncomputable section

open FreeSeries GradedCompletion

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The difference `F (x + y) - log (exp x * exp y)` for `F = exp u`. -/
def hausdorffDefect (u : TangentialDerivation R 2) : FreeSeries R (Fin 2) :=
  u.exp (var 0 + var 1) - bch R

/-- The map `δ̃` from series in one variable to cyclic words in two: it sends `a` to the class of
`a(x) + a(y) - a(log (exp x * exp y))`.


-/
def twistedCoboundary (a : PowerSeries R) : CyclicWords R (Fin 2) :=
  CyclicWords.tr R (Fin 2)
    (evalSeries (var 0) (component_zero_var 0) a + evalSeries (var 1) (component_zero_var 1) a -
      evalSeries (bch R) (component_zero_bch R) a)

/-- The tangential automorphism `F = exp u` in two variables solves the generalised
Kashiwara–Vergne problem: it sends `x + y` to `log (exp x * exp y)` and its Jacobian lies in the
image of `δ̃`.

-/
def IsKashiwaraVergneSolution (u : TangentialDerivation R 2) : Prop :=
  hausdorffDefect u = 0 ∧ u.jacobian ∈ Set.range (twistedCoboundary (R := R))

/-- The series `a` is a Duflo function of the solution `F = exp u` of the generalised
Kashiwara–Vergne problem: it has no terms of degree 0 or 1 and `j F = δ̃ a`.

-/
def IsDufloFunction (u : TangentialDerivation R 2) (a : PowerSeries R) : Prop :=
  IsKashiwaraVergneSolution u ∧ PowerSeries.coeff 0 a = 0 ∧ PowerSeries.coeff 1 a = 0 ∧
    u.jacobian = twistedCoboundary a

/-- The evaluation `Φ(t^{1,2}, t^{2,3})` of a series in two variables at the derivations
`t^{1,2} = (y, x, 0)` and `t^{2,3} = (0, z, y)` of the series in three variables: a word becomes
the composite of the derivations, the right factor acting first.

-/
def exchangeEval (Φ : FreeSeries R (Fin 2)) : Module.End R (FreeSeries R (Fin 3)) :=
  evalOperators
    ![(TangentialDerivation.exchange.pullback ![some 0, some 1, none]).toEnd,
      (TangentialDerivation.exchange.pullback ![none, some 0, some 1]).toEnd] Φ

/-- The tangential automorphism `F = exp u` in two variables gives rise to the automorphism `Φ`
in three: `Φ = (F^{12,3})⁻¹ (F^{1,2})⁻¹ F^{2,3} F^{1,23}`, products being composites with the
right factor acting first.


-/
def IsInducedBy (u : TangentialDerivation R 2)
    (Φ : Module.End R (FreeSeries R (Fin 3))) : Prop :=
  (u.pullback ![some 0, some 1, none]).exp.toLinearMap ∘ₗ
      (u.pullback ![some (0 : Fin 2), some 0, some 1]).exp.toLinearMap ∘ₗ Φ =
    (u.pullback ![none, some 0, some 1]).exp.toLinearMap ∘ₗ
      (u.pullback ![some (0 : Fin 2), some 1, some 1]).exp.toLinearMap

end

end Canon
