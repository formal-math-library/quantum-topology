/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.GeneratorStagesCrossing
import Canon.Lemmas.OblomkovRozansky.Markov.CrossingLoci
import Canon.Lemmas.OblomkovRozansky.Markov.FlattenLeft
import Canon.Lemmas.OblomkovRozansky.Markov.StepObjects

/-!
# The crossing and the other factors on three copies

The two sides of the step of a crossing are, up to the order of their factors, a crossing on two
of the three copies beside the other factors.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `OblomkovRozansky.Markov.threeFactor`, `OblomkovRozansky.Markov.threeRest`: those of rank
  `n + 1`.
* `OblomkovRozansky.Markov.midFactor`, `OblomkovRozansky.Markov.midRest`: those of rank `n`.
-/

noncomputable section

open Matrix MatrixFactorization MatrixFactorization.BorelSpace
open EquivariantFactorization (tensorObj)

namespace OblomkovRozansky.Markov

variable {n : ℕ}

/-- The potential vanishes on a graph. -/
theorem potential_eq_zero_of_adjointY {m : ℕ} {z : (configurationSpace m 2).Point}
    (h : adjointY 0 z = adjointY 1 z) : potential m z = 0 := by
  rw [potential_eq_trace, (adjointY_eq_iff z).1 h, Matrix.mul_zero, Matrix.trace_zero]

/-- The crossing on the middle and first frames. -/
abbrev threeFactor (G' : MixedFactorization (configurationSpace (n + 1) 2)
    (potential (n + 1))) :=
  (threePair n ![1, 0]).pullbackObj G' (exists_constantLift rfl _)

/-- The other factors in rank `n + 1`. -/
abbrev threeRest (X : MixedFactorization (configurationSpace n 2) (potential n))
    (E : MixedFactorization (configurationSpace (n + 1) 2) (potential (n + 1))) :=
  tensorObj
    ((threeOuter n).pullbackObj (tensorObj (blockPullback X) (ratioObj n))
      (exists_constantLift rfl _))
    ((threePair n ![2, 1]).pullbackObj E (exists_constantLift rfl _))

theorem potential_threeFactor (z : (threeStrands n).Point) :
    potential (n + 1) ((threePair n ![1, 0]).toFun z) +
      ((potential n ((framedBlock n).toFun ((threeOuter n).toFun z)) +
          (0 : (framedStrands n).Point → ℂ) ((threeOuter n).toFun z)) +
        potential (n + 1) ((threePair n ![2, 1]).toFun z)) = 0 :=
  (add_comm _ _).trans ((add_assoc _ _ _).trans (potential_blockThree z))

/-- On the graph of the crossing the other factors are of potential zero. -/
theorem potential_threeRest {j : Fin n} {z : (threeStrands n).Point} (hz : z ∈ threeGraph j) :
    (potential n ((framedBlock n).toFun ((threeOuter n).toFun z)) +
        (0 : (framedStrands n).Point → ℂ) ((threeOuter n).toFun z)) +
      potential (n + 1) ((threePair n ![2, 1]).toFun z) = 0 := by
  simpa [potential_eq_zero_of_adjointY hz.2] using potential_threeFactor z

/-- Constants have fixed lifts where the strongly acting group is trivial. -/
theorem exists_trivialLift {m l' : ℕ} {G₁ : Type} [Group G₁] {R₁ : Subalgebra ℂ (G₁ → ℂ)}
    {T : BorelSpace G₁ R₁ (n + 1) l'} (φ : CopyMap T (configurationSpace n m).inflate)
    {F : (configurationSpace n m).Point → ℂ}
    {G : MixedFactorization (configurationSpace n m) F} (hG : G.LeftTrivial)
    (w : G.carrier) :
    ∃ a ∈ regularMaps (configurationSpace n m).inflate.ring (inflateObj G).carrier,
      (∀ (r : Root (n + 1) l') t, (configurationSpace n m).inflate.mapRep (inflateObj G).rep
          (φ.rootPart r t) a = a) ∧
        ∀ z, a (φ.toFun z) = w := by
  refine ⟨fun _ => w, const_mem_regularMaps w, fun r t => ?_, fun _ => rfl⟩
  refine (mapRep_inflate (S := configurationSpace n m) (ρ := G.rep) _ _).trans ?_
  funext z
  rw [mapRep_apply]
  refine Eq.trans (congrArg (fun h => G.rep h w) ?_) (hG (φ.groupPart (rootSubgroup r t)) w)
  exact Prod.ext rfl (Prod.ext (funext fun _ => map_one borelDropFirst) rfl)

/-- The crossing of rank `n` on the first and middle frames. -/
abbrev midFactor (G : MixedFactorization (configurationSpace n 2) (potential n))
    (hG : G.LeftTrivial) :=
  (midPair n).pullbackObj (inflateObj G) (exists_trivialLift (midPair n) hG)

/-- The other factors in rank `n`. -/
abbrev midRest (X : MixedFactorization (configurationSpace n 2) (potential n))
    (E : MixedFactorization (configurationSpace (n + 1) 2) (potential (n + 1))) :=
  tensorObj
    ((midTotal n).pullbackObj (inflateObj ((proj23 n).pullbackObj X))
      (exists_inflateLift (midTotal n) 2 midTotal_g_two ((proj23 n).pullbackObj X).rational))
    ((midOuter n).pullbackObj (outerFactors E) (exists_constantLift rfl _))

theorem potential_midFactor (p : (midStrands n).Point) :
    potential n ((midPair n).toFun p) +
      (potential n ((proj23 n).toFun ((midTotal n).toFun p)) +
        ((0 : (framedStrands n).Point → ℂ) ((midOuter n).toFun p) +
          potential (n + 1)
            (((forgetVector (n + 1) 2).comp (framedSwap (n + 1))).toFun
              ((midOuter n).toFun p).1))) = 0 := by
  rw [← add_assoc,
    show potential n ((midPair n).toFun p) + potential n ((proj23 n).toFun ((midTotal n).toFun p)) =
      potential n ((proj13 n).toMorphism.toFun ((midTotal n).toFun p)) from potential_proj_add n _]
  exact potential_blockMid p

/-- On the graph of the crossing the other factors are of potential zero. -/
theorem potential_midRest {i : Fin (n - 1)} {p : (midStrands n).Point} (hp : p ∈ midGraph i) :
    potential n ((proj23 n).toFun ((midTotal n).toFun p)) +
      ((0 : (framedStrands n).Point → ℂ) ((midOuter n).toFun p) +
        potential (n + 1)
          (((forgetVector (n + 1) 2).comp (framedSwap (n + 1))).toFun
            ((midOuter n).toFun p).1)) = 0 := by
  have h := potential_midFactor p
  rwa [show potential n ((midPair n).toFun p) = 0 from potential_eq_zero_of_adjointY hp.2,
    zero_add] at h

end OblomkovRozansky.Markov
