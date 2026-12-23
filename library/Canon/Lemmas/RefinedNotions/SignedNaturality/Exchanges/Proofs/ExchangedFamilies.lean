/-
Circles of the three handlebodies of an exchange of pairs.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.RightMorphism

/-!
# Exchanged families

Two pairs of handlebodies have a common first one, and the second ones differ by an exchange of some
circles for dual ones.

## Main definitions

* `RefinedNotions.SignedNaturality.AreExchanged`: families of circles of the three handlebodies with
  guarded periodic domains.
-/

open Canon FloerAnalysis FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality BasedSurface
open scoped Manifold ContDiff

namespace RefinedNotions.SignedNaturality

/-- `S` and `S'` are the generators of two pairs of handlebodies with a common first one, of which
the second one is an exchange of the first.  The families `c` with `σ a = 0` are circles of the
common handlebody, those with `σ a = 1` and with `σ a = 2` are circles of the two others, and their
periodic domains are guarded. -/
def AreExchanged {E : PointedDiagram} (m : Fin E.k) (S S' : TupleSystem E) {N : ℕ}
    (c : Fin N → CircleFamily E) (σ : Fin N → Fin 3) : Prop :=
  E.k = 1 ∧ ∃ (F : BasedSurface) (d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F) (P Q : BodyPair F),
    F.IsReadOn (E.w m) d ∧ P.IsExchange Q ∧ S = pairTuples d m P ∧ S' = pairTuples d m Q ∧
      IsExchangeFamily d m P Q c σ

end RefinedNotions.SignedNaturality
