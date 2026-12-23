import Canon.Other.Proofs.FiniteType.Goussarov.CkMove
import Canon.Other.Proofs.FiniteType.Goussarov.ProperVassiliev
import Canon.Other.Proofs.Lemmas.FiniteType.Goussarov.CkEquivalentVk

/-!
# Proof that `C_{k+1}`-equivalence implies `V_k`-equivalence
-/

open scoped Manifold ContDiff

namespace Canon

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace H M]
  [IsManifold J ∞ M] {c a : ℕ}

/-- Links that are `C_{k+1}`-equivalent are `Vₖ`-equivalent, and so no invariant of type `k`
separates them.

Route: as in the source it is enough that one simple move changes the class by an element of the
step `k + 1`, which is `BraidWord.IsTreeWord.single_sub_single_mem`. Departure: in place of
the source's Theorem 6.7, which rewrites clasper schemes, the braid of a tree is read as an
iterated commutator of clasps, trivial up to `k + 1` double points (`IsTreeWord.isTrivialUpTo`), and
layers with double points in the ball are singular links (`sum_relinkClass_mem`). -/
theorem isVkEquivalent_of_isCkEquivalent_proved {o : ManifoldOrientation J M} {k : ℕ}
    {L L' : ProperLink J M c a} (h : L.IsCkEquivalent o (k + 1) L') :
    IsVkEquivalent o k L L' ∧ ∀ (A : Type*) [AddCommGroup A]
      (v : (ProperLinkType J M c a →₀ ℤ) →+ A), IsProperLinkTypeInvariant o k v →
        v (Finsupp.single (Quot.mk _ L) 1) = v (Finsupp.single (Quot.mk _ L') 1) :=
  isVkEquivalent_of_isCkEquivalent_succ h

end Canon
