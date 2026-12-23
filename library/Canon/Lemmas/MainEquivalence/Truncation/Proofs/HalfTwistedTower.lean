import Canon.Lemmas.MainEquivalence.Crystals.OpenParts
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.HalfTwisted
import Canon.Lemmas.MainEquivalence.Truncation.Proofs.Tower

/-!
# Truncations of half-twisted crystals

Let the gerbe of square roots of a line on a prestack be the union of an increasing sequence of open
parts. If the crystals on each part that vanish on the part before are the upper half of a
t-structure, then so are the half-twisted crystals that vanish on any of the parts.

## Main results

* `SatakeTheory.MainEquivalence.exists_tStructure_halfTwisted_tower`
-/

noncomputable section

universe u

open CategoryTheory SSet Triangulated
open DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsStatement
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open SatakeTheory.OneLabel (ZeroOver)

namespace SatakeTheory.MainEquivalence

/-- **Truncations of half-twisted crystals** along an increasing sequence of open parts of the
gerbe. -/
theorem exists_tStructure_halfTwisted_tower {k : Type u} [Field k] [CharZero k]
    {X : ClassicalPrestack k} (L : StackLine X) {U : ℕ → ObjectProperty (squareRootGerbe L).obj}
    (hmono : Monotone U) (hU : ∀ m, (squareRootGerbe L).IsOpenPart (U m))
    (hX : ∀ a : (squareRootGerbe L).obj, IsReduced ((squareRootGerbe L).p.obj a) →
      ∃ x : (squareRootGerbe L).obj, Algebra.FiniteType k ((squareRootGerbe L).p.obj x) ∧
        Nonempty (x ⟶ a))
    (hcov : ∀ x : (squareRootGerbe L).obj, Algebra.FiniteType k ((squareRootGerbe L).p.obj x) →
      ∃ m, U m x)
    (hstep : ∀ m, ∃ t : TStructure (StableHomotopy (isStableCategory_qcoh
        (restrictPoints (squareRootGerbe L) (U (m + 1)) (hU _).of_hom).deRham)),
      ∀ n F, t.ge n F ↔ ZeroOver {a | U m ((restrictPointsι _ _ (hU _).of_hom).obj a)} F) (m : ℕ) :
    ∃ t : TStructure (StableHomotopy (isStableCategory_halfTwisted L)),
      ∀ n F, t.ge n F ↔ ZeroOver {a | U m a} ((ofHalfTwisted L).obj F) := by
  obtain ⟨t, ht⟩ := exists_tStructure_tower (fun m => (hU m).of_hom) hmono
    (fun m => (hU m).cutOut hX) (fun a ha => by
      obtain ⟨x, hx, ⟨f⟩⟩ := hX a ha
      exact (hcov x hx).imp fun m hm => (hU m).of_hom f hm) hstep m
  obtain ⟨s, hs⟩ := exists_tStructure_halfTwisted L t
  exact ⟨s, fun n F => (hs n F).2.trans (ht n _)⟩

end SatakeTheory.MainEquivalence

end
