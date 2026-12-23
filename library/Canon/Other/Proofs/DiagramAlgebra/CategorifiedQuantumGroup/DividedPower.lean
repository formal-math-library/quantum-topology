import Canon.Other.Proofs.DiagramAlgebra.PresentedTwoCategory.Completion
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.DividedIdempotent

/-!
# Divided powers in the categorified quantum group

The idempotent of parallel strands of one label cuts the divided power out of a power of a
generating 1-morphism.
-/

noncomputable section

open CategoryTheory CategoryTheory.Idempotents

namespace Canon

variable {I X k : Type*} [AddCommGroup X] [CommRing k] {D : CartanDatum I}
  {R : RootDatum D X} {P : KLRParameters D k}

namespace CategorifiedQuantumGroup

open TwoPresentation

variable (R P) in
/-- The divided power 1-morphism `E_i^(m) 1_λ` (for `s = + i`) or `F_i^(m) 1_λ` (for `s = - i`):
the summand of the `m`-th power cut out by the nilHecke idempotent, shifted by `-d_i m(m-1)/2`.


-/
def dividedPower (s : SignedIndex I) (m : ℕ) {lam mu : X}
    (h : lam + R.seqWeight (List.replicate m s) = mu) : (presentation R P).Completion lam mu where
  X := (Mat_.embedding _).obj ⟨List.replicate m s, h, -((D.d s.index : ℤ) * m.choose 2)⟩
  p := (Mat_.embedding _).map (TwoPresentation.ShiftedPath.homMk (dividedIdempotentDiagram k R s m)
    (by simpa using dividedIdempotentDiagram_mem R lam s m))
  idem := by
    rw [← Functor.map_comp, TwoPresentation.ShiftedPath.homMk_comp]
    exact congrArg (Mat_.embedding _).map
      (TwoPresentation.ShiftedPath.homMk_eq _ _ (isIdempotent_dividedIdempotentDiagram R P lam s m))

end CategorifiedQuantumGroup

end Canon
