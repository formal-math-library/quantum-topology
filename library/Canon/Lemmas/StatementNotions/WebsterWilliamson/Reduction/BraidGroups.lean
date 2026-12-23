import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.AffineBundle
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.BraidCoordinates
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.OpenPart

/-!
# The groups on the stack of a closed braid

The stack of a closed braid is an affine bundle over the open part of its linear stack. So they have
the same groups.

## Main results

* `WebsterWilliamson.isMapsEquiv_braidStack`
-/

open CategoryTheory

noncomputable section

namespace WebsterWilliamson

open QuotientStack StatementNotions.WebsterWilliamson.Edge

variable {n : ℕ} (w : List (Fin (n - 1) × Bool)) {k : Type} [Field k] [Fintype k] (F : Type)
  [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] [IsAlgClosed F] (ℓ : ℕ) [Fact ℓ.Prime]
  [NeZero (ℓ : k)] (K : Type) [Field K] [Algebra ℤ_[ℓ] K]

/-- The groups on the stack of a closed braid are those of the functions on its linear stack that
vanish on the loci. -/
theorem isMapsEquiv_braidStack :
    IsMapsEquiv ℤ_[ℓ] K (regularFrobenius F ℓ (braidStack.letter w k))
      (constantFunctor F ℓ (braidStack.letter w k) 0 ⋙ DerivedCategory.singleFunctor _ 0)
      (openFrobenius (coordinateExponent (w := w)))
      (constantFunctor F ℓ (fun a ↦ linearStack.coordinate (coordinateExponent (w := w)) ∅ k
        (.inr a)) 0 ⋙ DerivedCategory.singleFunctor _ 0) := by
  let c (a : Fin w.length) :=
    linearStack.coordinate (coordinateExponent (w := w)) (Set.range locus) k (.inr a)
  have h := isMapsEquiv_of_isAffineBundle (F := F) (ℓ := ℓ)
    (isAffineBundle_braidStackToLinearStack w k) K c c
  exact h.symm.trans (isMapsEquiv_openFrobenius _ K)

end WebsterWilliamson
