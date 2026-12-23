import Canon.HigherFusion.Condensation.Proofs.Calculus.Calculus
import Canon.HigherFusion.Condensation.Proofs.Existence.Homotopic
import Canon.HigherFusion.Condensation.Proofs.Invariance
import Canon.HigherFusion.Ribbon.FixedPoint.Proofs.CellValues
import Canon.Lemmas.Supplements.IdempotentCompletion.Basic

/-!
# Idempotent completions up to equivalence

Equivalences after a functor do not change whether it is an idempotent completion, and neither do
homotopies.

## Main results

* `Supplements.isIdempotentCompletion_comp_iff`
* `Supplements.isIdempotentCompletion_iff_of_π₀_eq`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherFusion
open HigherCat.NUpleSimplicialSpace (objMap)

namespace HigherFusion.Condensation

/-- Composition with a levelwise weak equivalence does not change whether all objects are
condensates of images. -/
theorem condensatesExhaust_comp_iff {n : ℕ} {X Y Z : NUpleSimplicialSpace.{u} n} (f : X ⟶ Y)
    (w : Y ⟶ Z) (hY : IsCompleteNFoldSegal Y) (hZ : IsCompleteNFoldSegal Z)
    (hw : ∀ K, IsWeakEquivalence (w.app K)) :
    CondensatesExhaust f ↔ CondensatesExhaust (f ≫ w) := by
  have kY (K) : SSet.KanComplex (Y.obj K) := hY.2.1 K.unop
  have kZ (K) : SSet.KanComplex (Z.obj K) := hZ.2.1 K.unop
  refine ⟨fun h z => ?_, fun h y => ?_⟩
  · obtain ⟨b, hb⟩ := (hw (op (zeroIndex n))).bijective_mapπ₀.2 (SSet.π₀.mk z)
    obtain ⟨y, rfl⟩ := b.mk_surjective
    obtain ⟨x, hx⟩ := h y
    exact ⟨x, condenses_congr hZ.1 kZ rfl hb (condenses_map w hx)⟩
  · obtain ⟨x, hx⟩ := h (objMap w y)
    exact ⟨x, condenses_of_levelwise w hY.1 hZ.1 kY kZ hw hx⟩

end HigherFusion.Condensation

namespace Supplements

open HigherFusion.Condensation

variable {Y Y' Y'' : NUpleSimplicialSpace.{0} 3}

/-- Composition with an equivalence does not change whether a functor is an idempotent
completion. -/
theorem isIdempotentCompletion_comp_iff (φ : Y ⟶ Y') (v : Y' ⟶ Y'') (hY : IsKMonoidal 2 0 Y)
    (hY' : IsKMonoidal 2 0 Y') (hY'' : IsKMonoidal 2 0 Y'')
    (hv : ∀ k, IsWeakEquivalence (v.app k)) :
    IsIdempotentCompletion φ ↔ IsIdempotentCompletion (φ ≫ v) := by
  have h := isCompleteNFoldSegal_underlying hY'
  have h' := isCompleteNFoldSegal_underlying hY''
  exact and_congr (isFullyFaithful_comp_iff _ (Functor.whiskerLeft _ v)
    (isCompleteNFoldSegal_underlying hY).1 h.1 h'.1 fun _ => hv _)
    (and_congr (condensatesExhaust_comp_iff _ (Functor.whiskerLeft _ v) h h' fun _ => hv _)
      (isCondensationComplete_iff_of_levelwise (Functor.whiskerLeft _ v) h h' fun _ => hv _))

/-- Homotopic functors of rigid braided categories are idempotent completions at the same time. -/
theorem isIdempotentCompletion_iff_of_π₀_eq (hY : IsKMonoidal 2 0 Y) (hY' : IsKMonoidal 2 0 Y')
    (ha : HasAdjoints Y') (fY' : Canon.IsInjectivelyFibrant Y') {φ φ' : Y ⟶ Y'}
    (h : SSet.π₀.mk (coherentNat.ofNatTrans φ) = SSet.π₀.mk (coherentNat.ofNatTrans φ')) :
    IsIdempotentCompletion φ ↔ IsIdempotentCompletion φ' := by
  obtain ⟨P, H, e, kP, he, rfl, rfl⟩ := exists_pathLift_of_π₀_eq fY' h
  have hP := (isKMonoidal_and_hasAdjoints_iff (e 0) kP (fun _ => hY'.1.2.1 _) (he 0)).2 ⟨hY', ha⟩
  exact (isIdempotentCompletion_comp_iff H (e 0) hY hP.1 hY' (he 0)).symm.trans
    (isIdempotentCompletion_comp_iff H (e 1) hY hP.1 hY' (he 1))

end Supplements
