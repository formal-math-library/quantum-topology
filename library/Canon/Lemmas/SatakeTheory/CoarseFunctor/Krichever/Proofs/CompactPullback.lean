import Canon.Lemmas.FurtherTheory.InfinityCat.AdjointGeneration
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.ChartCoefficients
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Prestacks.Proofs.ColourClasses
import Canon.Lemmas.SatakeTheory.DeRhamLine.ConstantSheaves
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.GluedCompact

/-!
# Compact sheaves and isomorphisms of prestacks

Pullback along an isomorphism of prestacks keeps compact sheaves and sheaves without maps to
constant ones.

## Main results

* `SatakeTheory.CoarseFunctor.factorsFiniteSums_hoPull_of_isIso`
* `SatakeTheory.CoarseFunctor.subsingleton_hoPull_hom_toPoint`
-/

universe u

open CategoryTheory Limits DerivedGeometry DerivedGeometry.Prestack InfinityCat
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] {X Y : Prestack k} (r : X ⟶ Y) [IsIso r]
  {K : StableHomotopy (isStableCategory_qcoh Y)}

/-- Pullback along an isomorphism is an equivalence. -/
theorem isEquivalence_hoPull_of_isIso : (hoPull r).IsEquivalence :=
  have := quasicategory_dgAlgebra k
  have := (isStableCategory_qcoh X).quasicategory
  have := (isStableCategory_qcoh Y).quasicategory
  isEquivalence_hoFunctor_map
    (isEquivalence_underlyingPullback_of_isIso (isCoCartesianFamily_moduleFamilyProj k) r)

/-- Pullbacks of compact sheaves along isomorphisms are compact. -/
theorem factorsFiniteSums_hoPull_of_isIso (hK : factorsFiniteSums.{u} _ K) :
    factorsFiniteSums.{u} _ ((hoPull r).obj K) := by
  have := isEquivalence_hoPull_of_isIso r
  have (Y : Prestack k) := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1}
    (hC := isStableCategory_qcoh Y) (isCocomplete_qcoh _)
  have a : hoPull r ⊣ (hoPull r).inv := (hoPull r).asEquivalence.toAdjunction
  have := a.right_adjoint_additive
  exact Triangulated.factorsFiniteSums_obj a hK

/-- Pullbacks along isomorphisms of sheaves without maps to constant ones have no such maps. -/
theorem subsingleton_hoPull_hom_toPoint
    (hK : ∀ V, Subsingleton (K ⟶ (hoPull (toPoint _)).obj V)) (V) :
    Subsingleton ((hoPull r).obj K ⟶ (hoPull (toPoint _)).obj V) :=
  have := isEquivalence_hoPull_of_isIso r
  ((hoPullComp (comp_toPoint r)).app V).homToEquiv.symm.subsingleton_congr.2
    (hoPull r).map_surjective.subsingleton

end SatakeTheory.CoarseFunctor

end
