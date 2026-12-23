import Canon.LanglandsStatement.SatakeFunctor.SatakeMap
import Canon.Lemmas.InfinityCat.Generation.PreservesCoproducts
import Canon.Lemmas.SatakeTheory.Existence.FiniteFiberSums
import Canon.Lemmas.SatakeTheory.Existence.OneLabelMap
import Canon.Lemmas.SatakeTheory.Existence.Pairs.MapSums
import Canon.Lemmas.SatakeTheory.Unique.OneLabelUnique

/-!
# Finite sums in images of monoidal functors to the objects over one label

A map of families that preserves small colimits in the fibres carries monoidal functors to the
objects over one label that keep finite sums to such functors.

## Main results

* `SatakeTheory.OneLabelFunctor.preservesFiniteCoproducts_map`
-/

universe u v₁ u₁

open CategoryTheory Limits SSet Simplicial InfinityCat LanglandsStatement MonoidalCategory
open LanglandsTheory.UnitAssociative (steps)
open SSet.Truncated (mapHomotopyCategory)

noncomputable section

namespace SatakeTheory.OneLabelFunctor

variable {A B : SSet.{u + 1}} [Quasicategory A] [Quasicategory B]
  {p : A ⟶ nerve FactorisationOperad.{u + 1}} {q : B ⟶ nerve FactorisationOperad.{u + 1}}
  [InnerFibration p] [InnerFibration q] {Φ : A ⟶ B} (hΦ : PreservesValuesAndColimits p q Φ)
  (hA : ∀ s, SSet.IsCocomplete.{u} (fibre p s : SSet.{u + 1}))
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] (F : OneLabelFunctor C (indexFunctor p))
  (hT : mapHomotopyCategory ((truncation 2).map Φ) ⋙ indexFunctor q = indexFunctor p)
  (hk : ∀ ⦃R S : FactorisationOperad.{u + 1}⦄ (f : R ⟶ S) x,
    KeepsAt (indexFunctor p) (indexFunctor q) (mapHomotopyCategory ((truncation 2).map Φ)) f x)
  (hP : HasTuples (indexFunctor p)) (hQ : HasTuples (indexFunctor q))

include hΦ hA in
/-- **Images of functors that keep finite sums** keep finite sums. -/
theorem preservesFiniteCoproducts_map [PreservesFiniteCoproducts F.toFiber] :
    PreservesFiniteCoproducts (F.map hT hk hP hQ).toFiber := by
  obtain ⟨h, -, hc⟩ := hΦ
  let s : (nerve FactorisationOperad.{u + 1}) _⦋0⦌ := nerveEquiv.symm (steps 1)
  refine preservesFiniteCoproducts_of_isFiberSum fun {Λ : Type u} _ {V a} i hi => ?_
  have hs := isFiberSum_of_preservesFiniteCoproducts (F := F.toFiber) i hi.some
  have := quasicategory_fibre p s
  have := quasicategory_fibre q s
  have : PreservesColimitsOfShape (Discrete Λ)
      (mapHomotopyCategory ((truncation 2).map (fibreMap Φ h s))) :=
    DiscreteDiagram.preservesCoproducts _ (hA s)
      (fun J hJ D d hD => (preservesSmallColimits_iff.{u} _).1 (hc s) _ (fun _ => hJ) D d hD) Λ
  exact isFiberSum_map_of_fibre h (G := fibreMap Φ h s) (Subcomplex.lift_ι _ _) (F.toFiber.obj a).2
    (fun l => F.isHomLift_map (i l)) hs

end SatakeTheory.OneLabelFunctor
