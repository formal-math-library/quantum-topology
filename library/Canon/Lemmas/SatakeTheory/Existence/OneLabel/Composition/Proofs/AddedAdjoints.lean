import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Composition.AddedSquares
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Composition.Proofs.ChainAdjoints

/-!
# Universal left adjoints for one more bundle

Pullback of crystals along the map that forgets a bundle of chains has left adjoints, kept by base
change.

## Main results

* `SatakeTheory.OneLabel.isUniversallyLeftAdjointable_addedPoint`: over a prestack with chains.
* `SatakeTheory.OneLabel.isUniversallyLeftAdjointable_restrict`: over all chains.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra DerivedGeometry Opposite
open DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (IsUniversallyLeftAdjointable)
open LanglandsSpectral (deRhamMap_comp')

namespace SatakeTheory.OneLabel

/-- The first of two bundles and the new one. -/
def twoPlaces : Option (Fin 1) ≃ Fin 2 := (finSuccEquiv' 1).symm

theorem twoPlaces_comp_some : twoPlaces ∘ some = fun _ => 0 :=
  funext fun i => by
    obtain rfl := Subsingleton.elim i 0
    rfl

/-- The outer bundles and the middle one. -/
def threePlaces : Option (Fin 2) ≃ Fin 3 := (finSuccEquiv' 1).symm

theorem threePlaces_comp_some : threePlaces ∘ some = ![0, 2] :=
  funext fun i => by fin_cases i <;> rfl

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) {I : Type}
  {T : ClassicalPrestack k}

include hH

/-- **The points of a prestack with one more bundle.** -/
theorem isUniversallyLeftAdjointable_addedPoint
    (ℓ : T.toBasedCategory ⥤ᵇ (loopPrestack k H I).toBasedCategory) (i : I) :
    IsUniversallyLeftAdjointable (deRhamMap (addedPoint ℓ)) := by
  have := quasicategory_dgAlgebra k
  have : SSet.InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  let c : Fin 2 → Option I := (Option.map fun _ => i) ∘ twoPlaces.symm
  have hc : c ∘ twoPlaces = Option.map fun _ => i := by
    rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
  have w := addedChain_comp_restrict ℓ (fun _ : Fin 1 => i) twoPlaces twoPlaces_comp_some hc
  exact (isUniversallyLeftAdjointable_firstBundle hH).of_isPullback
    (leftFibrations_points_deRhamMap _ (leftFibrations_restrict k H twoPlaces twoPlaces_comp_some))
    (isPullback_points_deRhamMap
      (isPullback_addedBundle_of_equiv ℓ _ twoPlaces twoPlaces_comp_some hc)
      ((deRhamMap_comp' _ _).symm.trans ((congrArg deRhamMap w).trans (deRhamMap_comp' _ _))))

variable {C : Type} (e : Option I ≃ C)
  {r : (loopPrestack k H C).toBasedCategory ⥤ᵇ (loopPrestack k H I).toBasedCategory}
  (hr : LoopChain.restrict (e ∘ some) = r) (i : I)

include hr i in
/-- **Chains with one more bundle.** -/
theorem isUniversallyLeftAdjointable_restrict : IsUniversallyLeftAdjointable (deRhamMap r) := by
  have := quasicategory_dgAlgebra k
  have : SSet.InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  subst hr
  let d : Fin 2 → C := (e ∘ Option.map fun _ => i) ∘ twoPlaces.symm
  have hd : d ∘ twoPlaces = e ∘ Option.map fun _ => i := by
    rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
  have w := restrict_comp_restrict k H e rfl twoPlaces twoPlaces_comp_some hd
  exact (isUniversallyLeftAdjointable_firstBundle hH).of_isPullback
    (leftFibrations_points_deRhamMap _ (leftFibrations_restrict k H twoPlaces twoPlaces_comp_some))
    (isPullback_points_deRhamMap (isPullback_restrict k H e rfl twoPlaces twoPlaces_comp_some hd)
      ((deRhamMap_comp' _ _).symm.trans ((congrArg deRhamMap w).trans (deRhamMap_comp' _ _))))

variable (ℓ : T.toBasedCategory ⥤ᵇ (loopPrestack k H I).toBasedCategory)
  {a : (addedBundle ℓ).toBasedCategory ⥤ᵇ (loopPrestack k H C).toBasedCategory}
  (ha : (addedChain ℓ).comp (LoopChain.restrict e.symm) = a)

include ha hr i in
/-- **Universal arrows on chains with one more bundle** stay universal over a prestack with
chains. -/
theorem isKeptUniversal_addedPoint
    (w : deRhamMap a ≫ deRhamMap r = deRhamMap (addedPoint ℓ) ≫ deRhamMap ℓ)
    {M : Prestack.qcohHo.obj (op (loopPrestack k H C).deRham)}
    {N : Prestack.qcohHo.obj (op (loopPrestack k H I).deRham)}
    {η : M ⟶ (Prestack.sheafPullback (deRhamMap r)).obj N}
    (hη : (Prestack.sheafPullback (deRhamMap r)).IsUniversalArrowTo η) :
    Prestack.IsKeptUniversal w η := by
  have := quasicategory_dgAlgebra k
  have : SSet.InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  refine ((isUniversallyLeftAdjointable_restrict hH e hr i).isLeftAdjointableAt_field
    (𝟙 _)).isKeptUniversal_of_isPullback ?_ ?_ w hη
  · subst hr
    exact leftFibrations_points_deRhamMap _ (leftFibrations_restrict k H e rfl)
  · subst hr ha
    exact isPullback_points_deRhamMap (isPullback_addedBundle_of_equiv ℓ id e rfl
      (e.symm_comp_self.trans Option.map_id.symm)) w

end SatakeTheory.OneLabel
end
