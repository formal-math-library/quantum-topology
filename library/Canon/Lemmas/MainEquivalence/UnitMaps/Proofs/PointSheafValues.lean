import Canon.Lemmas.MainEquivalence.Comparison.Proofs.Values
import Canon.Lemmas.MainEquivalence.CompactValues.ReachedObjects
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.PointSheafImages
import Canon.Lemmas.MainEquivalence.UnitMaps.Proofs.DirectImageMaps

/-!
# The sections of the sheaf of a point decide

Let the left adjoint `e` of a Langlands functor kill all sections of the sheaf of a point `z` of the
stack of local systems, and let the maps from the vacuum object to the image of this sheaf come from
products.  Then there are no maps from the vacuum object to the images of direct images from `z`.

## Main results

* `SatakeTheory.MainEquivalence.eq_zero_of_isPointSheaf`
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial ClassicalLanglands DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral LanglandsStatement SatakeTheory.CoarseFunctor

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hG : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : IsSatakeMap P Pd η S) {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
  {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
  (hL : IsDetLine L) (hη : IsClassifyingStack k Hd η)
  (hLS : IsPerfectArtinStack (localSystems X BG)) (hc : SSet.PreservesSmallColimits.{u} c)
  (hc' : HasLanglandsLaws η S coeff c)
  {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
    StableHomotopy (isStableCategory_halfTwisted L)} (adj : e ⊣ StableHomotopy.map _ _ c)
  {V : FDComod.{u, u} k Hd ⥤ sheafColours BG} [V.Monoidal]
  {z : (localSystems X BG).points _⦋0⦌}
  {N : StableHomotopy (isStableCategory_qcoh (localSystems X BG))}

include hG hS hL hη hLS hc hc' adj

/-- **The sections of the sheaf of a point decide**: if `e` kills them and the maps to the value of
the sheaf come from products, there are no maps from the vacuum object to the values at direct
images from the point. -/
theorem eq_zero_of_isPointSheaf (hN : IsPointSheaf _ z N)
    (h : ∀ g : unitObject (localSystems X BG) ⟶ N, e.map g = 0)
    (hV : ∀ i : ℤ, reachedObjects (IsProductColour V) e ((e.obj (unitObject _))⟦i⟧) N)
    {M : StableHomotopy (isStableCategory_qcoh (localSystems X BG))} (hM : pointImages _ z M)
    {i : ℤ} (a : e.obj (unitObject _) ⟶ (e.obj M)⟦i⟧) : a = 0 := by
  obtain ⟨Q, adjQ, ⟨j⟩⟩ := hN
  have hu (g : unitObject (localSystems X BG) ⟶ Q.obj (unitObject _)) : e.map g = 0 :=
    (cancel_mono (e.map j.inv)).1 ((e.map_comp _ _).symm.trans ((h _).trans zero_comp.symm))
  refine eq_zero_of_pointImages hLS adjQ (isCocomplete_halfTwisted L) hc adj
    (fun i a => (shiftFunctor _ (-i)).map_injective ?_) hM a
  refine (cancel_mono ((shiftFunctorCompIsoId _ i (-i) (add_neg_cancel i)).hom.app _)).1 ?_
  rw [Functor.map_zero, zero_comp]
  exact eq_zero_of_mem_closure hG hS hL hη hLS hc hc' adj adjQ hu
    ((reachedObjects (IsProductColour V) e _).prop_of_iso j (hV (-i)) _)

end SatakeTheory.MainEquivalence
