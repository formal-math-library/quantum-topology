import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.FieldSheaves
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.OrdinaryModules
import Canon.Lemmas.MainEquivalence.Kunneth.InjectiveGeneration

/-!
# Sections of the direct images of fields

The structure sheaf maps to the direct images of the structure sheaves of spectra of fields in
degree zero only.

## Main results

* `SatakeTheory.MainEquivalence.mapsInDegreeZero_unitObject`: affine prestacks.
* `SatakeTheory.MainEquivalence.mapsInDegreeZero_of_fieldSheaves`: the theorem.
-/

universe u

open CategoryTheory Limits Opposite Simplicial SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral MainEquivalence

noncomputable section

namespace SatakeTheory.MainEquivalence

open SatakeTheory.CoarseFunctor (unitObject hoPull hoPull_obj_unitObject)

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k]

/-- The structure sheaf of an affine prestack over an ordinary algebra maps to itself in degree zero
only. -/
theorem mapsInDegreeZero_unitObject {T : Prestack k} {z : T.points _⦋0⦌} (hz : IsStronglyInitial z)
    {A : CommAlgCat.{u} k} (hA : T.proj.app _ z = discreteVertex A) :
    MapsInDegreeZero (unitObject T) (unitObject T) := fun n hn f => by
  obtain ⟨v, hv, h⟩ := exists_isOverResolution hz hA
  obtain ⟨E, hE, hE'⟩ := exists_evaluation_moduleCategory (R := resolvedObj k A) hv
    (h.trans (CoherentNerve.eq_vertexOf_obj _))
  have := (isStableCategory_qcoh T).quasicategory
  have hM := isStableCategory_moduleCategory (resolvedObj k A)
  have := hM.quasicategory
  let F := StableHomotopy.map (isStableCategory_qcoh T) hM E
  have : F.IsEquivalence := StableHomotopy.isEquivalence_map (hC := isStableCategory_qcoh T)
    (hD := hM) hE
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u} (hC := isStableCategory_qcoh T)
    (hD := hM) hE.preservesSmallColimits
  let i : F.obj (unitObject T) ≅ freeModule (resolvedObj k A) := eqToIso (congrArg hoObj hE')
  let j := (shiftFunctorCompIsoId (StableHomotopy hM) n (-n) (by lia)).app
    (freeModule (resolvedObj k A))
  let a : freeModule (resolvedObj k A) ⟶ (freeModule (resolvedObj k A))⟦n⟧ :=
    i.inv ≫ F.map f ≫ (F.commShiftIso n).hom.app _ ≫ (shiftFunctor _ n).map i.hom
  have ha : a = 0 := (shiftFunctor (StableHomotopy hM) (-n)).map_injective
    ((cancel_mono j.hom).1 ((hom_shift_freeModule_eq_zero A (neg_ne_zero.2 hn) _).trans
      (by rw [Functor.map_zero, zero_comp])))
  refine F.map_injective ?_
  rw [F.map_zero]
  simpa [a] using ha

/-- The structure sheaf maps to direct images of structure sheaves of fields in degree zero only. -/
theorem mapsInDegreeZero_of_fieldSheaves {S : Prestack k} {N} (hN : fieldSheaves S N) :
    MapsInDegreeZero (unitObject S) N := by
  obtain ⟨K, T, z, σ, G, adj, hK, hz, hKz, ⟨i⟩⟩ := hN
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u} (hC := isStableCategory_qcoh S)
    (hD := isStableCategory_qcoh T) (preservesSmallColimits_underlyingPullback_field σ)
  let := adj.rightAdjointCommShift ℤ
  have := adj.right_adjoint_additive
  intro n hn f
  refine (cancel_mono ((shiftFunctor _ n).map i.hom)).1 (Eq.trans ?_ zero_comp.symm)
  exact MapsInDegreeZero.of_adjunction adj ((hoPull_obj_unitObject σ).symm ▸
    mapsInDegreeZero_unitObject hz hKz) n hn _

end SatakeTheory.MainEquivalence
