import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.LineChange
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.SpecSheaves
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.DualisableClasses
import Canon.Lemmas.SatakeTheory.Existence.Disjoint.Proofs.TensorBounds
import Canon.Lemmas.SatakeTheory.Tori.DiscreteLines.Proofs.ConnectiveClasses
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.ExteriorDetection

/-!
# Bounds at field points and tensor products

Tensoring with a sheaf whose values at field points have no positive homology keeps the bounds on
such values.  The dual of a connective sheaf is a sheaf of this kind.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.boundedClasses Y`: the classes of the sheaves without positive homology
  at field points.
* `SatakeTheory.CoarseFunctor.fieldBound_tensorClass`: tensor products.
* `SatakeTheory.CoarseFunctor.mem_boundedClasses_of_exactPairing`: duals.
-/

universe u

open CategoryTheory MonoidalCategory Opposite Simplicial SSet DerivedGeometry
  DerivedGeometry.Prestack InfinityCat InfinityCat.Operators LanglandsTheory LanglandsSpectral
  SatakeTheory.Tori

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] {Y Z : Prestack k}

/-- The classes of the sheaves whose values at field points have no positive homology. -/
def boundedClasses (Y : Prestack k) : Set (SheafClasses Y) :=
  {c | ∃ L : (QCoh Y : SSet.{u + 1}) _⦋0⦌, fieldBound Y 0 (hoObj L) ∧ sheafClass L = c}

/-- **Tensoring with a bounded class keeps bounds** at field points. -/
theorem fieldBound_tensorClass {c : SheafClasses Y} (hc : c ∈ boundedClasses Y) {m : ℤ}
    {M : qcohHo.obj (op Y)} (hM : fieldBound Y m M) :
    fieldBound Y m ((tensorClass c).obj M) := by
  obtain ⟨L, hL, rfl⟩ := hc
  obtain ⟨T, hT⟩ := exists_sheafClass_eq (sheafClass M.as.as * sheafClass L)
  obtain ⟨i⟩ := nonempty_tensorClass_obj_iso hT
  refine (fieldBound Y m).prop_of_iso i.symm (fieldBound_iff.2 fun R p hp hR n hn => ?_)
  obtain ⟨P, Q, hP, hQ, ⟨e⟩⟩ := exists_pairTensor_value hp hT
  have hM' := fieldBound_iff.1 hM R p hp hR
  have hL' := fieldBound_iff.1 hL R p hp hR
  rw [hP, moduleOf_moduleObject] at hM'
  rw [show (hoObj L).as.as = L from rfl, hQ, moduleOf_moduleObject] at hL'
  refine homologyVanishes_moduleOf_of_iso e.symm ?_
  rw [moduleOf_moduleObject]
  exact homologyVanishes_pairTensor hR hM' hL' (by omega)

/-- The value of the structure sheaf over a field is in degree zero. -/
theorem homologyVanishes_structureSheaf_of_field {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hR : IsFieldAlgebra R) {p : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (hp : (dgPoints.algebra Y).app _ p = algebraVertex R) {n : ℤ} (hn : n ≠ 0) :
    ∀ a, ((valueTuple Y (structureSheaf Y) p).obj a).toDGModule.HomologyVanishes n := by
  have e : valueTuple Y (structureSheaf Y) p = unitTuple R :=
    (tupleOf_structureSheaf Y p).trans (congrArg (fun v => unitTuple (simplexAlgebra v 0)) hp)
  have := hR.2 n hn
  exact e ▸ fun _ => (SemifreeModule.homologyVanishes_unit_iff n).2 fun a ha hd =>
    exists_primitive_of_subsingleton ha hd

/-- Over a field the dual of a connective sheaf has no positive homology. -/
theorem homologyVanishes_of_exactPairing {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hR : IsFieldAlgebra R) {w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (hw : IsStronglyInitial w)
    (hp : (dgPoints.algebra Y).app _ w = algebraVertex R) {o o' : sheafColours Y}
    [ExactPairing o o'] (ho : toSkeleton o ∈ connectiveClasses Y)
    {L : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (hL : sheafClass L = toSkeleton o') {n : ℤ} (hn : 0 < n) :
    ∀ a, ((valueTuple Y L w).obj a).toDGModule.HomologyVanishes n := by
  obtain ⟨iH, _, _, _, _, _, -, -, _, -, hψ⟩ := exists_triangulated_qcohHo (k := k)
  obtain ⟨A⟩ := nonempty_adjunction_tensorClass o o'
  obtain ⟨_⟩ := exists_commShift_tensorClass hψ (toSkeleton o')
  let _ : HasShift (hoFunctor.obj (QCoh Y : SSet.{u + 1})) ℤ := iH Y
  let U : qcohHo.obj (op Y) := Tori.unitSheaf Y
  have hU : IsOrthogonalToConnective (U⟦(-1 : ℤ)⟧) :=
    (isOrthogonalToConnective_iff_value hw).2 fun a n hn =>
      (homologyVanishes_valueTuple_shift_iff (hψ Y).choose U w (-1) n).2
        (homologyVanishes_structureSheaf_of_field hR hp (by omega)) a
  have hU' : IsOrthogonalToConnective ((tensorClass (toSkeleton o')).obj (U⟦(-1 : ℤ)⟧)) :=
    fun N hN => (A.homEquiv _ _).subsingleton_congr.1 (hU _ (connectiveHo_tensorClass ho hN))
  obtain ⟨i⟩ := nonempty_tensorClass_obj_iso (a := structureSheaf Y) (x := L)
    (c := toSkeleton o') (by rw [hL, sheafClass_structureSheaf, one_mul])
  let M : qcohHo.obj (op Y) := hoObj L
  have hM : IsOrthogonalToConnective (M⟦(-1 : ℤ)⟧) := fun N hN => ((Iso.refl N).homCongr
    (((tensorClass (toSkeleton o')).commShiftIso (-1 : ℤ)).app U ≪≫
      (shiftFunctor _ (-1 : ℤ)).mapIso i)).subsingleton_congr.1 (hU' N hN)
  have h := (homologyVanishes_valueTuple_shift_iff (hψ Y).choose M w (-1) (n - 1)).1 fun a =>
    (isOrthogonalToConnective_iff_value hw).1 hM a _ (by omega)
  rwa [sub_neg_eq_add, sub_add_cancel] at h

/-- The dual of a connective sheaf is bounded at field points. -/
theorem mem_boundedClasses_of_exactPairing {o o' : sheafColours Y} [ExactPairing o o']
    (ho : toSkeleton o ∈ connectiveClasses Y) : toSkeleton o' ∈ boundedClasses Y := by
  obtain ⟨L, hL⟩ := exists_sheafClass_eq (toSkeleton o')
  refine ⟨L, fun R p hp hR n hn => ?_, hL⟩
  obtain ⟨t, rfl⟩ := exists_dgPointsMap_identityPoint p hp
  let _ : ExactPairing ((LanglandsSpectral.colourPullback t).obj o)
      ((LanglandsSpectral.colourPullback t).obj o') :=
    Functor.Monoidal.mapExactPairing (LanglandsSpectral.colourPullback t) o o'
  have h := homologyVanishes_of_exactPairing hR
    (AnimatedEquivalence.isStronglyInitial_dgIdentityPoint (algebraVertex R)) rfl
    (o := (LanglandsSpectral.colourPullback t).obj o)
    (o' := (LanglandsSpectral.colourPullback t).obj o')
    (toSkeleton_colourPullback t o ▸ pullbackClass_mem_connectiveClasses t ho)
    (L := (underlyingPullback t).app _ L)
    ((pullbackClass_sheafClass t L).symm.trans ((congrArg _ hL).trans
      (toSkeleton_colourPullback t o').symm)) hn
  rwa [valueTuple_pullback] at h

/-- Bounded classes pull back to bounded classes. -/
theorem pullbackClass_mem_boundedClasses (f : Y ⟶ Z) {c : SheafClasses Z}
    (hc : c ∈ boundedClasses Z) : pullbackClass f c ∈ boundedClasses Y := by
  obtain ⟨L, hL, rfl⟩ := hc
  exact ⟨_, fieldBound_sheafPullback f hL, (pullbackClass_sheafClass f L).symm⟩

end SatakeTheory.CoarseFunctor

end
