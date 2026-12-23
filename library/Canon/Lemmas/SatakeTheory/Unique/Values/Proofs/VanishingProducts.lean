import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.Proofs.ColourClasses
import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.Proofs.ColourInstances
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.DerivedPointModel.UnitMaps
import Canon.Lemmas.SatakeTheory.Existence.Haar.Proofs.ColourRetracts
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.CrystalBounds
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.PointShifts
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.FieldProducts

/-!
# Where tensor products of crystals vanish

A tensor product of crystals vanishes at the points where one factor does.  If the other factor is
a complex of vector spaces that is not acyclic, the product vanishes only there, since that complex
has a shift of the field as a retract.

## Main results

* `SatakeTheory.valueVanishes_of_sheafClass_eq_mul`
* `SatakeTheory.exists_isUnit_retract`: complexes of vector spaces.
* `SatakeTheory.valueVanishes_of_sheafClass_mul_eq`
-/

universe u

open CategoryTheory Limits Pretriangulated MonoidalCategory Simplicial SSet InfinityCat
  InfinityCat.Operators DerivedGeometry LanglandsStatement LanglandsTheory LanglandsSpectral
open DerivedGeometry.Prestack

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k]

/-- A tensor product of modules is acyclic when a factor is. -/
theorem isAcyclic_pairTensor {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (M : SemifreeModule R.1.obj) {N : SemifreeModule R.1.obj} (hN : N.toDGModule.IsAcyclic) :
    (pairTensor M N).toDGModule.IsAcyclic := by
  have := quasicategory_moduleCategory R
  let K := underlyingToColours (modTensorCategory R)
  have : K.IsEquivalence := isEquivalence_underlyingToColours _
  have hz : IsZero (K.obj (hoObj (moduleObject R N))) :=
    IsZero.of_full_of_faithful_of_isZero K.inv _
      ((InfinityCat.isZero_hoObj (isZeroVertex_moduleObject_iff.2 hN)).of_iso
        (K.asEquivalence.unitIso.app _).symm)
  obtain ⟨h, hh, hval⟩ := exists_pairTensor_map (R := R) (𝟙 M.toDGModule)
    (0 : N.toDGModule ⟶ N.toDGModule)
  obtain rfl : h = 0 := SemifreeModule.hom_ext _ fun b => (hval b
    (Fin.cases (M.gen (b ⟨0, Finset.mem_univ _⟩))
      (Fin.cases ⟨N.degree (b ⟨1, Finset.mem_univ _⟩), 0, zero_mem _⟩ fun a => a.elim0))
        rfl rfl rfl rfl).trans (MultilinearMap.toFun_eq_zero _ (Finset.mem_univ (1 : Fin 2)) _ rfl)
  have h := pairTensorIso_natural₂ _ _ 0 hh
  rw [(colour_moduleObject N ▸ hz : IsZero (moduleColour R N)).eq_of_src (chainColourHom 0) (𝟙 _),
    chainColourHom_id, id_tensorHom_id, Category.comp_id] at h
  have h' : chainColourHom (R := R) (𝟙 (pairTensor M N).toDGModule) = chainColourHom 0 :=
    (chainColourHom_id _).trans
      ((cancel_mono (pairTensorIso M N).hom).1 ((Category.id_comp _).trans h.symm))
  exact fun n x hx => by simpa using sub_mem_boundaries_of_chainColourHom_eq h' hx

/-- **A tensor product of crystals vanishes where a factor does.** -/
theorem valueVanishes_of_sheafClass_eq_mul {P : ClassicalPrestack k}
    {K N : (QCoh P.deRham : SSet.{u + 1}) _⦋0⦌} {e : SheafClasses P.deRham}
    (h : sheafClass K = e * sheafClass N) {y : (dgPoints P.deRham : SSet.{u + 1}) _⦋0⦌}
    (hN : ∀ n, ValueVanishes P N y n) (n : ℤ) : ValueVanishes P K y n := by
  obtain ⟨L, rfl⟩ := exists_sheafClass_eq e
  obtain ⟨R, hR⟩ : ∃ R, (dgPoints.algebra P.deRham).app _ y = algebraVertex R :=
    ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
  obtain ⟨M, M', -, h', ⟨i⟩⟩ := Tori.exists_pairTensor_value hR h
  refine (valueVanishes_iff_pointValue K hR n).2 (homologyVanishes_moduleOf_of_iso i.symm ?_)
  rw [moduleOf_moduleObject]
  refine isAcyclic_pairTensor M (fun m => ?_) n
  have := (valueVanishes_iff_pointValue N hR m).1 (hN m)
  rwa [h', moduleOf_moduleObject] at this

section Shifts

open LanglandsSpectral.RankOne

attribute [local instance] quasicategory_underlyingSSet_qcohMonoidal preadditive_hoQCoh
  hasShift_hoQCoh preadditiveColours hasShiftColours commShiftRightColours

/-- The class of a shift of the structure sheaf is invertible. -/
theorem isUnit_sheafClass_of_isShift {Y : Prestack k} {n : ℤ}
    {y : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (hy : IsShift _ n (structureSheaf Y) y) :
    IsUnit (sheafClass y) := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  let := (chosenColours hm Y).commShift
  obtain ⟨i⟩ := (isShift_iff (suspensionHoQCoh hm Y) (isStableCategory_qcoh Y) n _ y).1 hy
  obtain ⟨e⟩ := exists_iso_shift_unit (M := ColoursQCoh hm Y) n
  have h : toSkeleton ((𝟙_ (ColoursQCoh hm Y))⟦n⟧) = sheafClass y :=
    CategoryTheory.toSkeleton_eq_toSkeleton_iff.2 ⟨(shiftFunctor _ n).mapIso (colourUnit hm Y) ≪≫
      ((hoToColours hm Y).commShiftIso n).symm.app _ ≪≫ (hoToColours hm Y).mapIso i⟩
  rw [← h]
  exact IsUnit.of_mul_eq_one _ ((Skeleton.toSkeleton_tensorObj _ _).symm.trans
    (CategoryTheory.toSkeleton_eq_toSkeleton_iff.2 ⟨e⟩))

end Shifts

section Point

attribute [local instance] RK1.quasicategory_hoSheaves RK1.preadditive_hoSheaves
  RK1.hasShift_hoSheaves RK1.hasZeroObject_hoSheaves RK1.additive_shift_hoSheaves
  RK1.pretriangulated_hoSheaves

/-- **A sheaf on the point that is not zero has an invertible retract.** -/
theorem exists_isUnit_retract {E : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌}
    (hE : ¬IsZero (hoObj E)) : ∃ S : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌,
      IsUnit (sheafClass S) ∧ Nonempty (Retract (hoObj S) (hoObj E)) := by
  have hT := isEquivalence_toAnimated (k := k)
  let o : (dgPoints (point k) : SSet.{u + 1}) _⦋0⦌ := ⟨((toAnimated k).app _
    (algebraVertex (groundSemifree k)), algebraVertex (groundSemifree k)), rfl⟩
  have ho : IsStronglyInitial o := isStronglyInitial_dgPoint_of_point hT _
    (hT.isStronglyInitial_app (isStronglyInitial_groundSemifree k))
  by_contra! h
  refine hE (isZero_of_forall_hom_structureSheaf ho rfl (hoObj E) fun n y hy f => by_contra
    fun hf => ?_)
  obtain ⟨i⟩ := (isShift_iff (suspensionShiftIso (isStableCategory_qcoh (point k)))
    (isStableCategory_qcoh (point k)) n _ y).1 hy
  obtain ⟨C, g, d, hT⟩ := distinguished_cocone_triangle f
  have hd : d = 0 := by
    by_contra hd
    let j := (shiftFunctor (hoFunctor.obj (QCoh (point k) : SSet.{u + 1})) (1 : ℤ)).mapIso i.symm ≪≫
      ((shiftFunctorAdd' _ n 1 (n + 1) rfl).app (unitSheaf (point k))).symm
    have := Tori.isSplitEpi_shift_point (y := d ≫ j.hom) fun h => hd (by
      rw [← cancel_mono j.hom, h, zero_comp])
    have : Epi d := (epi_comp_iff_of_isIso d j.hom).1 inferInstance
    have h₀ : d ≫ f⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hT
    exact hf ((shiftFunctor _ (1 : ℤ)).map_injective ((cancel_epi d).1 (h₀.trans (by simp))))
  have : Mono f := (Triangle.mk f g d).mono₁ hT hd
  have := isSplitMono_of_mono f
  exact (h y (isUnit_sheafClass_of_isShift hy)).false ⟨f, retraction f, IsSplitMono.id f⟩

end Point

/-- **A tensor product with a complex of vector spaces** that is not acyclic vanishes only where the
other factor does. -/
theorem valueVanishes_of_sheafClass_mul_eq {P : ClassicalPrestack k}
    {K N : (QCoh P.deRham : SSet.{u + 1}) _⦋0⦌} {E : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌}
    (hE : ¬IsZero (hoObj E))
    (h : sheafClass K = pullbackClass (toPoint P.deRham) (sheafClass E) * sheafClass N)
    {y : (dgPoints P.deRham : SSet.{u + 1}) _⦋0⦌} (hK : ∀ n, ValueVanishes P K y n) (n : ℤ) :
    ValueVanishes P N y n := by
  obtain ⟨S, hS, ⟨r⟩⟩ := exists_isUnit_retract hE
  obtain ⟨b, hb⟩ := hS.exists_left_inv
  obtain ⟨K', hK'⟩ := exists_sheafClass_eq
    (pullbackClass (toPoint P.deRham) (sheafClass S) * sheafClass N)
  let L := toSheafColours P.deRham
  have : L.IsEquivalence := isEquivalence_underlyingToColours (sheafTensor P.deRham)
  obtain ⟨i⟩ := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1
    (show toSkeleton (L.obj (hoObj K')) = _ from hK'.trans
      ((congrArg (· * _) (Tori.toSkeleton_colourPullback (toPoint P.deRham) _).symm).trans
        (Skeleton.toSkeleton_tensorObj _ _).symm))
  have hr := ((isRetractOfClass_toSkeleton.2 ⟨r.map (toSheafColours (point k))⟩).pullback
    (toPoint P.deRham)).tensor (isRetractOfClass_toSkeleton.2 ⟨.refl (L.obj (hoObj N))⟩)
  obtain ⟨r'⟩ := isRetractOfClass_toSkeleton.1
    (h.symm ▸ hr.of_retract (.ofIso i) : IsRetractOfClass _ (toSkeleton (L.obj (hoObj K))))
  exact valueVanishes_of_sheafClass_eq_mul (N := K') (e := pullbackClass (toPoint P.deRham) b) (by
    rw [hK', ← mul_assoc, ← map_mul, hb, map_one, one_mul])
      (fun m => valueVanishes_of_retract (nonempty_retract_of_map L r').some (hK m)) n

end SatakeTheory

end
