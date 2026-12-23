import Canon.Lemmas.DerivedGeometry.DeRhamPointEvaluation
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.IndProper.PointStructureSheaf
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Comonadic.Proofs.GmUnitSplitting
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.DerivedPointClass.Proofs.TriangulatedColours

/-!
# The unit of the sheaves on the point

On the point the unit has no maps to its non-zero shifts and every non-zero endomorphism of it is
invertible; the de Rham prestack of the final prestack in groupoids carries the sheaves of the
point.

See more: Lurie, *Higher algebra*, 7.1.2.

## Main results

* `LanglandsSpectral.RK1.eq_zero_of_hom_unit_shift_point`: maps to shifts;
* `LanglandsSpectral.RK1.isIso_of_ne_zero_point`: endomorphisms;
* `LanglandsSpectral.RK1.isEquivalence_underlyingPullback_toPoint_base`: the base.
-/

universe u

open CategoryTheory CategoryTheory.Limits SSet Simplicial Opposite InfinityCat InfinityFoundations
open DerivedGeometry DerivedGeometry.Prestack SatakeTheory.RankOne.DerivedGeometry.Prestack
  LanglandsStatement SatakeTheory.RankOne.LanglandsStatement.RankOne

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RK1

attribute [local instance] DivisionRing.toRatAlgebra

variable (k : Type u) [Field k] [CharZero k]

/-- Pullback to a prestack with the points of the base is an equivalence. -/
theorem isEquivalence_underlyingPullback_toPoint_of_isIso (Z : Prestack k) [IsIso Z.proj] :
    InfinityCat.IsEquivalence (underlyingPullback (toPoint Z)) := by
  have := quasicategory_dgAlgebra k
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : Quasicategory (moduleFamily k) := quasicategory_of_innerFibration (moduleFamilyProj k)
  exact isEquivalence_underlyingPullback_of_rlp _ (MorphismProperty.rlp_of_isIso _ Z.proj)

/-- **The de Rham prestack of the final prestack carries the sheaves of the point.** -/
theorem isEquivalence_underlyingPullback_toPoint_base :
    InfinityCat.IsEquivalence
      (underlyingPullback (toPoint (ClassicalPrestack.base k).deRham)) := by
  have : IsIso (ClassicalPrestack.base k).pointsProjection :=
    inferInstanceAs (IsIso (𝟙 (nerve (CommAlgCat.{u} k))))
  have : IsIso (ClassicalPrestack.base k).deRham.proj :=
    (DerivedGeometry.isPullback_fibreProduct (ClassicalPrestack.base k).pointsProjection
      (animatedAlgebras.reducedPiZero k)).isIso_snd_of_isIso
  exact isEquivalence_underlyingPullback_toPoint_of_isIso k _

/-- **The unit of the point has no maps to its non-zero shifts.** -/
theorem eq_zero_of_hom_unit_shift_point :
    letI h₀ : IsStableCategory (QCoh (Prestack.point k) : SSet.{u + 1}) := isStableCategory_qcoh _
    letI := h₀.quasicategory
    letI := hoPreadditive h₀
    letI := suspensionHasShift h₀
    ∀ (n : ℤ), n ≠ 0 → ∀ θ : (hoObj (structureSheaf (Prestack.point k)) :
      hoFunctor.obj (QCoh (Prestack.point k) : SSet.{u + 1})) ⟶
        (hoObj (structureSheaf (Prestack.point k)))⟦n⟧,
        θ = 0 := by
  have h₀ : IsStableCategory (QCoh (Prestack.point k) : SSet.{u + 1}) := isStableCategory_qcoh _
  have := h₀.quasicategory
  let := hoPreadditive h₀
  let := hasZeroObject_hoFunctor h₀.exists_zero
  let := suspensionHasShift h₀
  let := additive_shiftFunctor_hoFunctor h₀
  let := cofiberPretriangulated h₀ (suspensionShiftIso h₀)
  let GA := schemeDeRham (LanglandsSpectral.terminalScheme k)
  let GB := schemeDeRham (gmSpec (CommRingCat.of k))
  have hSA : IsStableCategory (QCoh GA : SSet.{u + 1}) := isStableCategory_qcoh _
  have hSB : IsStableCategory (QCoh GB : SSet.{u + 1}) := isStableCategory_qcoh _
  have := hSA.quasicategory
  have := hSB.quasicategory
  let := hoPreadditive hSA
  let := hasZeroObject_hoFunctor hSA.exists_zero
  let := suspensionHasShift hSA
  let := additive_shiftFunctor_hoFunctor hSA
  let := cofiberPretriangulated hSA (suspensionShiftIso hSA)
  let := hoPreadditive hSB
  let := hasZeroObject_hoFunctor hSB.exists_zero
  let := suspensionHasShift hSB
  let := additive_shiftFunctor_hoFunctor hSB
  obtain ⟨a, b, i, w, sA, sB, ε, -, hA, -⟩ :=
    LanglandsSpectral.exists_scalars_deRhamGm k (suspensionShiftIso hSA) (suspensionShiftIso hSB)
  let T : hoFunctor.obj (QCoh (Prestack.point k) : SSet.{u + 1}) ⥤ hoFunctor.obj
    (QCoh GA : SSet.{u + 1}) :=
    (hoFunctor.map (underlyingPullback (toPoint GA))).toFunctor
  have : T.IsEquivalence :=
    isEquivalence_hoFunctor_map (LanglandsSpectral.isEquivalence_underlyingPullback_toPoint_terminal
        k)
  obtain ⟨hc, ht⟩ := exists_isTriangulated_of_preservesSmallColimits.{u}
    (C := (QCoh (Prestack.point k) : SSet.{u + 1})) (D := (QCoh GA : SSet.{u + 1}))
    (F := underlyingPullback (toPoint GA))
    (preservesSmallColimits_underlyingPullback_field _) hSA.exists_zero
    (suspensionShiftIso h₀) (suspensionShiftIso hSA) h₀.exists_zero
    (hasColimitsOfShape_of_isCocomplete (isCocomplete_qcoh _) fun _ => inferInstance)
    (fun _ => Iff.rfl) fun _ => Iff.rfl
  let : T.CommShift ℤ := hc
  have := ht
  intro n hn θ
  let e₁ : T.obj (hoObj (structureSheaf (Prestack.point k))) ≅ a :=
    eqToIso (congrArg hoObj (underlyingPullback_structureSheaf (toPoint GA))) ≪≫ i
  refine T.map_injective ?_
  rw [T.map_zero]
  refine (cancel_mono ((T.commShiftIso n).hom.app _ ≫ (shiftFunctor _ n).map e₁.hom)).1 ?_
  rw [zero_comp, ← cancel_epi e₁.inv, comp_zero]
  apply (shiftFunctor _ (-n)).map_injective
  rw [Functor.map_zero]
  refine (cancel_mono ((shiftFunctorCompIsoId _ n (-n) (add_neg_cancel n)).hom.app a)).1 ?_
  rw [zero_comp]
  exact @Subsingleton.elim _ (hA (-n) (neg_ne_zero.2 hn)) _ _

/-- **Non-zero endomorphisms of the unit of the point are invertible.** -/
theorem isIso_of_ne_zero_point :
    letI := hoPreadditive (isStableCategory_qcoh (Prestack.point k))
    ∀ v : (hoObj (structureSheaf (Prestack.point k)) : hoFunctor.obj
      (QCoh (Prestack.point k) : SSet.{u + 1})) ⟶
      hoObj (structureSheaf (Prestack.point k)), v ≠ 0 → IsIso v := by
  let h₀ := isStableCategory_qcoh (Prestack.point k)
  let hD := isStableCategory_qcoh (deRham (Prestack.point k))
  have := h₀.quasicategory
  have := hD.quasicategory
  let := hoPreadditive h₀
  let := hoPreadditive hD
  have := hasZeroObject_hoFunctor h₀.exists_zero
  have : HasZeroObject (hoFunctor.obj (QCoh (deRham (Prestack.point k)) : SSet.{u + 1})) :=
    hasZeroObject_hoFunctor hD.exists_zero
  have := isIso_proj_deRham_point k
  let T : hoFunctor.obj (QCoh (Prestack.point k) : SSet.{u + 1}) ⥤
      hoFunctor.obj (QCoh (deRham (Prestack.point k)) : SSet.{u + 1}) :=
    (hoFunctor.map (underlyingPullback (toPoint (deRham (Prestack.point k))))).toFunctor
  have : T.IsEquivalence :=
    isEquivalence_hoFunctor_map (isEquivalence_underlyingPullback_toPoint_of_isIso k _)
  intro v hv
  let e : T.obj (hoObj (structureSheaf (Prestack.point k))) ≅
      (hoObj (structureSheaf (deRham (Prestack.point k))) :
        hoFunctor.obj (QCoh (deRham (Prestack.point k)) : SSet.{u + 1})) :=
    eqToIso (congrArg hoObj (underlyingPullback_structureSheaf
      (toPoint (deRham (Prestack.point k)))))
  obtain ⟨σ, -⟩ := exists_ringEquiv_end (k := k) isShiftedField_structureSheaf
  have h : σ.symm (e.inv ≫ T.map v ≫ e.hom) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ σ.symm.injective]
    intro hz
    refine hv (T.map_injective ?_)
    rw [T.map_zero, ← cancel_epi e.inv, ← cancel_mono e.hom, Category.assoc, comp_zero, zero_comp]
    exact hz
  have hu : IsUnit (show End _ from e.inv ≫ T.map v ≫ e.hom) := by
    rw [← σ.apply_symm_apply (show End _ from e.inv ≫ T.map v ≫ e.hom)]
    exact (isUnit_iff_ne_zero.2 h).map σ
  have : IsIso (e.inv ≫ T.map v ≫ e.hom) := (isUnit_iff_isIso _).1 hu
  have h2 : T.map v = e.hom ≫ (e.inv ≫ T.map v ≫ e.hom) ≫ e.inv := by simp
  have : IsIso (T.map v) := by rw [h2]; infer_instance
  exact isIso_of_fully_faithful T v

/-- **The unit of the point is not zero.** -/
theorem id_unit_ne_zero_point :
    letI := hoPreadditive (isStableCategory_qcoh (Prestack.point k))
    𝟙 (hoObj (structureSheaf (Prestack.point k)) : hoFunctor.obj
      (QCoh (Prestack.point k) : SSet.{u + 1})) ≠ 0 := by
  let h₀ := isStableCategory_qcoh (Prestack.point k)
  let hD := isStableCategory_qcoh (deRham (Prestack.point k))
  have := h₀.quasicategory
  have := hD.quasicategory
  let := hoPreadditive h₀
  let := hoPreadditive hD
  have := hasZeroObject_hoFunctor h₀.exists_zero
  have : HasZeroObject (hoFunctor.obj (QCoh (deRham (Prestack.point k)) : SSet.{u + 1})) :=
    hasZeroObject_hoFunctor hD.exists_zero
  have := isIso_proj_deRham_point k
  let T : hoFunctor.obj (QCoh (Prestack.point k) : SSet.{u + 1}) ⥤
      hoFunctor.obj (QCoh (deRham (Prestack.point k)) : SSet.{u + 1}) :=
    (hoFunctor.map (underlyingPullback (toPoint (deRham (Prestack.point k))))).toFunctor
  have : T.IsEquivalence :=
    isEquivalence_hoFunctor_map (isEquivalence_underlyingPullback_toPoint_of_isIso k _)
  obtain ⟨σ, -⟩ := exists_ringEquiv_end (k := k) isShiftedField_structureSheaf
  intro h
  let e : T.obj (hoObj (structureSheaf (Prestack.point k))) ≅
      (hoObj (structureSheaf (deRham (Prestack.point k))) :
        hoFunctor.obj (QCoh (deRham (Prestack.point k)) : SSet.{u + 1})) :=
    eqToIso (congrArg hoObj (underlyingPullback_structureSheaf
      (toPoint (deRham (Prestack.point k)))))
  have h1 : (1 : End (hoObj (structureSheaf (deRham (Prestack.point k))) :
      hoFunctor.obj (QCoh (deRham (Prestack.point k)) : SSet.{u + 1}))) = 0 := by
    have ht : T.map (𝟙 _) = 0 := (congrArg T.map h).trans (T.map_zero _ _)
    rw [T.map_id] at ht
    calc (1 : End _) = e.inv ≫ 𝟙 _ ≫ e.hom := by rw [Category.id_comp, e.inv_hom_id]; rfl
      _ = 0 := by rw [ht, zero_comp, comp_zero]
  exact one_ne_zero (σ.injective ((map_one σ).trans (h1.trans (map_zero σ).symm)))

end SatakeTheory.RankOne.LanglandsSpectral.RK1

end
