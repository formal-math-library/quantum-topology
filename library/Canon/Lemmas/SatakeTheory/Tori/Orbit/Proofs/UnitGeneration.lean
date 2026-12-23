import Canon.Lemmas.CategoryTheory.Triangulated.LocalizingSubcategoryCompact
import Canon.Lemmas.DerivedGeometry.DGModule.UnitHomology
import Canon.Lemmas.DerivedGeometry.DGModule.UnitScalars
import Canon.Lemmas.DerivedGeometry.IndProper.Proofs.AdjointableOfRightAdjoint
import Canon.Lemmas.InfinityCat.HomotopyLocallySmall
import Canon.Lemmas.InfinityCat.Stable.Octahedron
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.DerivedPointModel.UnitMaps
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.ColimitClosure
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.Generation

/-!
# Pushforwards of structure sheaves generate under small colimits

The structure sheaf generates the sheaves on an affine prestack under triangles and coproducts.  So
the shifts of the pushforwards of the structure sheaves along a generating family of maps from
affine prestacks generate the sheaves on the target under small colimits.

See more: Lurie, *Higher algebra*, Proposition 1.4.4.11.

## Main results

* `SatakeTheory.prop_of_structureSheaf`: affine prestacks;
* `SatakeTheory.IsGenerating.exists_generation`: generating families.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated Simplicial MonoidalCategory
  Opposite SSet InfinityCat InfinityCat.Operators InfinityFoundations DerivedGeometry
  DerivedGeometry.Prestack
open LanglandsSpectral.RankOne CategoryTheory.Triangulated.CompactThick
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_underlyingSSet_qcohMonoidal
  preadditive_hoQCoh hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh
  pretriangulated_hoQCoh preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours commShiftPullback isTriangulated_pullbackColourMap

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {Y : Prestack k}

/-- **The structure sheaf generates the sheaves on an affine prestack** under triangles and
coproducts. -/
theorem prop_of_structureSheaf {c : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (hc : IsStronglyInitial c)
    (Q : ObjectProperty (hoFunctor.obj (underlyingSSet (qcohMonoidal hm Y)))) [Q.IsTriangulated]
    [Q.IsClosedUnderIsomorphisms] [∀ J : Type u, Q.IsClosedUnderColimitsOfShape (Discrete J)]
    (hQ : Q (hoObj (structureSheaf Y : (QCoh Y : SSet.{u + 1}) _⦋0⦌))) (M) : Q M := by
  obtain ⟨R, hR⟩ : ∃ R, (dgPoints.algebra Y).app _ c = algebraVertex R :=
    ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
  obtain ⟨e, he, hes⟩ := exists_evaluation_moduleCategory hc hR
  obtain ⟨hq, hp⟩ := exists_isPresentable_moduleCategory R
  have hY := isStableCategory_underlyingSSet_qcohMonoidal hm Y
  have hM := isStableCategory_moduleCategory R
  let : Preadditive (hoFunctor.obj (moduleCategory R)) := hoPreadditive hM
  have := hasZeroObject_hoFunctor hM.exists_zero
  let F : hoFunctor.obj (underlyingSSet (qcohMonoidal hm Y)) ⥤ hoFunctor.obj (moduleCategory R) :=
    (hoFunctor.map e).toFunctor
  have : F.IsEquivalence := isEquivalence_hoFunctor_map he
  have := locallySmall_hoFunctor hp.2.1
  have : LocallySmall.{u} (hoFunctor.obj (underlyingSSet (qcohMonoidal hm Y))) :=
    locallySmall_of_faithful F
  have : CategoryTheory.IsTriangulated (hoFunctor.obj (underlyingSSet (qcohMonoidal hm Y))) :=
    isTriangulated_of_isCofiberTriangle (suspensionHoQCoh hm Y) hY fun _ => Iff.rfl
  have : HasCoproducts.{u} (hoFunctor.obj (underlyingSSet (qcohMonoidal hm Y))) :=
    DiscreteDiagram.hasCoproducts.{u, u + 1} (isCocomplete_qcoh Y)
  have : HasCoproducts.{u} (hoFunctor.obj (moduleCategory R)) := fun J =>
    Adjunction.hasColimitsOfShape_of_equivalence F.inv
  have : F.Additive := Functor.additive_of_preserves_binary_products F
  let o : hoFunctor.obj (underlyingSSet (qcohMonoidal hm Y)) :=
    hoObj (structureSheaf Y : (QCoh Y : SSet.{u + 1}) _⦋0⦌)
  have ho : factorsFiniteSums.{u} _ o := factorsFiniteSums_of_fullyFaithful (F := F)
    ((factorsFiniteSums.{u} _).prop_of_iso (eqToIso (by
      rw [SemifreeModule.unit_shift_zero]
      exact (congrArg hoObj hes).symm)) (factorsFiniteSums_shift_unit R 0))
  refine prop_of_cofibres.{u} Q (fun J X hX => Q.prop_colimit _ fun j => hX j.as)
    (fun T hT h₁ h₂ => Q.ext_of_isTriangulatedClosed₃ _ hT h₁ h₂)
    (fun n : ULift.{u} ℤ => o⟦n.down⟧) (fun n => (factorsFiniteSums.{u} _).le_shift _ _ ho)
    (fun n => Q.le_shift _ _ hQ) (fun n => ⟨⟨n.down - 1⟩,
      ⟨((shiftFunctorAdd' _ (n.down - 1) 1 n.down (by simp)).app o).symm⟩⟩) (fun Z hZ => ?_) M
  refine @isZero_of_forall_hom_structureSheaf _ _ _ _ _ _ (preadditive_hoQCoh hm Y) hc hR Z
    fun n y hy f => ?_
  obtain ⟨i⟩ := (isShift_iff (suspensionHoQCoh hm Y) hY n _ y).1 hy
  exact (cancel_epi i.hom).1 ((hZ ⟨n⟩ _).trans comp_zero.symm)

variable {ι : Type*} {U : ι → Prestack k}

/-- **Pushforwards of structure sheaves generate** under small colimits, for a generating family of
maps from affine prestacks. -/
theorem IsGenerating.exists_generation {g : ∀ i, U i ⟶ Y} (hg : IsGenerating hm g)
    (hU : ∀ i, ∃ x : (U i).points _⦋0⦌, IsStronglyInitial x) :
    ∃ (S : ∀ i, ColoursQCoh hm (U i) ⥤ ColoursQCoh hm Y)
      (_ : ∀ i, pullbackColourMap hm (g i) ⊣ S i),
      ∀ P : Set ((QCoh Y : SSet.{u + 1}) _⦋0⦌),
        IsClosedUnderSmallColimits.{u} (QCoh Y : SSet.{u + 1}) P →
        (∀ i (n : ℤ) (y : (QCoh Y : SSet.{u + 1}) _⦋0⦌),
          Nonempty ((hoToColours hm Y).obj (hoObj y) ≅ ((S i).obj (𝟙_ _))⟦n⟧) → y ∈ P) →
        ∀ y, y ∈ P := by
  obtain ⟨S, adj, hS, h⟩ := hg
  refine ⟨S, adj, fun P hP hgen y => ?_⟩
  let L := hoToColours hm Y
  have : L.IsEquivalence := isEquivalence_underlyingToColours _
  let : L.CommShift ℤ := (chosenColours hm Y).commShift
  have : L.IsTriangulated := (chosenColours hm Y).isTriangulated
  let adjL : L ⊣ L.inv := L.asEquivalence.toAdjunction
  let := adjL.rightAdjointCommShift ℤ
  have := adjL.commShift_of_leftAdjoint ℤ
  have : L.inv.IsTriangulated := adjL.isTriangulated_rightAdjoint
  let P₀ : ObjectProperty (hoFunctor.obj (underlyingSSet (qcohMonoidal hm Y))) := shiftsIn P
  obtain ⟨hP₁, hP₂, hP₃⟩ : P₀.IsTriangulated ∧ P₀.IsClosedUnderIsomorphisms ∧
      ∀ J : Type u, P₀.IsClosedUnderColimitsOfShape (Discrete J) :=
    isTriangulated_shiftsIn (suspensionHoQCoh hm Y) (fun _ => Iff.rfl) (isCocomplete_qcoh Y) hP
  have : HasCoproducts.{u} (hoFunctor.obj (underlyingSSet (qcohMonoidal hm Y))) :=
    DiscreteDiagram.hasCoproducts.{u, u + 1} (isCocomplete_qcoh Y)
  have : HasCoproducts.{u} (ColoursQCoh hm Y) := fun J =>
    Adjunction.hasColimitsOfShape_of_equivalence L.inv
  let R : ObjectProperty (ColoursQCoh hm Y) := P₀.inverseImage L.inv
  have hR : ∀ M, R M := by
    refine h R inferInstance (isStableUnderRetracts_of_coproducts.{u} R) fun i N => ?_
    let A := hoToColours hm (U i)
    have : A.IsEquivalence := isEquivalence_underlyingToColours _
    let : A.CommShift ℤ := (chosenColours hm (U i)).commShift
    have : A.IsTriangulated := (chosenColours hm (U i)).isTriangulated
    let := (adj i).rightAdjointCommShift ℤ
    have := (adj i).commShift_of_leftAdjoint ℤ
    have : (S i).IsTriangulated := (adj i).isTriangulated_rightAdjoint
    have := hS i
    let Q : ObjectProperty (hoFunctor.obj (underlyingSSet (qcohMonoidal hm (U i)))) :=
      (R.inverseImage (S i)).inverseImage A
    obtain ⟨c, hc⟩ := exists_isStronglyInitial_dgPoints_of_point (isEquivalence_toAnimated k) (hU i)
    obtain ⟨o⟩ := nonempty_objColour_iso_unit (C := qcohMonoidal hm (U i))
      (IsUnitVertex.isUnitObject _ (isUnitVertex_structureSheaf (U i)))
    refine R.prop_of_iso ((S i).mapIso (A.objObjPreimageIso N)) (prop_of_structureSheaf hc Q ?_ _)
    refine R.prop_of_iso ((S i).mapIso o).symm fun n y ⟨e⟩ => hgen i n y ⟨?_⟩
    exact L.mapIso e.symm ≪≫ (L.commShiftIso n).app _ ≪≫
      (shiftFunctor _ n).mapIso (L.asEquivalence.counitIso.app _)
  exact hR (L.obj (hoObj y)) 0 y
    ⟨(shiftFunctorZero _ ℤ).app _ ≪≫ (L.asEquivalence.unitIso.app _).symm⟩

end SatakeTheory

end
