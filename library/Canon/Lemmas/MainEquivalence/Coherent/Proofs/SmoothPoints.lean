import Canon.Bridge.Proofs.DerivedGeometry.ArtinStackTStructure
import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.FiniteShifts
import Canon.Bridge.Proofs.DerivedGeometry.SmoothDescentTStructure
import Canon.DerivedGeometry.SmoothDescent.Proofs.Clauses
import Canon.Lemmas.DerivedGeometry.SingularSupport.PerfectSupport
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.HomClasses
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Cover.DiagramTStructure
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Strata.GroupCoproducts

/-!
# Sheaves at smooth points

The coherent sheaves on an Artin stack, with any singular support, are the sheaves with coherent
value at every smooth point.  The homology at a dg point is a homological functor from sheaves to
modules that preserves coproducts.  Coconnective sheaves are those with coconnective values at
smooth points.

## Main results

* `SatakeTheory.MainEquivalence.mem_supportedCoherent_top_iff`: coherent sheaves.
* `SatakeTheory.MainEquivalence.exists_moduleHomology`: the homology at a dg point.
* `SatakeTheory.MainEquivalence.ge_zero_iff_smoothPoints`: coconnective sheaves.
-/

universe w t u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack LanglandsTheory SatakeTheory.CoarseFunctor CategoryTheory.Triangulated
  CategoryTheory.Triangulated.CompactThick

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- A functor to groups that consists of the maps from a compact object to the values of a functor
that preserves coproducts preserves coproducts. -/
private theorem preservesColimitsOfShape_of_homEquiv {C : Type*} [Category* C] [Preadditive C]
    {D : Type*} [Category* D] [Preadditive D] (P : C ⥤ D) [P.Additive] {J : Type w}
    [HasColimitsOfShape (Discrete J) C] [HasColimitsOfShape (Discrete J) AddCommGrpCat.{t}]
    [PreservesColimitsOfShape (Discrete J) P] {E : D} (hE : factorsFiniteSums.{w} D E)
    (K : C ⥤ AddCommGrpCat.{t}) [K.Additive] (ω : ∀ X, K.obj X ≃+ (E ⟶ P.obj X))
    (hω : ∀ {X Y : C} (f : X ⟶ Y) a, ω Y (K.map f a) = ω X a ≫ P.map f) :
    PreservesColimitsOfShape (Discrete J) K :=
  preservesColimitsOfShape_of_exists_sum K fun Z x => by
    have hZ : HasCoproduct fun j => P.obj (Z j) :=
      ⟨⟨_, isColimitMapCoconeCofanMkEquiv P Z _ (isColimitOfPreserves P (coproductIsCoproduct Z))⟩⟩
    obtain ⟨s, hs⟩ := Triangulated.exists_finset_comp_map_sigmaRestrict P Z hE (ω _ x)
    refine ⟨s, fun j => K.map (sigmaProj Z j) x, (ω _).injective (Eq.trans ?_ hs)⟩
    rw [map_sum, sigmaRestrict, P.map_sum, Preadditive.comp_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [hω, hω, P.map_comp, Category.assoc]

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k}

/-- The value of a sheaf in the sense of supports is its value as a tuple. -/
private theorem tupleOf_sectionValue (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌)
    (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    tupleOf (Prestack.sectionValue Y F y) = valueTuple Y F y := by
  refine congrArg tupleOf ?_
  simp only [Prestack.sectionValue, qcohEvaluation]
  rw [MonoidalClosed.uncurry_natural_left]
  exact congrArg (fun z => (MonoidalClosed.uncurry ((QCohTensor Y).ι ≫
    CartesianMonoidalCategory.fst _ _)).app (op ⦋0⦌) (z, F.1)) (const_app_zero y F.1).symm

/-- **The coherent sheaves** with any singular support have coherent values at smooth points. -/
theorem mem_supportedCoherent_top_iff {F : (QCoh Y : SSet.{u + 1}) _⦋0⦌} :
    F ∈ (supportedCoherent Y ⊤).obj (op ⦋0⦌) ↔
      ∀ (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (a),
        ((valueTuple Y F y.1).obj a).toDGModule.IsCoherent := by
  refine (vertex_mem_fullSubcomplex_iff F).trans (forall_congr' fun y => ?_)
  have key : ∀ {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} {v : (moduleFamily k) _⦋0⦌}
      {T : SemifreeTuple k}, (tupleOf v).alg = R → tupleOf v = T →
      (IsCoherentWithSupport R Set.univ v ↔ ∀ a, (T.obj a).toDGModule.IsCoherent) := by
    rintro _ v _ rfl rfl
    exact ⟨fun ⟨_, h⟩ a => (h a).1, fun h => ⟨rfl, fun a => ⟨h a, Set.subset_univ _⟩⟩⟩
  exact key (alg_tupleOf_sectionValue F y) (tupleOf_sectionValue F y.1)

/-- **The homology at a dg point**, as modules. -/
theorem exists_moduleHomology {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (hy : IsNoetherianRing
      (CommDGAlgCat.zeroHomology (algebraOf ((dgPoints.algebra Y).app _ y)).1)) :
    ∃ (A : Type u) (_ : CommRing A) (_ : IsNoetherianRing A)
      (H : StableHomotopy (isStableCategory_qcoh Y) ⥤ ModuleCat.{u} A), H.IsHomological ∧
      (∀ J : Type u, PreservesColimitsOfShape (Discrete J) H) ∧
      ∀ M (n : ℤ), (IsZero (H.obj (M⟦n⟧)) ↔
          ∀ a, ((valueTuple Y M.as.as y).obj a).toDGModule.HomologyVanishes (-n)) ∧
        (Module.Finite A (H.obj (M⟦n⟧)) ↔
          ∀ a, ((valueTuple Y M.as.as y).obj a).toDGModule.HasFiniteHomology (-n)) := by
  obtain ⟨R, hR⟩ := exists_algebraVertex_eq ((dgPoints.algebra Y).app _ y)
  have : IsNoetherianRing (CommDGAlgCat.zeroHomology R.1) := by
    rw [← hR] at hy
    exact hy
  have hC := isStableCategory_qcoh Y
  have := hC.quasicategory
  let := hoPreadditive hC
  let := suspensionHasShift hC
  have := hasZeroObject_hoFunctor hC.exists_zero
  have := additive_shiftFunctor_hoFunctor hC
  let := cofiberPretriangulated hC (suspensionShiftIso hC)
  have hG := isHomological_valueHomology hR.symm (suspensionShiftIso hC) hC fun _ => Iff.rfl
  have key (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌) (n : ℤ) :
      ((∀ a, ((valueTuple Y F y).obj a).toDGModule.HomologyVanishes n) ↔
        (moduleOf R ((pointValue hR.symm).app _ F)).toDGModule.HomologyVanishes n) ∧
      ((∀ a, ((valueTuple Y F y).obj a).toDGModule.HasFiniteHomology n) ↔
        (moduleOf R ((pointValue hR.symm).app _ F)).toDGModule.HasFiniteHomology n) := by
    rw [valueTuple_eq_pointValue hR.symm]
    exact ⟨⟨fun h => h (0 : Fin 1), fun h _ => h⟩, ⟨fun h => h (0 : Fin 1), fun h _ => h⟩⟩
  let H : hoFunctor.obj (QCoh Y : SSet.{u + 1}) ⥤ ModuleCat.{u} R.1.zeroHomology :=
    valueHomology hR.symm
  let U := forget₂ (ModuleCat.{u} R.1.zeroHomology) AddCommGrpCat.{u}
  have hH : H.IsHomological := by
    have : H.PreservesZeroMorphisms := ⟨fun X Y => U.map_injective
      (((valueHomologyGroup hR.symm).map_zero X Y).trans (U.map_zero _ _).symm)⟩
    exact ⟨fun T hT => (ShortComplex.exact_map_iff_of_faithful _ U).1 (hG.exact T hT)⟩
  have hco : HasCoproducts.{u} (hoFunctor.obj (QCoh Y : SSet.{u + 1})) :=
    DiscreteDiagram.hasCoproducts.{u, u + 1} (isCocomplete_qcoh Y)
  refine ⟨R.1.zeroHomology, inferInstance, inferInstance, H, hH, fun J => ?_, fun M n => ⟨?_, ?_⟩⟩
  · -- homology in degree zero is the maps from the algebra, which is compact
    have : PreservesColimitsOfShape (Discrete J) (H ⋙ U) := by
      have := quasicategory_moduleCategory R
      have hS := isStableCategory_moduleCategory R
      let := hoPreadditive hS
      let := suspensionHasShift hS
      have := hasZeroObject_hoFunctor hS.exists_zero
      have := fun j => additive_shiftFunctor_hoFunctor hS j
      let := cofiberPretriangulated hS (suspensionShiftIso hS)
      let P : hoFunctor.obj (QCoh Y : SSet.{u + 1}) ⥤ hoFunctor.obj (moduleCategory R) :=
        (hoFunctor.map (pointValue hR.symm)).toFunctor
      have hP (J : Type u) : PreservesColimitsOfShape (Discrete J) P :=
        DiscreteDiagram.preservesCoproducts.{u, u + 1} _ (isCocomplete_qcoh Y) (fun _ _ =>
          (preservesSmallColimits_iff _).1 (preservesSmallColimits_pointValue hR.symm) _
            fun _ => ‹Small.{u} _›) J
      obtain ⟨_, _⟩ := exists_isTriangulated_of_preservesSmallColimits
        (preservesSmallColimits_pointValue hR.symm) hS.exists_zero (suspensionShiftIso hC)
        (suspensionShiftIso hS) hC.exists_zero
        (hasColimitsOfShape_of_isCocomplete (isCocomplete_qcoh Y) fun _ => inferInstance)
        (fun _ => Iff.rfl) (fun _ => Iff.rfl)
      obtain ⟨ω, hω⟩ := exists_moduleHomologyHo_homEquiv (R := R)
      let α := valueHomologyGroupIso hR.symm
      refine preservesColimitsOfShape_of_homEquiv P (factorsFiniteSums_shift_unit R 0)
        (valueHomologyGroup hR.symm)
        (fun X => (α.app X).symm.addCommGroupIsoToAddEquiv.trans (ω (P.obj X))) fun {X Z} f a => ?_
      have h := ConcreteCategory.congr_hom (α.inv.naturality f) a
      exact (congrArg (ω (P.obj Z)) h).trans (hω (P.map f) _)
    exact preservesColimitsOfShape_of_reflects_of_preserves H U
  · have h := isZero_valueHomology_shift_iff hR.symm (suspensionShiftIso hC) hC M n
    refine Iff.trans ⟨fun h => U.map_isZero h, fun h => ?_⟩ (h.trans (key M.as.as (-n)).1.symm)
    exact @ModuleCat.isZero_of_subsingleton _ _ _ (AddCommGrpCat.subsingleton_of_isZero h)
  · refine Iff.trans ?_ (Iff.trans (hasFiniteHomology_pointValue_shift_iff (suspensionShiftIso hC)
      hR.symm n M 0) (by rw [zero_sub]; exact (key M.as.as (-n)).2.symm))
    rw [DGModule.hasFiniteHomology_iff_finite]
    exact Module.Finite.equiv_iff
      (valueHomologyObjIso hR.symm ((shiftFunctor _ n).obj M).as.as).toLinearEquiv

/-- **Coconnective sheaves** are those with coconnective values at smooth points. -/
theorem ge_zero_iff_smoothPoints {T : TStructure (StableHomotopy (isStableCategory_qcoh Y))}
    (hT : ∀ M, T.le 0 M ↔ M.as.as ∈ connectiveSheaves Y) (hY : IsArtinStack Y)
    (M : StableHomotopy (isStableCategory_qcoh Y)) :
    T.ge 0 M ↔ ∀ (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (n : ℤ), 0 < n →
      ∀ a, ((valueTuple Y M.as.as y.1).obj a).toDGModule.HomologyVanishes n := by
  obtain ⟨P, Q, hPQ, hP⟩ := exists_isTStructure_eq_atlas (isEquivalence_toAnimated k)
    (isEquivalence_diagramRestriction_smoothAffinesSmoothMaps_of_isArtinStack Y hY)
  obtain ⟨-, -, ι, -, v, hv⟩ := hY
  obtain ⟨rfl, rfl⟩ := hP ι v hv
  obtain ⟨t, ht, ht'⟩ := exists_tStructure_stableHomotopy (isStableCategory_qcoh Y) hPQ
  rw [connectiveSheaves_eq_atlasConnective hv] at hT
  have h (n : ℤ) (X) : T.le n X ↔ t.le n X := (le_iff_le_zero T n X).trans
    ((hT _).trans ((ht _).symm.trans (le_iff_le_zero t n X).symm))
  have h₀ {s s' : TStructure (StableHomotopy (isStableCategory_qcoh Y))}
      (hs : ∀ X, s.le (-1) X → s'.le (-1) X) (hM : s'.ge 0 M) : s.ge 0 M :=
    ((s.isGE_iff_orthogonal (-1) 0 (by lia) M).2 fun X f hX =>
      s'.zero_of_isLE_of_isGE f (-1) 0 (by lia) ⟨hs X hX.le⟩ ⟨hM⟩).ge
  refine Iff.trans ⟨h₀ fun X => (h _ X).2, h₀ fun X => (h _ X).1⟩ ((ht' M.as.as).trans ?_)
  rw [atlasCoconnective_eq (isEquivalence_toAnimated k) hv]
  exact ⟨fun h y n hn a => h y.1 (isSmoothPoint_of_mem_smoothPoints y) a n hn,
    fun h w hw a n hn => h ⟨w, mem_smoothPoints_of_isSmoothPoint hw⟩ n hn a⟩

end SatakeTheory.MainEquivalence

end
