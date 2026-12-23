import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.Lemmas.DerivedGeometry.DGModule.Restriction
import Canon.Lemmas.DerivedGeometry.DGModule.TransportBaseChange
import Canon.Lemmas.DerivedGeometry.SingularSupport.FlatLocality
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.SupportedBaseChange
import Canon.Lemmas.InfinityCat.CocontinuousEquivalence
import Canon.Lemmas.InfinityCat.PrLDuality.RightFamilies
import Canon.Lemmas.InfinityCat.SmallColimits
import Canon.Lemmas.MainEquivalence.SingularSupport.ConeBaseChange
import Canon.Lemmas.MainEquivalence.SingularSupport.Proofs.ModuleSuspensions

/-!
# Base change and the shift of modules

Base change along a map of semifree algebras preserves small colimits, so it commutes with the
shift of the triangulated categories of modules. On modules this is the identification of the base
change of a shift with the shift of the base change.

## Main definitions and results

* `DerivedGeometry.preservesSmallColimits_moduleCategoryBaseChange`.
* `DerivedGeometry.stableModuleBaseChange`, `DerivedGeometry.stableBaseChange`: base change and its
  value on modules.
* `DerivedGeometry.map_shiftConnecting`: the shifts.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite SSet InfinityCat InfinityFoundations
open SatakeTheory (StableHomotopy)

noncomputable section

namespace DerivedGeometry

open SemifreeModule DGModule

variable {k : Type u} [Field k] [CharZero k] {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  (φ : R.1 ⟶ S.1)

/-- Base change of modules preserves small colimits. -/
theorem preservesSmallColimits_moduleCategoryBaseChange :
    SSet.PreservesSmallColimits.{u} (moduleCategoryBaseChange φ) := by
  have := quasicategory_moduleCategory R
  have := quasicategory_moduleCategory S
  obtain ⟨F, F₁, G, hF, hFm, hF₁, -, _, _, ⟨adj⟩⟩ := exists_transport_restriction φ
  have h₁ : InfinityCat.underlyingMap F hFm.1 = F₁ := by
    rw [← cancel_mono (underlying (modProj (algebraVertex S))).ι, InfinityCat.underlyingMap_ι, hF₁]
  have h := areNaturallyEquivalent_underlyingMap_baseChange φ hF hFm
  rw [h₁] at h
  exact preservesSmallColimits_of_areNaturallyEquivalent
    (fun K hK => hasColimitsOfShape_of_isCocomplete
      (exists_isPresentable_moduleCategory S).choose_spec.1 hK)
    (InfinityCat.preservesSmallColimits_of_adjunction (C := moduleCategory R)
      (D := moduleCategory S) adj) h

/-- Base change between the triangulated categories of modules. -/
abbrev stableModuleBaseChange : StableHomotopy (isStableCategory_moduleCategory R) ⥤
    StableHomotopy (isStableCategory_moduleCategory S) :=
  StableHomotopy.map _ _ (moduleCategoryBaseChange φ)

instance : (stableModuleBaseChange φ).CommShift ℤ :=
  StableHomotopy.commShift.{u} (isStableCategory_moduleCategory R)
    (isStableCategory_moduleCategory S) (preservesSmallColimits_moduleCategoryBaseChange φ)

/-- The base change of the object of a module is the object of the base change. -/
def stableBaseChange (M : SemifreeModule R.1.obj) :
    (stableModuleBaseChange φ).obj (stableObject M) ≅ stableObject (M.baseChange φ.hom) :=
  StableHomotopy.mapVertex (isStableCategory_moduleCategory R) (isStableCategory_moduleCategory S)
    (moduleCategoryBaseChange φ) (moduleCategoryBaseChange_moduleObject φ M)

omit [CharZero k] in
/-- The base change of the class of a map is the class of its base change. -/
theorem baseChangeHomHomology_homCycleOfHom {P Q : SemifreeModule R.1.obj}
    (y : P.toDGModule ⟶ Q.toDGModule) :
    baseChangeHomHomology φ P Q 0 (homClass (homCycleOfHom y)) =
      homClass (homCycleOfHom (SemifreeModule.baseChangeHom φ.hom y)) :=
  congrArg homClass (Subtype.ext (homBaseChange_hom φ.hom y))

/-- Base change of maps of degree zero is base change of their classes. -/
theorem map_stableClass {P Q : SemifreeModule R.1.obj}
    (y : homHomology P.toDGModule Q.toDGModule 0) :
    (stableModuleBaseChange φ).map (stableClass y) ≫ (stableBaseChange φ Q).hom =
      (stableBaseChange φ P).hom ≫ stableClass (baseChangeHomHomology φ P Q 0 y) := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨y, rfl⟩ := exists_homCycleOfHom_eq y
  exact (StableHomotopy.map_ofEdge _ _ _ (moduleCategoryBaseChange_moduleObject φ P)
    (moduleCategoryBaseChange_moduleObject φ Q)
      (moduleCategoryBaseChange_chainMapEdge φ y)).trans
        (congrArg (fun z => (stableBaseChange φ P).hom ≫ stableClass z)
          (baseChangeHomHomology_homCycleOfHom φ y).symm)

section Squares

attribute [local instance 2000] Preorder.smallCategory

omit [CharZero k] in
/-- The base change of a commutative square of modules. -/
theorem strictSquare_comp_baseChange (K : Fin 2 × Fin 2 ⥤ (semifreeModules R).Obj) :
    (CoherentNerve.strictSquare K ≫ toModuleCategory R) ≫ moduleCategoryBaseChange φ =
      CoherentNerve.strictSquare (K ⋙ CoherentNerve.underlying (moduleBaseChange φ)) ≫
        toModuleCategory S := by
  rw [Category.assoc, toModuleCategory_comp_baseChange, ← Category.assoc]
  refine congrArg (· ≫ toModuleCategory S) ?_
  ext d x
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    (CoherentNerve.ofNerve_comp_mapOfEnriched (G := moduleBaseChange φ)) d)
      ((CoherentNerve.squareVertices x).monotone.functor ⋙ K)

variable (M : SemifreeModule R.1.obj)

/-- The base change of the square of a module is a suspension square. -/
theorem shiftSquare_baseChange_mem : diagramVertex (CoherentNerve.strictSquare
      (shiftSquare M ⋙ CoherentNerve.underlying (moduleBaseChange φ)) ≫ toModuleCategory S) ∈
        (suspensionDiagrams (moduleCategory S)).obj (op ⦋0⦌) := by
  have := quasicategory_moduleCategory R
  have := quasicategory_moduleCategory S
  obtain ⟨h, h', -⟩ := StableHomotopy.exists_isSuspensionShift_commShift
    (hC := isStableCategory_moduleCategory R) (hD := isStableCategory_moduleCategory S)
    (preservesSmallColimits_moduleCategoryBaseChange φ)
  have hK := mem_suspensionDiagrams_map h h' (shiftSquare_mem M)
  rw [ihom_map_app_diagramVertex] at hK
  rwa [← strictSquare_comp_baseChange]

/-- The connecting map of the base change of the square of a module. -/
def baseChangeConnecting : stableObject ((M.shift 1).baseChange φ.hom) ⟶
    (stableObject (M.baseChange φ.hom))⟦(1 : ℤ)⟧ :=
  StableHomotopy.connecting _ (shiftSquare_baseChange_mem φ M)
    (x := moduleObject S (M.baseChange φ.hom)) (y := moduleObject S ((M.shift 1).baseChange φ.hom))
    (strictSquare_vertex _ 0 0) (strictSquare_vertex _ 1 1)

/-- Base change carries the connecting map of a module to that of the square of base changes. -/
theorem map_shiftConnecting_comp :
    (stableModuleBaseChange φ).map (shiftConnecting M) ≫
      ((stableModuleBaseChange φ).commShiftIso (1 : ℤ)).hom.app (stableObject M) ≫
        (stableBaseChange φ M).hom⟦(1 : ℤ)⟧' =
      (stableBaseChange φ (M.shift 1)).hom ≫ baseChangeConnecting φ M :=
  StableHomotopy.map_connecting (isStableCategory_moduleCategory R)
    (isStableCategory_moduleCategory S) (preservesSmallColimits_moduleCategoryBaseChange φ)
    (strictSquare_comp_baseChange φ (shiftSquare M)) (shiftSquare_mem M)
    (shiftSquare_baseChange_mem φ M) (strictSquare_vertex (shiftSquare M) 0 0)
    (strictSquare_vertex (shiftSquare M) 1 1) (moduleCategoryBaseChange_moduleObject φ M)
    (moduleCategoryBaseChange_moduleObject φ (M.shift 1)) (strictSquare_vertex _ 0 0)
    (strictSquare_vertex _ 1 1)

/-- The shift of the base change maps to the base change of the shift. -/
theorem exists_stableClass_comp_baseChangeConnecting :
    ∃ c : ((M.baseChange φ.hom).shift 1).toDGModule ⟶ ((M.shift 1).baseChange φ.hom).toDGModule,
      homComp (add_zero 1) (homClass (homCycleOfHom c)) (shiftClass (M.baseChange φ.hom)) =
        baseChangeHomHomology φ M (M.shift 1) 1 (shiftClass M) ∧
      stableClass (homClass (homCycleOfHom c)) ≫ baseChangeConnecting φ M =
        shiftConnecting (M.baseChange φ.hom) := by
  let S' := shiftSquare M ⋙ CoherentNerve.underlying (moduleBaseChange φ)
  have : IsEmpty (SemifreeModule.basis (S'.obj (0, 1) : SemifreeModule S.1.obj)) :=
    inferInstanceAs (IsEmpty (SemifreeModule.basis (emptyModule R : SemifreeModule R.1.obj)))
  have hiq : SemifreeModule.baseChangeHom φ.hom (coneIncl (𝟙 M.toDGModule)) ≫
      SemifreeModule.baseChangeHom φ.hom M.coneProj = 0 := by
    rw [← SemifreeModule.baseChangeHom_comp, M.isCellQuotient_coneProj.incl_comp_proj,
      SemifreeModule.baseChangeHom_zero]
  obtain ⟨τ, c, hb, hc, hs⟩ := exists_shiftSquare_hom (M.baseChange φ.hom) (S := S') hiq
    ((congrArg (CoherentNerve.underlying (moduleBaseChange φ)).map
      (CoherentNerve.squareOf_first _ _)).trans (underlying_moduleBaseChange_map_moduleHom φ _))
    ((congrArg (CoherentNerve.underlying (moduleBaseChange φ)).map
      (CoherentNerve.squareOf_third _ _)).trans (underlying_moduleBaseChange_map_moduleHom φ _))
    (homBaseChange_mem M.coneHomotopy_mem) (M.homD_homBaseChange_coneHomotopy φ.hom) (𝟙 _)
  have h := stableClass_comp_strictConnecting (M.baseChange φ.hom)
    (shiftSquare_baseChange_mem φ M) τ hb hc
  have hid : stableClass (homClass (homCycleOfHom (𝟙 (M.baseChange φ.hom).toDGModule))) =
      𝟙 (stableObject (M.baseChange φ.hom)) :=
    (congrArg stableClass (congrArg homClass (Subtype.ext rfl))).trans (stableClass_homId _)
  refine ⟨c, congrArg homClass (Subtype.ext (AddMonoidHom.ext fun x =>
      (hs x).trans (M.baseChangeHom_coneProj_homBaseChange φ.hom x))), ?_⟩
  exact h.trans ((congrArg (fun f => shiftConnecting (M.baseChange φ.hom) ≫ f⟦(1 : ℤ)⟧' )
    hid).trans ((congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)))

/-- **Base change commutes with the shift of modules.** -/
theorem map_shiftConnecting {d : homHomology ((M.shift 1).baseChange φ.hom).toDGModule
      ((M.baseChange φ.hom).shift 1).toDGModule 0}
    (hd : homComp (add_zero 1) d (baseChangeHomHomology φ M (M.shift 1) 1 (shiftClass M)) =
      shiftClass (M.baseChange φ.hom)) :
    (stableModuleBaseChange φ).map (shiftConnecting M) ≫
      ((stableModuleBaseChange φ).commShiftIso (1 : ℤ)).hom.app (stableObject M) ≫
        (stableBaseChange φ M).hom⟦(1 : ℤ)⟧' =
      (stableBaseChange φ (M.shift 1)).hom ≫ stableClass d ≫
        shiftConnecting (M.baseChange φ.hom) := by
  obtain ⟨c, hc, h⟩ := exists_stableClass_comp_baseChangeConnecting φ M
  obtain ⟨t, -, ht⟩ := exists_shiftClass_inverse M
  have hcd : homComp (add_zero 0) (homClass (homCycleOfHom c)) d = homId _ := by
    refine homComp_injective_of_inverse
      (s := baseChangeHomHomology φ M (M.shift 1) 1 (shiftClass M))
      (t := baseChangeHomHomology φ (M.shift 1) M (-1) t) ?_ (add_zero 1)
      ((homComp_assoc (add_zero 1) (add_zero 0) (add_zero 1) (add_zero 1) _ d _).symm.trans ?_)
    · rw [← baseChangeHomHomology_homComp, ht, baseChangeHomHomology_homId]
    · rw [hd, hc]
      exact (DG.homComp_homId_left _).symm
  rw [map_shiftConnecting_comp, ← h, ← Category.assoc (stableClass d), ← stableClass_homComp, hcd,
    stableClass_homId, Category.id_comp]

end Squares

end DerivedGeometry

end
