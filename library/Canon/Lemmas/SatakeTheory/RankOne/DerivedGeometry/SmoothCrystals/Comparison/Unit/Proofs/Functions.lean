import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.Unit.FunctionsCycle
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.DG.Proofs.UnitPairs
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.DGModule.Proofs.TransformationEdge
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.Comparison.Tower.Proofs.Crystal
import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape

/-!
# The crystal of the functions is the unit

For resolved models the crystal of the functions, in degree zero, is equivalent to the section of
unit modules over the models of the points: both map to the resolutions of the crystal of the
functions, strictly naturally and by quasi-isomorphisms at every point.

## Main results

* `DerivedGeometry.SmoothCrystals.quasiIso_fibreComplexMap_functionsComplex`;
* `DerivedGeometry.SmoothCrystals.PointModels.exists_unitSectionVertex`;
* `DerivedGeometry.SmoothCrystals.PointModels.nonempty_iso_crystalSections_functionsComplex`.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals

open SatakeTheory.RankOne _root_.DerivedGeometry _root_.DerivedGeometry.SmoothCrystals

attribute [local instance] functionsModule

section Fibres

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  [∀ n, Module.Finite R (PrincipalParts k R n)] [∀ n, Module.Projective R (PrincipalParts k R n)]

/-- A quasi-isomorphism from a K-projective complex to the functions gives one of fibres. -/
theorem quasiIso_fibreComplexMap_functionsComplex (z : ClassicalPoint k R)
    {L : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ} [L.IsKProjective]
    (π : L ⟶ functionsComplex k R) [QuasiIso π] : QuasiIso (fibreComplexMap z π) := by
  let j := functionsHom k R
  let G := ModuleCat.restrictScalars.{u} (R := R) (S := differentialOperators k R) j
  let O : ModuleCat.{u} (differentialOperators k R) := ModuleCat.of (differentialOperators k R) R
  have : Module.Projective R (G.obj (ModuleCat.of (differentialOperators k R)
      (differentialOperators k R))) := Module.Projective.of_equiv (operatorsEquiv k R)
  have := ModuleCat.isKProjective_restrictScalars j L
  have hO : Projective (G.obj O) := by
    let l : R ≃ₗ[R] G.obj O :=
      { toFun := fun r => r
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun r => r
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Projective.of_iso (l.toModuleIso : ModuleCat.of R R ≅ G.obj O)
      ((IsProjective.iff_projective _).1 inferInstance)
  let S := (HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) 0).obj (G.obj O)
  have : ∀ i, Projective (S.X i) := fun i => by
    by_cases hi : i = 0
    · subst hi
      exact Projective.of_iso (HomologicalComplex.singleObjXSelf _ 0 _).symm hO
    · exact (HomologicalComplex.isZero_single_obj_X _ 0 _ i hi).projective
  have : CochainComplex.IsKProjective S := CochainComplex.isKProjective_of_projective S 0
  have : CochainComplex.IsKProjective ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (functionsComplex k R)) :=
    have : CochainComplex.IsKProjective
        ((G ⋙ HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) 0).obj O) := ‹_›
    CochainComplex.isKProjective_of_iso
      ((HomologicalComplex.singleMapHomologicalComplex G (ComplexShape.up ℤ) 0).app O).symm
  have hT : ∀ T : ShortComplex (ModuleCat.{u} (differentialOperators k R)),
      T.Exact → (T.map G).Exact := fun T hT => by
    rw [ShortComplex.moduleCat_exact_iff] at hT ⊢
    exact hT
  have hexact : (∀ T : ShortComplex (ModuleCat.{u} (differentialOperators k R)), T.Exact →
      (T.map G).Exact) ↔ (Limits.PreservesFiniteLimits G ∧ Limits.PreservesFiniteColimits G) :=
    (Functor.exact_tfae _).out 1 3
  have : Limits.PreservesFiniteLimits G := (hexact.1 hT).1
  have : Limits.PreservesFiniteColimits G := (hexact.1 hT).2
  have hG : QuasiIso ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map π) := inferInstance
  have h : QuasiIso (((G ⋙ ModuleCat.extendScalars.{u, u, u} z.pt.toRingHom).mapHomologicalComplex
      (ComplexShape.up ℤ)).map π) :=
    CochainComplex.IsKFlat.quasiIso_extendScalars z.pt.toRingHom
      (CochainComplex.isKFlat_of_isKProjective _) (CochainComplex.isKFlat_of_isKProjective _)
      ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map π)
  exact (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (fibreComplexIso z L)
    (fibreComplexIso z (functionsComplex k R)) (fibreComplexIso_naturality z π).symm)).1 h

end Fibres

namespace PointModels

open _root_.DerivedGeometry.SmoothCrystals.PointModels

variable {k R : Type u} [Field k] [CharZero k] [CommRing R] [Algebra k R]
  [Algebra.FiniteType k R] [∀ n, Module.Finite R (PrincipalParts k R n)]
  [∀ n, Module.Projective R (PrincipalParts k R n)] (Q : PointModels k R)

/-- The semifree resolution of the functions. -/
abbrev functionsResolution : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ :=
  (CochainComplex.SemifreeResolution.functor (differentialOperators k R)).obj
    (functionsComplex k R)

/-- The pairs of the resolution of the crystal of a complex. -/
abbrev crystalPairs (L : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ) :
    ClassicalPoint k R ⥤ SemifreePair k :=
  Q.crystalAt L ⋙ DGModulePair.resolution k

omit [CharZero k] in
/-- The maps from the units to the resolutions of the crystal of the functions, naturally. -/
theorem unitToFunctions_natural {z w : ClassicalPoint k R} (g : z ⟶ w) :
    (SemifreePair.unitPairs k).map (Q.alg.map g) ≫
        SemifreePair.ofHom (R := Q.alg.obj w) (Q.unitToFunctions w) =
      SemifreePair.ofHom (R := Q.alg.obj z) (Q.unitToFunctions z) ≫
        (Q.crystalPairs (functionsComplex k R)).map g :=
  DGModuleOver.hom_ext_gen ((Category.comp_id _).trans (Category.id_comp _).symm) fun i => by
    cases i
    refine (congrArg (Q.unitToFunctions w).toLinearMap
      ((Finsupp.mapRange_single (hf := map_zero _)).trans
        (congrArg _ (map_one (Q.alg.map g).hom.hom.toAlgHom)))).trans ?_
    refine (Q.unitToFunctions_gen w).trans ?_
    refine Eq.trans ?_ (congrArg (DGModuleOver.Hom.apply
      ((DGModulePair.resolution k).map ((Q.crystalAt (functionsComplex k R)).map g)))
        (Q.unitToFunctions_gen z)).symm
    refine Eq.trans ?_ (DGModulePair.apply_cycleGen _ (Q.functionsCycle z)).symm
    exact congrArg (DGModulePair.cycleGen _)
      (Subtype.ext (DGModule.Homog.ext rfl (Q.apply_functionsCycle g).symm))

/-- The unit pairs map naturally to the resolutions of the crystal of the functions. -/
def unitTransformation :
    Q.alg ⋙ SemifreePair.unitPairs k ⟶ Q.crystalPairs (functionsComplex k R) where
  app z := SemifreePair.ofHom (R := Q.alg.obj z) (Q.unitToFunctions z)
  naturality _ _ g := Q.unitToFunctions_natural g

/-- The augmentation of the resolution, on the resolutions of the crystals. -/
def augmentationTransformation :
    Q.crystalPairs (functionsResolution (k := k) (R := R)) ⟶
      Q.crystalPairs (functionsComplex k R) :=
  Functor.whiskerRight (show Q.crystalAt (functionsResolution (k := k) (R := R)) ⟶
      Q.crystalAt (functionsComplex k R) from
    { app := fun z => Q.crystal.map (Prod.mkHom (𝟙 z)
        ((CochainComplex.SemifreeResolution.augmentation (differentialOperators k R)).app
          (functionsComplex k R)))
      naturality := fun _ _ g => by
        refine (Q.crystal.map_comp _ _).symm.trans
          ((congrArg Q.crystal.map ?_).trans (Q.crystal.map_comp _ _))
        exact Prod.ext ((Category.comp_id g).trans (Category.id_comp g).symm)
          ((Category.id_comp _).trans (Category.comp_id _).symm) })
    (DGModulePair.resolution k)

omit [CharZero k] in
/-- The edge of a map of pairs, as one of tuples. -/
theorem edge_toTuples {X Y : SemifreePair k} (f : X ⟶ Y) :
    SemifreeTuples.edge ((SemifreePair.toTuples k).map f) = SemifreePair.edge f :=
  congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌))
    (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

variable {Q}

/-- At each point the map from the unit is an invertible edge. -/
theorem isInvertibleEdge_unitTransformation (hQ : Q.IsResolved) (z : ClassicalPoint k R) :
    (moduleFamily k).IsInvertibleEdge (SemifreePair.edge (Q.unitTransformation.app z)) :=
  SemifreePair.isInvertibleEdge_edge_ofHom (quasiIsomorphisms_unitToFunctions hQ z)

/-- At each point the augmentation is an invertible edge. -/
theorem isInvertibleEdge_augmentationTransformation (hQ : Q.IsResolved) (z : ClassicalPoint k R) :
    (moduleFamily k).IsInvertibleEdge (SemifreePair.edge (Q.augmentationTransformation.app z)) := by
  let π := (CochainComplex.SemifreeResolution.augmentation (differentialOperators k R)).app
    (functionsComplex k R)
  have : QuasiIso π := CochainComplex.SemifreeResolution.quasiIso_augmentation_app _ _
  let f : ((z, functionsResolution (k := k) (R := R)) : ClassicalPoint k R × _) ⟶
      (z, functionsComplex k R) :=
    Prod.mkHom (𝟙 z) π
  have : CochainComplex.IsKProjective ((z, functionsResolution (k := k) (R := R)) :
      ClassicalPoint k R × _).2 := CochainComplex.SemifreeResolution.isKProjective_complex _
  have : QuasiIso (fibreComplexMap ((z, functionsComplex k R) : ClassicalPoint k R × _).1 f.2) :=
    quasiIso_fibreComplexMap_functionsComplex z π
  have hid : DGModuleOver.Hom.algHom (Q.resolvedMap f) = 𝟙 (Q.alg.obj z).1.obj :=
    congrArg (fun φ : Q.alg.obj z ⟶ Q.alg.obj z => φ.hom.hom) (Q.alg.map_id z)
  exact SemifreePair.isInvertibleEdge_edge_of_eq_id (R := Q.alg.obj z) (Q.resolvedMap f) hid
    (quasiIsomorphisms_resolvedMap f hQ)

/-- The resolutions of the crystal of the functions send edges to coCartesian edges. -/
theorem isCoCartesianEdge_crystalPairs_functionsComplex (hQ : Q.IsResolved)
    {z w : ClassicalPoint k R} (g : z ⟶ w) :
    IsCoCartesianEdge (moduleFamilyProj k)
      (SemifreePair.edge ((Q.crystalPairs (functionsComplex k R)).map g)) := by
  let π := (CochainComplex.SemifreeResolution.augmentation (differentialOperators k R)).app
    (functionsComplex k R)
  have : QuasiIso π := CochainComplex.SemifreeResolution.quasiIso_augmentation_app _ _
  let f : ((z, functionsResolution (k := k) (R := R)) : ClassicalPoint k R × _) ⟶
      (w, functionsComplex k R) :=
    Prod.mkHom g π
  have : CochainComplex.IsKProjective ((z, functionsResolution (k := k) (R := R)) :
      ClassicalPoint k R × _).2 := CochainComplex.SemifreeResolution.isKProjective_complex _
  have : QuasiIso (fibreComplexMap ((w, functionsComplex k R) : ClassicalPoint k R × _).1 f.2) :=
    quasiIso_fibreComplexMap_functionsComplex w π
  have hf := SemifreePair.isCoCartesianEdge_edge_proj _ (quasiIsomorphisms_resolvedMap f hQ)
  let a := Q.augmentationTransformation.app z
  let b := (Q.crystalPairs (functionsComplex k R)).map g
  have hab : a ≫ b = Q.resolvedMap f := by
    refine ((DGModulePair.resolution k).map_comp _ _).symm.trans
      (congrArg (DGModulePair.resolution k).map ((Q.crystal.map_comp _ _).symm.trans
        (congrArg Q.crystal.map (Prod.ext (Category.id_comp g) (Category.comp_id π)))))
  have hq := innerFibration_moduleFamilyProj k
  have : Quasicategory InfinityCat.NFin.{u + 1} :=
    inferInstanceAs (Quasicategory (nerve InfinityCat.FinPtd.{u + 1}))
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory (DGAlgebra k ⊗ InfinityCat.NFin.{u + 1} : SSet.{u + 1}) :=
    InfinityCat.quasicategory_tensorObj _ _
  let t := (SemifreePair.toFamily k).app (op ⦋2⦌) (ComposableArrows.mk₂ a b)
  have h₂ : (moduleFamily k).δ 2 t = SemifreePair.edge a :=
    (δ_naturality_apply (SemifreePair.toFamily k) 2 _).symm.trans
      (congrArg _ (nerve.δ₂_mk₂_eq a b))
  have h₁ : (moduleFamily k).δ 1 t = SemifreePair.edge (Q.resolvedMap f) :=
    (δ_naturality_apply (SemifreePair.toFamily k) 1 _).symm.trans
      (congrArg _ ((nerve.δ₁_mk₂_eq a b).trans (congrArg ComposableArrows.mk₁ hab)))
  have h₀ : (moduleFamily k).δ 0 t = SemifreePair.edge b :=
    (δ_naturality_apply (SemifreePair.toFamily k) 0 _).symm.trans
      (congrArg _ (nerve.δ₀_mk₂_eq a b))
  rw [← h₀]
  refine IsCoCartesianEdge.second_of_triangle hq t ?_ (h₁ ▸ hf)
  rw [h₂]
  exact isCoCartesianEdge_of_isInvertibleEdge hq (SSet.Edge.mk' (SemifreePair.edge a))
    (isInvertibleEdge_augmentationTransformation hQ z)

variable (Q)

omit [Algebra.FiniteType k R] [∀ n, Module.Finite R (PrincipalParts k R n)] [∀ n,
    Module.Projective R (PrincipalParts k R n)] in
/-- The section of unit modules over the models of the points is a coCartesian section. -/
theorem exists_unitSectionVertex : ∃ a : Q.sections _⦋0⦌,
    sectionsAt.value (moduleFamilyProj k) (Q.pointAlgebras ▷ NFin.{u + 1})
        (NFin.pt.{u + 1} 1) a = Q.pointAlgebras ≫ unitSection k := by
  let : Algebra ℚ k := DivisionRing.toRatAlgebra
  obtain ⟨h, hh⟩ := sectionsAt.exists_lift (q := moduleFamilyProj k)
    (G := Q.pointAlgebras ▷ NFin.{u + 1}) (t := NFin.pt.{u + 1} 1) (L := Δ[0])
    (fst _ _ ≫ Q.pointAlgebras ≫ unitSection k) (by
      rw [Category.assoc]
      refine congrArg (fst _ _ ≫ ·) ?_
      rw [sectionsAt.base, lift_whiskerRight, Category.id_comp, moduleFamilyProj, Category.assoc,
        comp_lift, unitSection_algebra, unitSection_toNFin, comp_lift, Category.comp_id,
        SSet.comp_const])
    (fun s e => by
      rw [lift_fst_assoc, Category.id_comp, NatTrans.comp_app_apply]
      exact isCoCartesianEdge_unitSection _)
  refine ⟨h.app _ (stdSimplex.obj₀Equiv.symm 0), ?_⟩
  rw [sectionsAt.value, ← SSet.const_comp, ← lift_whiskerLeft_assoc, hh, lift_fst_assoc,
    Category.id_comp]

variable {Q}

/-- **The crystal of the functions is the section of unit modules.** -/
theorem nonempty_iso_crystalSections_functionsComplex [Algebra ℚ k] [Quasicategory Q.sections]
    (hQ : Q.IsResolved) {a : Q.sections _⦋0⦌}
    (ha : sectionsAt.value (moduleFamilyProj k) (Q.pointAlgebras ▷ NFin.{u + 1})
        (NFin.pt.{u + 1} 1) a = Q.pointAlgebras ≫ unitSection k) :
    Nonempty (SSet.hoObj a ≅ SSet.hoObj ((crystalSections hQ).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (functionsComplex k R)))) := by
  let P := Q.crystalPairs (functionsComplex k R) ⋙ SemifreePair.toTuples k
  let v := nerveMap P ≫ SemifreeTuples.toFamily k
  obtain ⟨h, hh⟩ := sectionsAt.exists_lift (q := moduleFamilyProj k)
    (G := Q.pointAlgebras ▷ NFin.{u + 1}) (t := NFin.pt.{u + 1} 1) (L := Δ[0])
    (fst _ _ ≫ v) (by
      rw [Category.assoc]
      refine congrArg (fst _ _ ≫ ·) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
      · rw [moduleFamilyProj, Category.assoc, lift_fst, sectionsAt.base, lift_whiskerRight,
          lift_fst, Category.id_comp]
        exact (congrArg (nerveMap P ≫ ·) tupleConstantForms_toAlgebra).trans
          (SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => rfl)
      · rw [moduleFamilyProj, Category.assoc, lift_snd, sectionsAt.base, lift_whiskerRight,
          lift_snd]
        refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
        refine (CoherentNerve.toNerveApp_ofOrderFunctor
          (isConstantOnEdges_moduleTuplesToFinPtd k) d.unop.len _).trans ?_
        refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j g => heq_of_eq ?_
        exact tupleExtension_indexHom _ (op ⦋0⦌))
    (fun s e => by
      rw [lift_fst_assoc, Category.id_comp]
      obtain ⟨z, w, g, rfl⟩ := ComposableArrows.mk₁_surjective e
      have he : v.app (op ⦋1⦌) (ComposableArrows.mk₁ g) =
          SemifreePair.edge ((Q.crystalPairs (functionsComplex k R)).map g) :=
        congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌))
          (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
      rw [he]
      exact isCoCartesianEdge_crystalPairs_functionsComplex hQ g)
  let b : Q.sections _⦋0⦌ := h.app _ (stdSimplex.obj₀Equiv.symm 0)
  have hb : sectionsAt.value (moduleFamilyProj k) (Q.pointAlgebras ▷ NFin.{u + 1})
      (NFin.pt.{u + 1} 1) b = v := by
    rw [sectionsAt.value, ← SSet.const_comp, ← lift_whiskerLeft_assoc, hh, lift_fst_assoc,
      Category.id_comp]
  have ha' : sectionsAt.value (moduleFamilyProj k) (Q.pointAlgebras ▷ NFin.{u + 1})
      (NFin.pt.{u + 1} 1) a = nerveMap ((Q.alg ⋙ SemifreePair.unitPairs k) ⋙
        SemifreePair.toTuples k) ≫ SemifreeTuples.toFamily k :=
    ha.trans ((congrArg (nerveMap Q.alg ≫ ·) SemifreePair.algebraConstantForms_unitSection).trans
      rfl)
  obtain ⟨ε₀, hε₀⟩ := SemifreeTuples.exists_isInvertibleEdge_sectionsAt
    (Functor.whiskerRight Q.unitTransformation (SemifreePair.toTuples k))
    (fun _ => ⟨rfl, rfl⟩) (fun _ => ⟨rfl, rfl⟩)
    (fun z => Eq.mpr (congrArg (moduleFamily k).IsInvertibleEdge
      (edge_toTuples (Q.unitTransformation.app z))) (isInvertibleEdge_unitTransformation hQ z))
    ha' hb
  obtain ⟨ε₁, hε₁⟩ := SemifreeTuples.exists_isInvertibleEdge_sectionsAt
    (Functor.whiskerRight Q.augmentationTransformation (SemifreePair.toTuples k))
    (fun z => ⟨rfl, InducedCategory.hom_ext (congrArg (fun φ : Q.alg.obj z ⟶ Q.alg.obj z => φ.hom)
      (Q.alg.map_id z))⟩)
    (fun _ => ⟨rfl, rfl⟩)
    (fun z => Eq.mpr (congrArg (moduleFamily k).IsInvertibleEdge
      (edge_toTuples (Q.augmentationTransformation.app z)))
      (isInvertibleEdge_augmentationTransformation hQ z))
    (value_crystalSections hQ (functionsComplex k R)) hb
  exact ⟨@asIso _ _ _ _ _ ((isInvertibleEdge_iff_isIso_homMk ε₀).1
      ((isInvertibleEdge_iff_edge _).1 hε₀)) ≪≫
    (@asIso _ _ _ _ _ ((isInvertibleEdge_iff_isIso_homMk ε₁).1
      ((isInvertibleEdge_iff_edge _).1 hε₁))).symm⟩

end PointModels

end SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals

end
