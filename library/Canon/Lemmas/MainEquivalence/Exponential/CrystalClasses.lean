import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.ModuleClasses
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.Sections

/-!
# The classes of the crystal of a module

At a point of a smooth affine scheme the crystal of a module over the differential operators is
resolved by a semifree module. Its classes of degree zero have values in the fibre of the module at
the point. These values are linear and natural in the point, and at the universal point they
identify the classes with the module.

## Main definitions and results

* `DerivedGeometry.SmoothCrystals.PointModels.classValue`: the values.
* `DerivedGeometry.SmoothCrystals.PointModels.classValue_push`: they are natural.
* `DerivedGeometry.SmoothCrystals.PointModels.bijective_classValue_universal`: the universal point.
-/

noncomputable section

universe u

open CategoryTheory DirectSum TensorProduct

namespace DerivedGeometry.SmoothCrystals.PointModels

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]

attribute [local instance] functionsModule

variable (N : ModuleCat.{u} (differentialOperators k R))

/-- Its semifree resolution. -/
abbrev resolvedSingle : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ :=
  (CochainComplex.SemifreeResolution.functor (differentialOperators k R)).obj (singleComplex N)

/-- The differential of the fibres of a module vanishes. -/
theorem sumDifferential_single (z : ClassicalPoint k R)
    (x : ⨁ n : ℤ, (fibreComplex z (singleComplex N)).X (-n)) :
    DGModule.sumDifferential (fibreComplex z (singleComplex N)) x = 0 := by
  induction x using DirectSum.induction_on with
  | zero => exact map_zero _
  | add x y hx hy => rw [map_add, hx, hy, add_zero]
  | of n y =>
    rw [DGModule.sumDifferential_of]
    refine (congrArg _ ?_).trans (map_zero _)
    change fibreDifferential z (singleComplex N) (-n) (-(n - 1)) y = 0
    induction y using TensorProduct.induction_on with
    | zero => exact map_zero _
    | add x y hx hy => rw [map_add, hx, hy, add_zero]
    | tmul a m =>
      rw [fibreDifferential_tmul, HomologicalComplex.single_obj_d]
      exact TensorProduct.tmul_zero _ a

/-- The augmentation of the resolution. -/
abbrev singleAugmentation : resolvedSingle N ⟶ singleComplex N :=
  (CochainComplex.SemifreeResolution.augmentation (differentialOperators k R)).app
    (singleComplex N)

variable {z w : ClassicalPoint k R}

variable (Q : PointModels k R)

/-- The pair of the crystal of a module at a point. -/
abbrev crystalPair (z : ClassicalPoint k R) : SemifreePair k :=
  (DGModulePair.resolution k).obj (Q.crystalObj (z, resolvedSingle N))

variable (z) in
/-- The module of the pair maps to the fibre of the module. -/
def toFibre : (Q.crystalPair N z).module.toDGModule ⟶
    (DGModule.ofComplex k (fibreComplex z (singleComplex N))).restrictScalars (Q.aug z) :=
  DGModule.Resolution.totalMap (Q.crystalObj (z, resolvedSingle N)).module ≫
    DGModule.restrictHom (Q.aug z) (DGModule.ofComplexMap k
      (fibreComplexMap z (singleAugmentation N)))

/-- Boundaries have value zero. -/
theorem toFibre_boundary {n : ℤ} {x : (Q.crystalPair N z).module.toDGModule.carrier}
    (hx : x ∈ (Q.crystalPair N z).module.toDGModule.boundaries n) :
    (Q.toFibre N z).toLinearMap x = 0 := by
  obtain ⟨y, -, rfl⟩ := AddSubgroup.mem_map.1 hx
  exact ((Q.toFibre N z).map_d y).trans (sumDifferential_single N z _)

variable (z) in
/-- The value of a class of degree zero in the fibre of the module. -/
def classValue : (Q.crystalPair N z).module.toDGModule.homology 0 →+
    (fibreComplex z (singleComplex N)).X (-0) :=
  QuotientAddGroup.lift _
    ((DirectSum.component z.alg ℤ (fun n : ℤ => (fibreComplex z (singleComplex N)).X (-n))
      0).toAddMonoidHom.comp ((Q.toFibre N z).toLinearMap.toAddMonoidHom.comp
        ((Q.crystalPair N z).module.toDGModule.cycles 0).subtype))
    fun _ hv => (congrArg (DirectSum.component z.alg ℤ
      (fun n : ℤ => (fibreComplex z (singleComplex N)).X (-n)) 0)
        (Q.toFibre_boundary N (AddSubgroup.mem_addSubgroupOf.1 hv))).trans (map_zero _)

/-- A cycle has its value in degree zero. -/
theorem toFibre_eq (v : (Q.crystalPair N z).module.toDGModule.cycles 0) :
    (Q.toFibre N z).toLinearMap v.1 =
      DirectSum.of (fun n : ℤ => (fibreComplex z (singleComplex N)).X (-n)) 0
        (Q.classValue N z (QuotientAddGroup.mk v)) := by
  obtain ⟨y, hy⟩ := (Q.toFibre N z).map_mem v.2.1
  refine hy.symm.trans (congrArg _ ?_)
  refine Eq.trans ?_ (congrArg (DirectSum.component z.alg ℤ
      (fun n : ℤ => (fibreComplex z (singleComplex N)).X (-n)) 0) hy)
  exact (DirectSum.of_eq_same (β := fun n : ℤ => (fibreComplex z (singleComplex N)).X (-n))
    0 y).symm

/-- Values are linear over the augmentation. -/
theorem classValue_smul (a : CommDGAlgCat.zeroCycles (Q.crystalPair N z).alg.1)
    (c : (Q.crystalPair N z).module.toDGModule.homology 0) :
    Q.classValue N z (CommDGAlgCat.toZeroHomology (Q.crystalPair N z).alg.1 a • c) =
      (show z.alg from (Q.aug z).toAlgHom a.1) • Q.classValue N z c := by
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective c
  let π := DirectSum.component z.alg ℤ (fun n : ℤ => (fibreComplex z (singleComplex N)).X (-n)) 0
  exact (congrArg π ((Q.toFibre N z).toLinearMap.map_smul a.1 v.1)).trans
    (π.map_smul (show z.alg from (Q.aug z).toAlgHom a.1) _)

/-- At the universal point the maps to the restricted complexes factor through the fibres. -/
theorem toRestrictedSum_single :
    Q.toRestrictedSum (singleComplex N) = Q.toFibre N (ClassicalPoint.universal k R) ≫
      Q.fibreToRestricted.app (singleComplex N) := by
  refine (congrArg (DGModule.Resolution.totalMap _ ≫ ·)
    (Q.fibreToRestricted.naturality (singleAugmentation N)).symm).trans ?_
  exact (Category.assoc _ _ _).symm

/-- **At the universal point the classes of degree zero are the module.** -/
theorem bijective_classValue_universal :
    Function.Bijective (Q.classValue N (ClassicalPoint.universal k R)) := by
  let u := ClassicalPoint.universal k R
  have hq := Q.quasiIsomorphisms_toRestrictedSum (singleComplex N) 0
  rw [toRestrictedSum_single] at hq
  refine ⟨(injective_iff_map_eq_zero _).2 fun c hc => ?_, fun m => ?_⟩
  · obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective c
    refine (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_addSubgroupOf.2 (hq.2 v.1 v.2 ?_))
    have h : (Q.toFibre N u).toLinearMap v.1 = 0 :=
      (Q.toFibre_eq N v).trans ((congrArg _ hc).trans (map_zero _))
    exact Eq.mpr (congrArg (· ∈ _) ((congrArg (Q.fibreToRestricted.app
      (singleComplex N)).toLinearMap h).trans (map_zero _))) (zero_mem _)
  · let ρ := Q.fibreToRestricted.app (singleComplex N)
    let x := DirectSum.of (fun n : ℤ => (fibreComplex u (singleComplex N)).X (-n)) 0 m
    have hρ : Function.Bijective ρ.toLinearMap := bijective_fibreSumHom (Q := Q) (singleComplex N)
    have hd : ∀ y, (Q.restrictedSum.obj (singleComplex N)).d (ρ.toLinearMap y) = 0 := fun y =>
      (ρ.map_d y).symm.trans
        ((congrArg ρ.toLinearMap (sumDifferential_single N u y)).trans (map_zero _))
    obtain ⟨y, hy, h⟩ := hq.1 (ρ.toLinearMap x) ⟨ρ.map_mem ⟨m, rfl⟩, hd x⟩
    obtain ⟨b, -, hb⟩ := AddSubgroup.mem_map.1 h
    obtain ⟨b, rfl⟩ := hρ.2 b
    have e : (Q.toFibre N u).toLinearMap y = x := hρ.1 (sub_eq_zero.1 (hb.symm.trans (hd b)))
    refine ⟨QuotientAddGroup.mk ⟨y, hy⟩, ?_⟩
    exact DirectSum.of_injective (β := fun n : ℤ => (fibreComplex u (singleComplex N)).X (-n)) 0
      ((Q.toFibre_eq N ⟨y, hy⟩).symm.trans e)

variable [Algebra.FiniteType k R] [∀ n, Module.Finite R (PrincipalParts k R n)]
  [∀ n, Module.Projective R (PrincipalParts k R n)]

/-- The maps of fibres along a map of points and the augmentation compose either way. -/
theorem sumMap_fibreMap_augmentation (g : z ⟶ w)
    (x : ⨁ n : ℤ, (fibreComplex z (resolvedSingle N)).X (-n)) :
    DGModule.sumMap (AlgHom.id k w.alg) (fibreMap (𝟙 w) (singleAugmentation N))
        (DGModule.sumMap g.toAlgHom (fibreMap g (𝟙 (resolvedSingle N))) x) =
      DGModule.sumMap g.toAlgHom (fibreMap g (𝟙 (singleComplex N)))
        (DGModule.sumMap (AlgHom.id k z.alg) (fibreMap (𝟙 z) (singleAugmentation N)) x) := by
  refine (DGModule.sumMap_sumMap g.toAlgHom (fibreMap g (𝟙 (resolvedSingle N))) _ _ g.toAlgHom
    (fibreMap g (singleAugmentation N)) (fun n y => ?_) x).symm.trans
    (DGModule.sumMap_sumMap _ _ _ _ _ _ (fun n y => ?_) x)
  · exact fibreHom_comp g (𝟙 w) (𝟙 _) ((singleAugmentation N).f n) y
  · exact fibreHom_comp (𝟙 z) g ((singleAugmentation N).f n) (𝟙 _) y

/-- The map of pairs along a map of points. -/
abbrev crystalPairMap (g : z ⟶ w) : Q.crystalPair N z ⟶ Q.crystalPair N w :=
  Q.resolvedMap (Prod.mkHom g (𝟙 (resolvedSingle N)))

/-- The map to the fibre, term by term. -/
theorem toFibre_apply (x : (Q.crystalPair N z).module.toDGModule.carrier) :
    (Q.toFibre N z).toLinearMap x =
      DGModule.sumMap (AlgHom.id k z.alg) (fibreMap (𝟙 z) (singleAugmentation N))
        ((DGModule.Resolution.totalMap
          (Q.crystalObj (z, resolvedSingle N)).module).toLinearMap x) := by
  refine (DGModule.ofComplexMap_apply (k := k) (fibreComplexMap z (singleAugmentation N))
    _).trans ?_
  refine congrArg (fun f : ∀ n : ℤ, (fibreComplex z (resolvedSingle N)).X n →ₗ[z.alg]
    (fibreComplex z (singleComplex N)).X n => DGModule.sumMap (AlgHom.id k z.alg) f _) ?_
  exact funext fun n => LinearMap.ext fun y => (fibreMap_id_eq z (singleAugmentation N) n y).symm

/-- These maps are natural in the point. -/
theorem toFibre_map (g : z ⟶ w) (x : (Q.crystalPair N z).module.toDGModule.carrier) :
    (Q.toFibre N w).toLinearMap (DGModuleOver.Hom.apply (Q.crystalPairMap N g) x) =
      DGModule.sumMap g.toAlgHom (fibreMap g (𝟙 (singleComplex N)))
        ((Q.toFibre N z).toLinearMap x) :=
  (Q.toFibre_apply N _).trans
    ((congrArg (DGModule.sumMap (AlgHom.id k w.alg) (fibreMap (𝟙 w) (singleAugmentation N)))
      (Q.totalMap_resolvedMap (Prod.mkHom g (𝟙 (resolvedSingle N))) x)).trans
        ((sumMap_fibreMap_augmentation N g _).trans
          (congrArg (DGModule.sumMap g.toAlgHom (fibreMap g (𝟙 (singleComplex N))))
            (Q.toFibre_apply N x).symm)))

/-- Values are natural in the point. -/
theorem classValue_push (g : z ⟶ w) (c : (Q.crystalPair N z).module.toDGModule.homology 0) :
    Q.classValue N w (SemifreePair.pushClass (Q.crystalPairMap N g) c) =
      fibreMap g (𝟙 (singleComplex N)) (-0) (Q.classValue N z c) := by
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective c
  rw [SemifreePair.pushClass_mk]
  refine (congrArg (DirectSum.component w.alg ℤ
    (fun n : ℤ => (fibreComplex w (singleComplex N)).X (-n)) 0) (Q.toFibre_map N g v.1)).trans ?_
  rfl

end DerivedGeometry.SmoothCrystals.PointModels

end
