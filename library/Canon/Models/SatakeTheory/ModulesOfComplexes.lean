import Canon.Lemmas.DerivedGeometry.DeRhamLine.TautModules
import Canon.Lemmas.FurtherTheory.DeRhamLine.PlainComplexes
import Canon.Lemmas.SatakeTheory.ForgetfulFunctor.Values
import Canon.Models.FurtherTheory.QCAffine.DGSheaves
import Canon.SatakeTheory.ForgetfulFunctor

/-!
# Complexes of modules over the polynomials, as modules over the polynomial dg algebra

The functor that takes a complex to the module that it is exists, and it is unique up to natural
equivalence.

## Main results

* `SatakeTheory.exists_isModuleOfComplex`
-/

noncomputable section

universe u

open CategoryTheory Opposite MonoidalCategory CartesianMonoidalCategory Simplicial SSet InfinityCat
  DerivedGeometry CobordismGeneral.Localisation FurtherTheory.DeRhamLine

namespace SatakeTheory

section Complexes

variable {k : Type u} [CommRing k] {A : Type u} [CommRing A] [Algebra k A]

attribute [local instance] degreeZeroModule

/-- One degree of a semifree module, mapped to that of its base change to homology in degree
zero. -/
def semifreeToPlainApp (M : SemifreeModuleCat (CommDGAlgCat.ofAlgebra k A).obj) (n : ℤ) :
    ((semifreeComplex k A).obj M).X n ⟶ ((plainComplex k A).obj M).X n :=
  ModuleCat.ofHom
    (X := ((semifreeComplex k A).obj M).X n) (Y := ((plainComplex k A).obj M).X n)
    { toFun := fun x => degMk n
        (SemifreeModule.toBaseChange M (toZeroHomologyHom (deg_ofAlgebra_eq_bot k A))
          (show part M.toDGModule n from x).1)
        (SemifreeModule.toBaseChange_mem M _ (show part M.toDGModule n from x).2)
      map_add' := fun x y => degVal_injective n
        (map_add (SemifreeModule.toBaseChange M (toZeroHomologyHom (deg_ofAlgebra_eq_bot k A)))
          (show part M.toDGModule n from x).1 (show part M.toDGModule n from y).1)
      map_smul' := fun a x => degVal_injective n
        ((SemifreeModule.toBaseChange_smul M (toZeroHomologyHom (deg_ofAlgebra_eq_bot k A)) a
          (show part M.toDGModule n from x).1).trans
            (congrArg (· • SemifreeModule.toBaseChange M
              (toZeroHomologyHom (deg_ofAlgebra_eq_bot k A)) (show part M.toDGModule n from x).1)
              (toZeroHomologyHom_eq k A a))) }

/-- The complex of a semifree module, mapped to that of its base change. -/
def semifreeToPlainHom (M : SemifreeModuleCat (CommDGAlgCat.ofAlgebra k A).obj) :
    (semifreeComplex k A).obj M ⟶ (plainComplex k A).obj M where
  f := semifreeToPlainApp M
  comm' i j h := by
    obtain rfl : j + 1 = i := h
    let χ := toZeroHomologyHom (deg_ofAlgebra_eq_bot k A)
    let B := (SemifreeModule.baseChange M χ).toDGModule
    have h₁ : ((semifreeComplex k A).obj M).d (j + 1) j = partBoundary M.toDGModule j :=
      ChainComplex.of_d (fun n => ModuleCat.of A (part M.toDGModule n))
        (partBoundary M.toDGModule) j
    have h₂ : (degComplex B).d (j + 1) j = degD B j :=
      ChainComplex.of_d (fun n => ModuleCat.of _ (degSubmodule B n)) (degD B) j
    refine (congrArg (fun φ => semifreeToPlainApp M (j + 1) ≫ (ModuleCat.restrictScalars.{u}
      (zeroHomologyRingEquiv k A).toRingHom).map φ) h₂).trans ?_
    refine Eq.trans ?_ (congrArg (· ≫ semifreeToPlainApp M j) h₁).symm
    exact ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext
      (SemifreeModule.toBaseChange_d M χ (show part M.toDGModule (j + 1) from x).1).symm)

variable (k A) in
/-- The complex of a semifree module over an algebra in degree zero is, naturally, that of its
base change to homology in degree zero. -/
def semifreeToPlain : semifreeComplex k A ⟶ plainComplex k A where
  app := semifreeToPlainHom
  naturality M _ f := HomologicalComplex.Hom.ext (funext fun n =>
    ModuleCat.hom_ext (LinearMap.ext fun x => degVal_injective n
      (SemifreeModule.baseChangeHom_toBaseChange (toZeroHomologyHom (deg_ofAlgebra_eq_bot k A))
        f.hom (show part M.toDGModule n from x).1).symm))

/-- It is a quasi-isomorphism. -/
theorem quasiIso_semifreeToPlain (M : SemifreeModuleCat (CommDGAlgCat.ofAlgebra k A).obj) :
    QuasiIso ((semifreeToPlain k A).app M) := by
  let χ := toZeroHomologyHom (deg_ofAlgebra_eq_bot k A)
  let B := (SemifreeModule.baseChange M χ).toDGModule
  refine quasiIso_of_bijective _ fun n => ⟨fun x y h => ?_, fun y => ?_⟩
  · have hχ : Function.Injective χ.toAlgHom := fun a b hab =>
      (zeroHomologyRingEquiv k A).injective
        (((toZeroHomologyHom_eq k A a).symm.trans hab).trans (toZeroHomologyHom_eq k A b))
    exact Subtype.ext (Finsupp.mapRange_injective χ.toAlgHom (map_zero χ.toAlgHom) hχ
      (congrArg (degVal (M := B) n) h))
  · obtain ⟨x, hx, e⟩ := (isAcyclicSurjection_toBaseChangeHom (deg_ofAlgebra_eq_bot k A)
      (homologyVanishes_ofAlgebra k A) M).1 n (degVal (M := B) n y)
        (degVal_mem (M := B) n y)
    exact ⟨(⟨x, hx⟩ : part M.toDGModule n), degVal_injective n e⟩

end Complexes

section Modules

variable {k : Type u} [Field k] [CharZero k] (R : {R : CommDGAlgCat.{u} k // IsSemifree R})

/-- Semifree modules, mapped to the infinity-category of modules. -/
abbrev semifreeToModules : nerve (SemifreeModuleCat R.1.obj) ⟶ moduleCategory R :=
  nerveMap (moduleFunctor R) ≫ CoherentNerve.ofNerve (semifreeModules R).Obj ≫ toModuleCategory R

/-- The modules are the localisation of the semifree ones. -/
theorem isLocalizationAt_semifreeToModules :
    IsLocalizationAt (nerveEdges (SemifreeModuleCat.quasiIsomorphisms R.1.obj))
      (semifreeToModules R) := by
  have := quasicategory_moduleCategory R
  have h := isLocalizationAt_comp_of_isEquivalence
    (FurtherTheory.QCAffine.isLocalizationAt_semifreeModules (R := R))
    (isEquivalence_of_isIso (toModuleCategory R))
  rwa [Category.assoc] at h

omit [CharZero k] in
/-- Semifree modules as tuples with one position, in the family of modules. -/
theorem semifreeSingle_constantForms :
    nerveMap (semifreeSingle R.1) ≫ constantForms R =
      semifreeToModules R ≫ (InfinityCat.underlying (modProj (algebraVertex R))).ι := by
  have h₁ : semifreeSingle R.1 ⋙ operatorTuples R = SemifreePair.oneModule R :=
    CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq
      (InducedCategory.hom_ext (ModuleTuple.Hom.ext rfl rfl fun _ _ => rfl))
  have h₂ : semifreeToModules R ≫ moduleCategoryIncl R =
      nerveMap (SemifreePair.oneModule R ⋙ tupleConstantForms k) ≫
        CoherentNerve.ofNerve (moduleTuples k).Obj := by
    simp only [Category.assoc, toModuleCategory_incl]
    refine (congrArg (nerveMap (moduleFunctor R) ≫ ·)
      (CoherentNerve.ofNerve_comp_mapOfEnriched (semifreeModulesIncl R))).symm.trans ?_
    exact (congrArg (fun F => nerveMap F ≫ CoherentNerve.ofNerve (moduleTuples k).Obj)
      (SemifreePair.oneModule_tupleConstantForms (R := R))).symm
  rw [← cancel_mono (Mod (algebraVertex R)).ι]
  refine ((Category.assoc _ _ _).trans (congrArg (nerveMap (semifreeSingle R.1) ≫ ·)
    (Subcomplex.lift_ι _ _))).trans ?_
  refine Eq.trans ?_ (h₂.symm.trans (Category.assoc _ _ _).symm)
  refine (congrArg (fun F => nerveMap (semifreeSingle R.1 ⋙ F) ≫
    CoherentNerve.ofNerve (moduleTuples k).Obj)
      (operatorTuples_tupleConstantForms R).symm).trans ?_
  exact congrArg (fun F => nerveMap (F ⋙ tupleConstantForms k) ≫
    CoherentNerve.ofNerve (moduleTuples k).Obj) h₁

end Modules

section Fibres

variable {C D S : SSet.{u}}

/-- Maps into a fibre that are naturally equivalent over the base are naturally equivalent. -/
theorem areNaturallyEquivalent_of_comp_fibre_ι {q : D ⟶ S} {s : S _⦋0⦌}
    {F G : C ⟶ (fibre q s : SSet.{u})}
    (h : AreNaturallyEquivalentOver q (F ≫ (fibre q s).ι) (G ≫ (fibre q s).ι)) :
    AreNaturallyEquivalent F G := by
  have := h.innerFibration
  obtain ⟨H, h₀, h₁, hq, hH⟩ := h.exists_invertibleTransformation
  have hs : H ≫ q = SSet.const s := by
    rw [hq, Category.assoc, fibre_ι_comp, comp_const, comp_const]
  let K : C ⊗ Δ[1] ⟶ (fibre q s : SSet.{u}) := Subcomplex.lift H (range_le_fibre q s H hs)
  have hK : K ≫ (fibre q s).ι = H := Subcomplex.lift_ι _ _
  refine ⟨K, ?_, ?_, fun c => ?_⟩
  · rw [← cancel_mono (fibre q s).ι, Category.assoc, hK, h₀]
  · rw [← cancel_mono (fibre q s).ι, Category.assoc, hK, h₁]
  · have hbase : q.app _ (yonedaEquiv (lift (const c) (𝟙 Δ[1]) ≫ H)) = S.σ 0 s := by
      refine (app_component_eq hq c).trans (congrArg (S.σ 0) ?_)
      rw [Category.assoc, fibre_ι_comp, comp_const, const_app_zero]
    obtain ⟨e, he, he'⟩ := exists_invertible_fibre_edge (hH c) hbase
    obtain rfl : e = yonedaEquiv (lift (const c) (𝟙 Δ[1]) ≫ K) := by
      refine Subtype.ext (he.trans ?_)
      exact (congrArg (fun f => yonedaEquiv (lift (const c) (𝟙 Δ[1]) ≫ f)) hK.symm).trans
        ((congrArg yonedaEquiv (Category.assoc _ _ _).symm).trans (SSet.yonedaEquiv_comp _ _))
    exact he'

end Fibres

section Existence

variable {k : Type u} [Field k] [CharZero k] {n : ℕ}
  {T T' : nerve (ChainComplex (ModuleCat.{u} (MvPolynomial (Fin n) k)) ℤ) ⟶
    moduleCategory (polynomialDGAlgebra k n)}

omit [CharZero k] in
/-- The functor that takes a complex to the module that it is is a localisation at the
quasi-isomorphisms. -/
theorem IsModuleOfComplex.isLocalizationAt (hT : IsModuleOfComplex T) :
    IsLocalizationAt (nerveEdges (HomologicalComplex.quasiIso
      (ModuleCat.{u} (MvPolynomial (Fin n) k)) (ComplexShape.down ℤ))) T := by
  have := quasicategory_moduleCategory (polynomialDGAlgebra k n)
  exact isLocalizationAt_mem_of_isLocalization hT.1

omit [CharZero k] in
/-- It takes the complex of a semifree module to that module. -/
theorem IsModuleOfComplex.natEquiv (hT : IsModuleOfComplex T) :
    NatEquiv (nerveMap (semifreeComplex k _) ≫ T)
      (semifreeToModules (polynomialDGAlgebra k n)) := by
  have := quasicategory_moduleCategory (polynomialDGAlgebra k n)
  refine natEquiv_of_areNaturallyEquivalent (areNaturallyEquivalent_of_comp_fibre_ι ?_)
  exact (congrArg₂ (AreNaturallyEquivalentOver _) (Category.assoc _ _ _).symm
    (semifreeSingle_constantForms _)).mp hT.2

/-- The two conditions suffice. -/
theorem isModuleOfComplex_of_natEquiv
    (hT : IsLocalizationAt (nerveEdges (HomologicalComplex.quasiIso
      (ModuleCat.{u} (MvPolynomial (Fin n) k)) (ComplexShape.down ℤ))) T)
    (h : NatEquiv (nerveMap (semifreeComplex k _) ≫ T)
      (semifreeToModules (polynomialDGAlgebra k n))) : IsModuleOfComplex T := by
  have := quasicategory_moduleCategory (polynomialDGAlgebra k n)
  refine ⟨isLocalization_of_isLocalizationAt_mem hT, ?_⟩
  have := (isSymmetricMonoidal_modProj (polynomialDGAlgebra k n)).isCoCartesianFibration.1
  exact (congrArg₂ (AreNaturallyEquivalentOver _) (Category.assoc _ _ _)
    (semifreeSingle_constantForms _).symm).mp (areNaturallyEquivalent_of_natEquiv h).comp_fibre_ι

variable (k n) in
/-- **The functor that takes a complex to the module that it is exists.** -/
theorem exists_isModuleOfComplex :
    ∃ T : nerve (ChainComplex (ModuleCat.{u} (MvPolynomial (Fin n) k)) ℤ) ⟶
      moduleCategory (polynomialDGAlgebra k n), IsModuleOfComplex T := by
  have := quasicategory_moduleCategory (polynomialDGAlgebra k n)
  have := quasicategory_derivedInfinityCategory (ModuleCat.{u} (MvPolynomial (Fin n) k))
  obtain ⟨q, hq⟩ := exists_isLocalizationAt_derivedInfinityCategory.{u}
    (ModuleCat.{u} (MvPolynomial (Fin n) k))
  obtain ⟨Φ, hΦ, hne⟩ := exists_isEquivalence_plainComplex
    (isLocalizationAt_semifreeToModules (polynomialDGAlgebra k n)) hq
  have hT := isLocalizationAt_comp_of_isEquivalence hq hΦ
  exact ⟨q ≫ Φ, isModuleOfComplex_of_natEquiv hT (natEquiv_trans (natEquiv_nerveMap_comp_of_app hT.1
    (semifreeToPlain k (MvPolynomial (Fin n) k)) quasiIso_semifreeToPlain) hne)⟩

/-- A functor naturally equivalent to it takes a complex to the module that it is. -/
theorem IsModuleOfComplex.of_areNaturallyEquivalent (hT : IsModuleOfComplex T)
    (h : AreNaturallyEquivalent T T') : IsModuleOfComplex T' := by
  have := quasicategory_moduleCategory (polynomialDGAlgebra k n)
  have h' := natEquiv_of_areNaturallyEquivalent h
  exact isModuleOfComplex_of_natEquiv (isLocalizationAt_of_natEquiv inferInstance this
    hT.isLocalizationAt h') (natEquiv_trans (natEquiv_comp_left _ (natEquiv_symm h')) hT.natEquiv)

/-- **The functor that takes a complex to the module that it is is unique.** -/
theorem IsModuleOfComplex.areNaturallyEquivalent (hT : IsModuleOfComplex T)
    (hT' : IsModuleOfComplex T') : AreNaturallyEquivalent T T' := by
  have := quasicategory_moduleCategory (polynomialDGAlgebra k n)
  obtain ⟨G, hG⟩ := exists_extension hT.isLocalizationAt this T' hT'.isLocalizationAt.1
  have h₁ : NatEquiv (semifreeToModules (polynomialDGAlgebra k n) ≫ G)
      (semifreeToModules (polynomialDGAlgebra k n) ≫ 𝟙 _) := by
    refine natEquiv_trans (natEquiv_comp_right (natEquiv_symm hT.natEquiv) G) ?_
    rw [Category.assoc, Category.comp_id]
    exact natEquiv_trans (natEquiv_comp_left _ hG) hT'.natEquiv
  have h₂ := natEquiv_comp_left T (natEquiv_of_comp (isLocalizationAt_semifreeToModules _) this h₁)
  rw [Category.comp_id] at h₂
  exact areNaturallyEquivalent_of_natEquiv (natEquiv_trans (natEquiv_symm h₂) hG)

end Existence

section Forgetful

variable {k : Type u} [Field k] [CharZero k] {n : ℕ}

variable (k n) in
/-- Complexes of Weyl modules, with the action of the polynomials alone. -/
abbrev restrictPolynomials :
    ChainComplex (ModuleCat.{u} (WeylAlgebra k (Fin n))) ℤ ⥤
      ChainComplex (ModuleCat.{u} (MvPolynomial (Fin n) k)) ℤ :=
  (ModuleCat.restrictScalars.{u} (WeylAlgebra.ofPolynomial (R := k) (σ := Fin n)).toRingHom
    ).mapHomologicalComplex (ComplexShape.down ℤ)

variable (k n) in
/-- **The forgetful functor exists.** -/
theorem exists_isForgetfulFunctor :
    ∃ F : derivedInfinityCategory (ModuleCat.{u} (WeylAlgebra k (Fin n))) ⟶
      moduleCategory (polynomialDGAlgebra k n), IsForgetfulFunctor F := by
  obtain ⟨T, hT⟩ := exists_isModuleOfComplex k n
  have hR := quasicategory_moduleCategory (polynomialDGAlgebra k n)
  have := quasicategory_derivedInfinityCategory (ModuleCat.{u} (WeylAlgebra k (Fin n)))
  obtain ⟨F, hF⟩ := exists_extension
    (isLocalizationAt_derivedOfFibrant (ModuleCat.{u} (WeylAlgebra k (Fin n)))) hR
    (nerveMap ((IsFibrantComplex _).ι ⋙ restrictPolynomials k n) ≫ T) fun e he =>
      hT.isLocalizationAt.1 _ (@quasiIso_restrictScalars_map _ _ _ _
        (WeylAlgebra.ofPolynomial (R := k) (σ := Fin n)).toRingHom _ _ _ he)
  exact ⟨F, T, hT, areNaturallyEquivalent_of_natEquiv hF⟩

variable {F F' : derivedInfinityCategory (ModuleCat.{u} (WeylAlgebra k (Fin n))) ⟶
  moduleCategory (polynomialDGAlgebra k n)}

/-- **The forgetful functor is unique.** -/
theorem IsForgetfulFunctor.areNaturallyEquivalent (hF : IsForgetfulFunctor F)
    (hF' : IsForgetfulFunctor F') : AreNaturallyEquivalent F F' := by
  obtain ⟨T, hT, h⟩ := hF
  obtain ⟨T', hT', h'⟩ := hF'
  have hR := quasicategory_moduleCategory (polynomialDGAlgebra k n)
  have := quasicategory_derivedInfinityCategory (ModuleCat.{u} (WeylAlgebra k (Fin n)))
  refine areNaturallyEquivalent_of_natEquiv (natEquiv_of_comp
    (isLocalizationAt_derivedOfFibrant (ModuleCat.{u} (WeylAlgebra k (Fin n)))) hR ?_)
  exact natEquiv_trans (natEquiv_of_areNaturallyEquivalent h) (natEquiv_trans
    (natEquiv_comp_left _ (natEquiv_of_areNaturallyEquivalent (hT.areNaturallyEquivalent hT')))
      (natEquiv_symm (natEquiv_of_areNaturallyEquivalent h')))

/-- A functor naturally equivalent to the forgetful functor is forgetful. -/
theorem IsForgetfulFunctor.of_areNaturallyEquivalent (hF : IsForgetfulFunctor F)
    (h : AreNaturallyEquivalent F F') : IsForgetfulFunctor F' := by
  obtain ⟨T, hT, h'⟩ := hF
  have hR := quasicategory_moduleCategory (polynomialDGAlgebra k n)
  have := quasicategory_derivedInfinityCategory (ModuleCat.{u} (WeylAlgebra k (Fin n)))
  exact ⟨T, hT, areNaturallyEquivalent_of_natEquiv (natEquiv_trans (natEquiv_comp_left _
    (natEquiv_symm (natEquiv_of_areNaturallyEquivalent h)))
      (natEquiv_of_areNaturallyEquivalent h'))⟩

variable (hF : IsForgetfulFunctor F)
  (M : (IsFibrantComplex (ModuleCat.{u} (WeylAlgebra k (Fin n)))).FullSubcategory)
  {N : SemifreeModuleCat (polynomialDGAlgebra k n).1.obj}

include hF

/-- A quasi-isomorphism from a semifree module to a complex of Weyl modules, over the polynomials,
identifies the underlying module of the complex. -/
theorem IsForgetfulFunctor.vertexIso
    (f : (semifreeComplex k _).obj N ⟶ (restrictPolynomials k n).obj M.obj) (hf : QuasiIso f) :
    (moduleCategory (polynomialDGAlgebra k n)).VertexIso (moduleObject _ N)
      (derivedValueAt F M) := by
  obtain ⟨T, hT, h⟩ := hF
  have := hT.1.1
  obtain ⟨i₁⟩ := vertexIso_moduleObject hT.2 N
  obtain ⟨i₂⟩ := nonempty_hoIso_of_edge ((nerve.edgeMk f).map T)
    ((isInvertibleEdge_iff_edge _).2 (hT.isLocalizationAt.1 (ComposableArrows.mk₁ f) hf))
  obtain ⟨i₃⟩ := vertexIso_of_areNaturallyEquivalent h M
  exact ⟨i₁.symm ≪≫ i₂ ≪≫ i₃.symm⟩

/-- **A functor of complexes that inverts quasi-isomorphisms has the same value on a complex of Weyl
modules and on its underlying module.** -/
theorem IsForgetfulFunctor.nonempty_iso
    (h : (moduleCategory (polynomialDGAlgebra k n)).VertexIso (moduleObject _ N)
      (derivedValueAt F M))
    {C : Type (u + 1)} [Category.{u} C]
    {H : ChainComplex (ModuleCat.{u} (MvPolynomial (Fin n) k)) ℤ ⥤ C}
    (hH : ∀ ⦃X Y⦄ (f : X ⟶ Y), QuasiIso f → IsIso (H.map f)) :
    Nonempty (H.obj ((semifreeComplex k _).obj N) ≅
      H.obj ((restrictPolynomials k n).obj M.obj)) := by
  obtain ⟨T, hT, h'⟩ := hF
  obtain ⟨i⟩ := h
  obtain ⟨i'⟩ := vertexIso_of_areNaturallyEquivalent h' M
  exact nonempty_iso_of_vertexIso_moduleObject hT.2 (W := HomologicalComplex.quasiIso _ _) hT.1
    ⟨i ≪≫ i'⟩ hH

end Forgetful

end SatakeTheory
