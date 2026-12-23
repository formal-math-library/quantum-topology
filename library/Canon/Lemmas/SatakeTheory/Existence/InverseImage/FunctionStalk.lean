import Canon.DerivedGeometry.DModuleTuples
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.StalkTorModule
import Canon.Lemmas.LanglandsStatement.ExtensionByZero.StalkExact
import Canon.Lemmas.SatakeTheory.Existence.InverseImage.BaseChangeFunctor
import Canon.Lemmas.SatakeCategory.InverseImageSections

/-!
# Stalks of complexes of D-modules over the functions

The stalk of a D-module at a point is a module over the functions near the point, and
quasi-isomorphisms of complexes of D-modules are seen there.  A complex of quasi-coherent D-modules
that is K-flat over the functions on affine opens has K-flat stalks.

## Main definitions and results

* `SatakeTheory.functionStalk`: the functor.
* `SatakeTheory.quasiIso_iff_functionStalk`.
* `SatakeTheory.isKFlat_functionStalk`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands ClassicalLanglands.DerivedTensor

namespace SatakeTheory

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k))) (x : X.left)

/-- The stalks of D-modules as modules over the functions near the point. -/
def functionStalk : SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
    ModuleCat.{u} (X.left.presheaf.stalk x) :=
  SheafOfModules.forget _ ⋙ moduleStalk (differentialOperatorSheaf X).obj x ⋙
    ModuleCat.restrictScalars (stalkCoeff X x)

instance : (functionStalk X x).Additive := by
  unfold functionStalk
  infer_instance

variable {X}

theorem exact_iff_functionStalk
    (S : ShortComplex (SheafOfModules.{u} (differentialOperatorSheaf X))) :
    S.Exact ↔ ∀ x, (S.map (functionStalk X x)).Exact := by
  rw [SheafOfModules.exact_iff_stalkAb]
  refine forall_congr' fun x => ?_
  rw [ShortComplex.ab_exact_iff, ShortComplex.moduleCat_exact_iff]
  rfl

/-- **Quasi-isomorphisms are seen on the stalks.** -/
theorem quasiIso_iff_functionStalk
    {K L : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ} (a : K ⟶ L) :
    QuasiIso a ↔ ∀ x, QuasiIso (((functionStalk X x).mapHomologicalComplex _).map a) := by
  simp only [CochainComplex.quasiIso_iff_acyclic_mappingCone]
  have e (x) (n) : HomologicalComplex.ExactAt (CochainComplex.mappingCone
        (((functionStalk X x).mapHomologicalComplex (ComplexShape.up ℤ)).map a)) n ↔
      HomologicalComplex.ExactAt (((functionStalk X x).mapHomologicalComplex _).obj
        (CochainComplex.mappingCone a)) n :=
    let i := CochainComplex.mappingCone.mapHomologicalComplexIso a (functionStalk X x)
    ⟨fun h => h.of_iso i.symm, fun h => h.of_iso i⟩
  simp only [HomologicalComplex.Acyclic, e, HomologicalComplex.exactAt_iff,
    exact_iff_functionStalk]
  exact forall_comm

section Sections

variable {x} {U : X.left.Opens} (hx : x ∈ U)

/-- The sections of D-modules over an open as modules over the functions. -/
abbrev functionSections (U : X.left.Opens) :
    SheafOfModules.{u} (differentialOperatorSheaf X) ⥤ ModuleCat.{u} Γ(X.left, U) :=
  forgetAction X ⋙ Scheme.Modules.toPresheafOfModules X.left ⋙
    PresheafOfModules.evaluation _ (op U)

instance (U : X.left.Opens) : (functionSections U).Additive where
  map_add := rfl

/-- The germs of sections. -/
def germTrans : functionSections U ⟶
    functionStalk X x ⋙ ModuleCat.restrictScalars (X.left.presheaf.germ U x hx).hom where
  app M := ModuleCat.ofHom (R := Γ(X.left, U)) (X := (functionSections U).obj M)
    (Y := (ModuleCat.restrictScalars (X.left.presheaf.germ U x hx).hom).obj
      ((functionStalk X x).obj M))
    { toFun := TopCat.Presheaf.germ M.val.presheaf U x hx
      map_add' := map_add (TopCat.Presheaf.germ M.val.presheaf U x hx).hom
      map_smul' := fun r s => (PresheafOfModules.germ_ringCat_smul M.val x U hx _ s).trans
        (congrArg (fun P : OperatorStalk X x =>
          P • TopCat.Presheaf.germ M.val.presheaf U x hx s) (stalkCoeff_germ X x hx r).symm) }
  naturality M N a := by
    ext s
    exact (moduleStalk_map_germ a.val hx s).symm

/-- **The stalks of quasi-coherent D-modules are localisations of the sections over affine
opens.** -/
theorem isBaseChangeMap_germTrans (hU : IsAffineOpen U)
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : isQuasicoherentDModule X M) :
    (X.left.presheaf.germ U x hx).hom.IsBaseChangeMap (semilinearApp (germTrans hx) M) := by
  have : ((forgetAction X).obj M).IsQuasicoherent := hM
  let g := (X.left.presheaf.germ U x hx).hom
  let : Algebra Γ(X.left, U) (X.left.presheaf.stalk x) := g.toAlgebra
  have := hU.isLocalization_stalk ⟨x, hx⟩
  let := Scheme.Modules.stalkModuleSections ((forgetAction X).obj M) hx
  let Mx := (functionStalk X x).obj M
  let : Module Γ(X.left, U) Mx := Module.compHom Mx g
  have : IsScalarTower Γ(X.left, U) (X.left.presheaf.stalk x) Mx :=
    .of_algebraMap_smul fun _ _ => rfl
  let l : Γ((forgetAction X).obj M, U) →ₗ[Γ(X.left, U)] Mx := ((germTrans hx).app M).hom
  have h := Scheme.Modules.isLocalizedModule_germLinearMap (M := (forgetAction X).obj M) hU hx
  have hs (r : Γ(X.left, U)) (y : Mx) : r • y = (HSMul.hSMul (α := Γ(X.left, U))
      (β := ↑(((forgetAction X).obj M).presheaf.stalk x)) r y : _) :=
    (stalkSMul_eq M x (g r) y).symm
  have hl : IsLocalizedModule (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl l := by
    refine ⟨fun s => ?_, fun y => ?_, fun {a b} hab => h.exists_of_eq hab⟩
    · have hu := h.map_units s
      rw [Module.End.isUnit_iff] at hu ⊢
      refine ⟨fun a b hab => hu.1 ((hs _ a).symm.trans (hab.trans (hs _ b))), fun y => ?_⟩
      obtain ⟨a, ha⟩ := hu.2 y
      exact ⟨a, (hs _ a).trans ha⟩
    · obtain ⟨⟨a, s⟩, hs'⟩ := h.surj y
      exact ⟨⟨a, s⟩, (hs _ y).trans hs'⟩
  exact .of_isBaseChange ((isLocalizedModule_iff_isBaseChange
    (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl (X.left.presheaf.stalk x) l).1 hl) rfl
      fun _ => rfl

variable (x) in
/-- **K-flat complexes of quasi-coherent D-modules have K-flat stalks.** -/
theorem isKFlat_functionStalk
    {K : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ}
    (hK : isKFlatDModuleComplex X K) :
    CochainComplex.IsKFlat (((functionStalk X x).mapHomologicalComplex _).obj K) := by
  obtain ⟨U, hU, hx, -⟩ :=
    exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : X.left.Opens) from trivial)
  exact isKFlat_of_isBaseChangeMap (germTrans hx)
    (fun n => isBaseChangeMap_germTrans hx hU (hK.1 n)) (hK.2 U hU)

end Sections

end SatakeTheory
