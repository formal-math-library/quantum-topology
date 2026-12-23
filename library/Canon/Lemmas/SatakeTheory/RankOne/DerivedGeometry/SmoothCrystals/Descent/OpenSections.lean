import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.DModule.AffineHom
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.DModule.OpenDirectImage
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.Descent.DModuleCover
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.Resolution.AffineSupport

/-!
# Sections of D-modules over an affine open

For an affine open `W` of a scheme over `k`, the operators on `W` are the differential operators
of the functions `R` on `W`, so sections over `W` give a functor from quasi-coherent D-modules to
modules over the differential operators of `R`. It is exact, and the functors of the members of an
affine cover jointly detect quasi-isomorphisms.

## Main definitions and results

* `DerivedGeometry.SmoothCrystals.openOperatorsEquiv`;
* `DerivedGeometry.SmoothCrystals.openSections`, `openSectionsUnderlyingIso`;
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace ClassicalLanglands
  SatakeTheory.RankOne.ClassicalLanglands

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals

open _root_.DerivedGeometry _root_.DerivedGeometry.SmoothCrystals

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

section Functor

variable {W : X.left.Opens} (hW : IsAffineOpen W)

/-- The operators on an affine open are the differential operators of its functions. -/
def openOperatorsEquiv : differentialOperatorsOn X W ≃ₐ[k] differentialOperators k Γ(X.left, W) :=
  AlgEquiv.ofBijective (evalOperators X hW.isCompact)
    ⟨evalOperators_injective X hW, fun P => by
      obtain ⟨n, hn⟩ := P.2
      obtain ⟨Q, hQ⟩ := exists_eval_eq_of_isAffineOpen X hW P.1 hn
      exact ⟨Q, Subtype.ext hQ⟩⟩

theorem openOperatorsEquiv_mulOn (r : Γ(X.left, W)) :
    openOperatorsEquiv hW (mulOn X W r) = mulOperator r :=
  Subtype.ext (LinearMap.ext fun s => by
    change restrictSections X (le_refl W) r * s = r * s
    rw [restrictSections_self])

theorem openOperatorsEquiv_symm_mulOperator (r : Γ(X.left, W)) :
    (openOperatorsEquiv hW).symm (mulOperator r) = mulOn X W r :=
  (openOperatorsEquiv hW).symm_apply_eq.2 (openOperatorsEquiv_mulOn hW r).symm

/-- The operators on an affine open, as a ring of the sheaf of operators, are the differential
operators of its functions. -/
private def sheafOperatorsEquiv :
    differentialOperators k Γ(X.left, W) ≃+* (differentialOperatorSheaf X).obj.obj (op W) :=
  (openOperatorsEquiv hW).symm.toRingEquiv

private theorem sheafOperatorsEquiv_functionsHom (r : Γ(X.left, W)) :
    sheafOperatorsEquiv hW (functionsHom k Γ(X.left, W) r) =
      (structureToDifferentialOperatorSheaf X).hom.app (op W) r :=
  openOperatorsEquiv_symm_mulOperator hW r

variable (W) in
/-- Sections over an open of quasi-coherent D-modules, over the operators on it. -/
abbrev operatorSections :
    DModule X ⥤ ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op W)) :=
  (isQuasicoherentDModule X).ι ⋙
    SheafOfModules.evaluation (R := differentialOperatorSheaf X) (op W)

/-- Modules over the operators on an affine open and over the differential operators of its
functions. -/
def operatorsModulesEquiv :
    ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op W)) ≌
      ModuleCat.{u} (differentialOperators k Γ(X.left, W)) :=
  ModuleCat.restrictScalarsEquivalenceOfRingEquiv (sheafOperatorsEquiv hW)

/-- Sections over an affine open of quasi-coherent D-modules, over the differential operators of
the functions on it. -/
def openSections : DModule X ⥤ ModuleCat.{u} (differentialOperators k Γ(X.left, W)) :=
  operatorSections W ⋙ (operatorsModulesEquiv hW).functor

/-- The functions act on the sections as on those of the underlying module. -/
def openSectionsUnderlyingIso :
    openSections hW ⋙ ModuleCat.restrictScalars (functionsHom k Γ(X.left, W)) ≅
      (isQuasicoherentDModule X).ι ⋙ forgetAction X ⋙ Scheme.Modules.openModuleSections W :=
  NatIso.ofComponents fun M =>
    (show ((openSections hW ⋙ ModuleCat.restrictScalars (functionsHom k Γ(X.left, W))).obj M) ≃ₗ[
        Γ(X.left, W)] (((isQuasicoherentDModule X).ι ⋙ forgetAction X ⋙
          Scheme.Modules.openModuleSections W).obj M) from
      AddEquiv.toLinearEquiv (AddEquiv.refl (M.obj.val.obj (op W))) fun r x =>
        (let x' : M.obj.val.obj (op W) := x
        congrArg (fun P : (differentialOperatorSheaf X).obj.obj (op W) => P • x')
          (sheafOperatorsEquiv_functionsHom hW r))).toModuleIso

instance : (operatorSections W : DModule X ⥤ _).Additive where
  map_add := rfl

instance : (openSections hW).Additive :=
  haveI : (operatorsModulesEquiv hW).functor.Additive :=
    Functor.additive_of_preserves_binary_products _
  inferInstanceAs ((operatorSections W ⋙ (operatorsModulesEquiv hW).functor).Additive)

include hW in
/-- Sections over an affine open are exact on quasi-coherent D-modules. -/
theorem exact_operatorSections {S : ShortComplex (DModule X)} (hS : S.Exact) :
    (S.map (operatorSections W)).Exact := by
  let T := (S.map (isQuasicoherentDModule X).ι).map (forgetAction X)
  have : T.X₁.IsQuasicoherent := S.X₁.property
  have : T.X₂.IsQuasicoherent := S.X₂.property
  have : T.X₃.IsQuasicoherent := S.X₃.property
  exact (ShortComplex.moduleCat_exact_iff _).2 fun x hx =>
    Scheme.Modules.exists_app_eq_of_exact_of_isAffineOpen hW (S := T)
      ((hS.map (isQuasicoherentDModule X).ι).map (forgetAction X)) x hx

include hW in
theorem preservesFiniteLimits_and_colimits_operatorSections :
    PreservesFiniteLimits (operatorSections W : DModule X ⥤ _) ∧
      PreservesFiniteColimits (operatorSections W : DModule X ⥤ _) :=
  ((Functor.exact_tfae (operatorSections W)).out 1 3).1 fun _ hS =>
    exact_operatorSections hW hS

instance preservesFiniteLimits_openSections : PreservesFiniteLimits (openSections hW) :=
  haveI := (preservesFiniteLimits_and_colimits_operatorSections (X := X) hW).1
  comp_preservesFiniteLimits (operatorSections W) (operatorsModulesEquiv hW).functor

instance preservesFiniteColimits_openSections : PreservesFiniteColimits (openSections hW) :=
  haveI := (preservesFiniteLimits_and_colimits_operatorSections (X := X) hW).2
  comp_preservesFiniteColimits (operatorSections W) (operatorsModulesEquiv hW).functor

include hW in
/-- A quasi-coherent D-module without sections over an affine open has none inside it. -/
theorem sections_eq_zero_of_le {M : DModule X} (h : IsZero ((openSections hW).obj M))
    {U : X.left.Opens} (hU : U ≤ W) (s : M.obj.val.obj (op U)) : s = 0 := by
  have := ModuleCat.subsingleton_of_isZero h
  have e : (𝟙 M.obj : M.obj ⟶ M.obj).over W = (0 : M.obj ⟶ M.obj).over W :=
    hom_over_ext hW M.property fun m => this.elim (α := (openSections hW).obj M) _ _
  exact congr(($e).val.app (op (Over.mk (homOfLE hU))) s)

end Functor

section Cover

variable {ι : Type*} {W : ι → X.left.Opens} (hW : ∀ i, IsAffineOpen (W i))
  (hcover : ∀ x : X.left, ∃ i, x ∈ W i)

include hcover in
/-- Sections over an affine cover detect zero quasi-coherent D-modules. -/
theorem isZero_of_openSections {M : DModule X}
    (h : ∀ i, IsZero ((openSections (hW i)).obj M)) : IsZero M :=
  IsZero.of_full_of_faithful_of_isZero (isQuasicoherentDModule X).ι _
    (isZero_of_sections_eq_zero fun x U hx => by
      obtain ⟨i, hi⟩ := hcover x
      exact ⟨U ⊓ W i, ⟨hx, hi⟩, inf_le_left,
        sections_eq_zero_of_le (hW i) (h i) inf_le_right⟩)

include hcover in
/-- A complex of quasi-coherent D-modules is acyclic if it is so on the sections over the members
of an affine cover. -/
theorem acyclic_of_openSections {K : CochainComplex (DModule X) ℤ}
    (h : ∀ i, (((openSections (hW i)).mapHomologicalComplex _).obj K).Acyclic) : K.Acyclic :=
  fun n => by
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  refine isZero_of_openSections hW hcover fun i => ?_
  exact ((h i n).isZero_homology).of_iso ((K.sc n).mapHomologyIso (openSections (hW i))).symm

end Cover

end SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals

end
