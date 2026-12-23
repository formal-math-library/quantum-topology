import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.DeRham.ClosedForms

/-!
# Global forms with values in D-modules

The global forms of degree `j` with values in a left `D_X`-module are a functor to modules over
the base field, and the de Rham differential is a natural transformation between them. For an
injective module the closed forms of positive degree are the exact ones.

## Main results

* `ClassicalLanglands.globalForms`, `ClassicalLanglands.globalFormsD`
* `ClassicalLanglands.exists_globalFormsD_eq`: exactness for injective modules.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace DerivedGeometry

namespace SatakeTheory.RankOne.ClassicalLanglands

open _root_.ClassicalLanglands

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

attribute [local instance] sectionsAlgebra

/-- The structure map of `X`, with its target written as a spectrum. -/
abbrev structureMap : X.left ⟶ Spec (CommRingCat.of k) := X.hom

/-- The global forms of degree `j` with values in a left `D_X`-module. -/
def globalForms (j : ℕ) :
    SheafOfModules.{u} (differentialOperatorSheaf X) ⥤ ModuleCat.{u} (CommRingCat.of k) :=
  forgetAction X ⋙ relativeForms (𝟙 X) j ⋙ Scheme.Modules.sectionsFunctor (A := CommRingCat.of k)
    (structureMap X)

instance (j : ℕ) : (globalForms X j).Additive := by
  have := Scheme.Modules.sectionsFunctor_additive (A := CommRingCat.of k) (structureMap X)
  unfold globalForms
  infer_instance

variable {X}

/-- A constant is pulled back from the base. -/
theorem isPulledBack_constant (r : CommRingCat.of k) :
    IsPulledBack (Over.homMk X.hom : X ⟶ Over.mk (𝟙 (Spec (CommRingCat.of k)))).left
      (((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ X.hom.appTop) r) := fun z _ => by
  refine ⟨⊤, ⊤, le_rfl, fun _ _ => trivial, trivial, (Scheme.ΓSpecIso (CommRingCat.of k)).inv r, ?_⟩
  change X.left.presheaf.map (homOfLE le_rfl).op _ = (X.hom.appLE ⊤ ⊤ _).hom _
  rw [show X.left.presheaf.map (homOfLE (le_rfl : (⊤ : X.left.Opens) ≤ ⊤)).op = 𝟙 _ from
    X.left.presheaf.map_id _]
  simp [Scheme.Hom.appLE, Scheme.Hom.appTop]
  erw [X.left.presheaf.map_id]
  rfl

/-- A global form as an element of the global forms. -/
abbrev toGlobalForms {M : SheafOfModules.{u} (differentialOperatorSheaf X)} {j : ℕ}
    (η : RelativeForm (𝟙 X) ((forgetAction X).obj M) j ⊤) : (globalForms X j).obj M :=
  η

/-- An element of the global forms as a form. -/
abbrev ofGlobalForms {M : SheafOfModules.{u} (differentialOperatorSheaf X)} {j : ℕ}
    (η : (globalForms X j).obj M) : RelativeForm (𝟙 X) ((forgetAction X).obj M) j ⊤ :=
  η

variable (X) in
/-- The differential on global forms, on one module. -/
def globalDiff (M : SheafOfModules.{u} (differentialOperatorSheaf X)) (j : ℕ) :
    (globalForms X j).obj M →ₗ[CommRingCat.of k] (globalForms X (j + 1)).obj M where
  toFun η := toGlobalForms (dForm M j ⊤ (ofGlobalForms η))
  map_add' η η' := map_add (dForm M j ⊤) (ofGlobalForms η) (ofGlobalForms η')
  map_smul' r η := (tautologicalConnection M).formDiff_smul j (isPulledBack_constant r)
    (ofGlobalForms η)

variable (X) in
/-- The differential on global forms. -/
def globalFormsD (j : ℕ) : globalForms X j ⟶ globalForms X (j + 1) where
  app M := ModuleCat.ofHom (R := CommRingCat.of k) (X := (globalForms X j).obj M)
    (Y := (globalForms X (j + 1)).obj M) (globalDiff X M j)
  naturality M N f := ModuleCat.hom_ext (LinearMap.ext fun η => RelativeForm.ext fun D v =>
    ((tautologicalConnection M).formDiffAt_map (tautologicalConnection N) j D D
      (PullSections.map ((forgetAction X).map f) D.le_preimage).toAddMonoidHom id (fun _ _ => rfl)
      (fun x s => tautologicalConnection_map f D.le_preimage x s) ((ofGlobalForms η).eval D)
      ((RelativeForm.mapValues ((forgetAction X).map f) (ofGlobalForms η)).eval D)
      (fun _ => rfl) v).symm)

/-- The differential squares to zero. -/
theorem globalFormsD_comp (j : ℕ) : globalFormsD X j ≫ globalFormsD X (j + 1) = 0 :=
  NatTrans.ext (funext fun M => ModuleCat.hom_ext (LinearMap.ext fun η =>
    (tautologicalConnection M).formDiff_formDiff j (ofGlobalForms η)))

variable [CharZero k] [Smooth X.hom]

/-- Closed global forms of positive degree with values in an injective D-module are exact. -/
theorem exists_globalFormsD_eq (I : SheafOfModules.{u} (differentialOperatorSheaf X)) [Injective I]
    (j : ℕ) (η : (globalForms X (j + 1)).obj I) (hη : (globalFormsD X (j + 1)).app I η = 0) :
    ∃ ξ, (globalFormsD X j).app I ξ = η :=
  exists_formDiff_eq_of_injective I (ofGlobalForms η) hη

end SatakeTheory.RankOne.ClassicalLanglands

end
