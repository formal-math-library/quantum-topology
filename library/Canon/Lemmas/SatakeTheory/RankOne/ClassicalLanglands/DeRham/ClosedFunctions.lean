import Canon.ClassicalLanglands.DModule.Linear
import Canon.Lemmas.CategoryTheory.ExtResolutionHomology
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.DModule.DirectImageHolonomic
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.DeRham.FormsComplex
import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape

/-!
# Maps out of the structure sheaf are closed forms of degree zero

A map `O_X → M` of D-modules is determined by the image of `1`, a horizontal global section, and
every horizontal section comes from one, so the maps are the closed global forms of degree zero,
linearly over the constants and naturally in `M`.

## Main results

* `ClassicalLanglands.homToForms`: the natural map to the forms of degree zero.
* `ClassicalLanglands.homComplexToClosedForms`: for an injective resolution, an isomorphism onto
  the complex of closed forms of degree zero.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe v u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace DerivedGeometry
  SatakeTheory.RankOne.DerivedGeometry

namespace SatakeTheory.RankOne.CochainComplex

variable {R : Type*} [CommRing R] {A B D : CochainComplex (ModuleCat.{v} R) ℕ} (a : A ⟶ B)
  (b : B ⟶ D)

/-- A map of complexes which is in every degree the kernel of another one is its kernel. -/
theorem isIso_kernelLift (h : a ≫ b = 0) (ha : ∀ n, Function.Injective (a.f n))
    (hb : ∀ n z, b.f n z = 0 → ∃ x, a.f n x = z) : IsIso (kernel.lift b a h) := by
  have hcomp (n : ℕ) (x : A.X n) : (kernel.ι b).f n ((kernel.lift b a h).f n x) = a.f n x :=
    ConcreteCategory.congr_hom (HomologicalComplex.congr_hom (kernel.lift_ι b a h) n) x
  have : ∀ n, IsIso ((kernel.lift b a h).f n) := fun n => by
    rw [ConcreteCategory.isIso_iff_bijective]
    refine ⟨fun x y e => ha n ((hcomp n x).symm.trans ((congrArg _ e).trans (hcomp n y))),
      fun z => ?_⟩
    obtain ⟨x, hx⟩ := hb n ((kernel.ι b).f n z) (ConcreteCategory.congr_hom
      (HomologicalComplex.congr_hom (kernel.condition b) n) z)
    exact ⟨x, (ModuleCat.mono_iff_injective ((kernel.ι b).f n)).1 inferInstance
      ((hcomp n x).trans hx)⟩
  exact HomologicalComplex.Hom.isIso_of_components _

end SatakeTheory.RankOne.CochainComplex

namespace SatakeTheory.RankOne.ClassicalLanglands

open SatakeTheory.RankOne _root_.ClassicalLanglands

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  {M N : SheafOfModules.{u} (differentialOperatorSheaf X)}

attribute [local instance] sectionsAlgebra

/-- The image of `1` under a map out of `O_X`. -/
abbrev oneValue (f : structureModule X ⟶ M) : Γ((forgetAction X).obj M, ⊤) :=
  f.val.app (op ⊤) (1 : Γ(X.left, ⊤))

/-- The form of degree zero of a map out of `O_X`. -/
def homForm (f : structureModule X ⟶ M) : RelativeForm (𝟙 X) ((forgetAction X).obj M) 0 ⊤ :=
  RelativeForm.constForm (oneValue f)

theorem eval_homForm (f : structureModule X ⟶ M) (D : FormDomain (𝟙 X) ⊤)
    (v : Fin 0 → vectorFields X D.base) :
    (homForm f).eval D v = restrictModuleSection ((forgetAction X).obj M) D.le (oneValue f) :=
  rfl

theorem chartEval_homForm (f : structureModule X ⟶ M) :
    (homForm f).chartEval ![] = oneValue f :=
  (eval_homForm f (selfDomain ⊤) ![]).trans
    (Scheme.Modules.res_self (M := (forgetAction X).obj M) (U := ⊤) (oneValue f))

/-- A function pulled back from the base acts on maps as the constant. -/
theorem oneValue_smul (r : k) (f : structureModule X ⟶ M) :
    oneValue (r • f) = (Scheme.Modules.baseToSections (A := CommRingCat.of k) (structureMap X) ⊤ r)
      •
      oneValue f := by
  refine (constantSmul_app r f (op ⊤) _).trans ?_
  change constantOperator X (op ⊤) r • (f.val.app (op ⊤) (1 : Γ(X.left, ⊤)) : M.val.obj (op ⊤)) =
    (mulOn X ⊤ _ : (differentialOperatorSheaf X).obj.obj (op ⊤)) •
      (f.val.app (op ⊤) (1 : Γ(X.left, ⊤)) : M.val.obj (op ⊤))
  congr 1
  exact (mulOn_algebraMap (X := X) ⊤ r).symm

private theorem toGlobalForms_smul (r : k) (f : structureModule X ⟶ M) :
    toGlobalForms (homForm (r • f)) = r • toGlobalForms (homForm f) := by
  refine Eq.trans ?_ (Scheme.Modules.sectionsFunctorEquiv_smul (A := CommRingCat.of k)
    (structureMap X) _ r (toGlobalForms (homForm f))).symm
  refine RelativeForm.ext fun D v => ?_
  exact (congrArg (restrictModuleSection ((forgetAction X).obj M) D.le) (oneValue_smul r f)).trans
    (Scheme.Modules.map_smul _ (homOfLE D.le) _ _)

variable (X) in
/-- Maps out of `O_X` to forms of degree zero, naturally in the target. -/
def homToForms : (linearCoyoneda k (SheafOfModules.{u} (differentialOperatorSheaf X))).obj
    (op (structureModule X)) ⟶ globalForms X 0 where
  app M := ModuleCat.ofHom (R := k) (X := structureModule X ⟶ M) (Y := (globalForms X 0).obj M)
    { toFun f := toGlobalForms (homForm f)
      map_add' f g := RelativeForm.ext fun D v => map_add
        (restrictModuleSection ((forgetAction X).obj M) D.le) (oneValue f) (oneValue g)
      map_smul' r f := toGlobalForms_smul r f }
  naturality M N g := ModuleCat.hom_ext (LinearMap.ext fun f => RelativeForm.ext fun D v =>
    (PresheafOfModules.naturality_apply g.val (homOfLE D.le).op (oneValue f)).symm)

variable [CharZero k] [Smooth X.hom]

omit [CharZero k] [Smooth X.hom] in
/-- These forms are closed. -/
theorem dForm_homForm (f : structureModule X ⟶ M) : dForm M 0 ⊤ (homForm f) = 0 :=
  (dForm_zero_eq_zero_iff _).2 fun U hU θ => by
    rw [chartEval_homForm]
    exact isHorizontalSection_app_one f U θ

omit [CharZero k] [Smooth X.hom] in
/-- A map out of `O_X` is determined by its form. -/
theorem injective_homForm : Function.Injective (homForm (M := M)) := fun f g h => by
  have e : oneValue f = oneValue g :=
    (chartEval_homForm f).symm.trans ((congrArg (fun η => η.chartEval ![]) h).trans
      (chartEval_homForm g))
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U => ?_)
  refine ModuleCat.hom_ext (LinearMap.ext fun (a : Γ(X.left, U.unop)) => ?_)
  have hf (f : structureModule X ⟶ M) : f.val.app U a =
      mulOn X U.unop a • restrictModule X M (le_top : U.unop ≤ ⊤) (oneValue f) := by
    refine Eq.trans ?_ (congrArg (mulOn X U.unop a • ·) (PresheafOfModules.naturality_apply f.val
      (homOfLE (le_top : U.unop ≤ ⊤)).op (1 : Γ(X.left, ⊤))))
    refine Eq.trans ?_ ((f.val.app U).hom.map_smul (mulOn X U.unop a) _)
    refine congrArg (f.val.app U) ?_
    change a = restrictSections X le_rfl a * restrictSections X le_top 1
    rw [map_one, mul_one, restrictSections_self]
  exact ((hf f).trans (congrArg (fun s => mulOn X U.unop a •
    restrictModule X M (le_top : U.unop ≤ ⊤) s) e)).trans (hf g).symm

/-- The image of `1` under the map of a horizontal section is the section. -/
theorem oneValue_horizontalHom {n : sectionsModule X M ⊤} (hn : IsHorizontalSection M n) :
    oneValue (horizontalHom hn) = n :=
  (congrArg (fun P : (differentialOperatorSheaf X).obj.obj (op ⊤) =>
    P • restrictModule X M (le_top : (⊤ : X.left.Opens) ≤ ⊤) n) (map_one
      ((structureToDifferentialOperatorSheaf X).hom.app (op ⊤)).hom)).trans
      ((one_smul ((differentialOperatorSheaf X).obj.obj (op ⊤)) (_ : M.val.obj (op ⊤))).trans
        (Scheme.Modules.res_self (M := (forgetAction X).obj M) _))

/-- A closed form of degree zero comes from a map out of `O_X`. -/
theorem exists_homForm_eq (η : RelativeForm (𝟙 X) ((forgetAction X).obj M) 0 ⊤)
    (hη : dForm M 0 ⊤ η = 0) : ∃ f : structureModule X ⟶ M, homForm f = η := by
  have hn : IsHorizontalSection M (η.chartEval ![]) := fun U θ =>
    (dForm_zero_eq_zero_iff η).1 hη U le_top θ
  refine ⟨horizontalHom hn, RelativeForm.ext fun D v => ?_⟩
  exact (eval_homForm _ D v).trans ((congrArg (restrictModuleSection ((forgetAction X).obj M) D.le)
    (oneValue_horizontalHom hn)).trans (RelativeForm.eval_zero_eq η D v).symm)

variable (I : InjectiveResolution (structureModule X))

/-- The maps out of `O_X` into a resolution, as forms of degree zero. -/
def homComplexToForms : I.homComplex k (structureModule X) ⟶ formsComplex I 0 :=
  NatTrans.app (G := (globalForms X 0).mapHomologicalComplex
      (@ComplexShape.up ℕ instAddNat SatakeTheory.RankOne.naturalCancel _))
    (NatTrans.mapHomologicalComplex (homToForms X) _)
      (@InjectiveResolution.cocomplex _ _ hasZeroObject_differentialModules _ _ I)

omit [CharZero k] [Smooth X.hom] in
theorem homComplexToForms_comp : homComplexToForms I ≫ formsComplexD I 0 = 0 :=
  HomologicalComplex.hom_ext _ _ fun _ => ModuleCat.hom_ext (LinearMap.ext fun f =>
    dForm_homForm f)

/-- The maps out of `O_X` into a resolution, as closed forms of degree zero. -/
def homComplexToClosedForms : I.homComplex k (structureModule X) ⟶ closedFormsComplex I 0 :=
  kernel.lift (formsComplexD I 0) (homComplexToForms I) (homComplexToForms_comp I)

/-- The maps out of `O_X` into a resolution are the closed forms of degree zero. -/
instance isIso_homComplexToClosedForms : IsIso (homComplexToClosedForms I) :=
  CochainComplex.isIso_kernelLift (homComplexToForms I) (formsComplexD I 0)
    (homComplexToForms_comp I) (fun _ => injective_homForm) (fun _ z hz => exists_homForm_eq z hz)

end SatakeTheory.RankOne.ClassicalLanglands

end
