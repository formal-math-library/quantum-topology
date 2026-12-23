/-
The idempotents of free modules as right modules, and their half-braidings.
-/
import Canon.Lemmas.DrinfeldCenter.Transport
import Canon.Lemmas.Links5.Proofs.LocalBoson.SplitExtension
import Canon.Lemmas.Links5.Proofs.LocalModules.RightCentre
import Canon.Lemmas.TensorCat.LocalBridge.EssSurj
import Canon.Lemmas.TensorCat.RightModule.LocalCentre

/-!
# The local modules of the proofs in the published centre

Let `A` be a commutative algebra of a braided monoidal category `C`.  In the proofs a module is an
idempotent of a free module, and a local module one that absorbs the double braiding with `A`.  The
image of such an idempotent is a right module, and this is a monoidal functor, an equivalence when
`A` is separable.  It carries the local modules of the proofs, in the Drinfeld centre by
`Canon.LocalModules.centre`, to the published objects of the centre of the category of right
modules, for the reverse braiding of `C`.

## Main definitions

* `Links5.completionRight A`: the functor from the idempotents of free modules to right modules.
* `Links5.completionEquivalence hA`: the equivalence, for a separable algebra.
* `Links5.localImage P`: the local module of an idempotent.
* `Links5.centreIso hA P`: the two objects of the centre agree.
-/

universe v u

open CategoryTheory CategoryTheory.Idempotents MonoidalCategory MonObj Limits BraidedCategory

namespace Links5

open Canon Canon.CentralAlgebra TensorCat TensorCat.CenterTransport

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {A : C} [MonObj A] [IsCommMonObj A]

/-- A right module that is a retract of a free module is local when the idempotent absorbs the
double braiding of the generator with the algebra. -/
theorem isLocal_of_split {M : RightMod A} (V : C) {ι : M.X ⟶ V ⊗ A} {π : V ⊗ A ⟶ M.X}
    (hιπ : ι ≫ π = 𝟙 M.X) (hι : M.act ≫ ι = ι ▷ A ≫ FreeMod.act A V)
    (hmod : FreeMod.act A V ≫ π ≫ ι = (π ≫ ι) ▷ A ≫ FreeMod.act A V)
    (hloc : (β_ A V).inv ≫ (β_ V A).inv ≫ π ≫ ι = π ≫ ι) : RightMod.isLocal A M := by
  have h1 : (β_ V A).hom ≫ (β_ A V).hom ≫ π ≫ ι = π ≫ ι := by
    rw [← Iso.eq_inv_comp, ← Iso.eq_inv_comp]
    exact hloc.symm
  have h2 : M.act = ι ▷ A ≫ FreeMod.act A V ≫ π := by
    rw [← reassoc_of% hι, hιπ, Category.comp_id]
  change (β_ M.X A).hom ≫ (β_ A M.X).hom ≫ M.act = M.act
  rw [h2]
  exact (LocalMod.ofFreeSplit V ι π hιπ hmod h1).act_local

/-- The image of an idempotent of a free module that absorbs the double braiding with the algebra is
a local module. -/
theorem isLocal_of_absorbsMonodromy {M : RightMod A}
    {X : FreeModule (centralOf (RevBraided.of A))} {f : X ⟶ X} (hf : FreeModule.AbsorbsMonodromy f)
    {i : M ⟶ (freeRight A).obj X} {p : (freeRight A).obj X ⟶ M} (hip : i ≫ p = 𝟙 M)
    (hpi : p ≫ i = (freeRight A).map f) : RightMod.isLocal A M :=
  let V : C := X.of
  have h : p.1 ≫ i.1 = f.map := congrArg Subtype.val hpi
  isLocal_of_split V (congrArg Subtype.val hip) i.2 (p ≫ i).2
    ((congrArg (fun t => (β_ A V).inv ≫ (β_ V A).inv ≫ t) h).trans
      ((Category.assoc _ _ _).symm.trans (hf.trans h.symm)))

variable [HasCoequalizers C]

omit [BraidedCategory C] [IsCommMonObj A] in
/-- Idempotents split among the right modules, as coequalizers split them. -/
instance : IsIdempotentComplete (RightMod A) :=
  have : IsIdempotentComplete C := isIdempotentComplete_iff_opposite.1
    ((isIdempotentComplete_iff_hasEqualizer_of_id_and_idempotent Cᵒᵖ).2 fun _ _ _ => inferInstance)
  RightMod.isIdempotentComplete

variable (A) in
omit [IsCommMonObj A] in
/-- The images of the idempotents of free modules, for the reverse braiding, as right modules. -/
noncomputable abbrev completionRight :
    ModuleCompletion (centralOf (RevBraided.of A)) ⥤ RightMod A :=
  (functorExtension _ _).obj (freeRight A)

/-- The image of an idempotent that absorbs the double braiding, as a local module. -/
noncomputable def localImage (P : LocalModules (RevBraided.of A)) : LocalMod A :=
  LocalMod.ofRightMod ((completionRight A).obj P.obj)
    (isLocal_of_absorbsMonodromy P.property (imageIncl_imageProj (freeRight A) P.obj)
      (imageProj_imageIncl (freeRight A) P.obj))

omit [IsCommMonObj A] in
/-- Over a separable algebra every right module is the image of an idempotent of a free module. -/
theorem completionRight_isEquivalence (hA : IsSeparableAlgebra A) :
    (completionRight A).IsEquivalence :=
  functorExtension_obj_isEquivalence (freeRight A) fun M => by
    obtain ⟨i, p, h⟩ := RightMod.exists_retract_free hA M
    exact ⟨⟨M.X⟩, i, p, h⟩

omit [IsCommMonObj A] in
/-- The idempotents of free modules and the right modules over a separable algebra. -/
noncomputable def completionEquivalence (hA : IsSeparableAlgebra A) :
    ModuleCompletion (centralOf (RevBraided.of A)) ≌ RightMod A :=
  have := completionRight_isEquivalence hA
  (completionRight A).asEquivalence

variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

noncomputable instance : (completionRight A).Monoidal :=
  functorExtensionMonoidal (freeRight A)

noncomputable instance (hA : IsSeparableAlgebra A) : (completionEquivalence hA).functor.Monoidal :=
  inferInstanceAs (completionRight A).Monoidal

/-- The half-braiding of a local module of the proofs goes to the published one. -/
theorem halfBraiding_localImage (P : LocalModules (RevBraided.of A))
    (U : ModuleCompletion (centralOf (RevBraided.of A))) :
    (((Published5.RightMod.localCentre A).obj (localImage P)).2.β ((completionRight A).obj U)).hom =
      Functor.LaxMonoidal.μ (completionRight A) P.obj U ≫
        (completionRight A).map ((LocalModules.centre P).2.β U).hom ≫
          Functor.OplaxMonoidal.δ (completionRight A) U P.obj := by
  exact eq_map_of_imageProj_comp (freeRight A) ((LocalModules.centre P).2.β U).hom
    (crossing_eq_centre_β P U (imageProj_imageIncl (freeRight A) P.obj)
      (imageProj_imageIncl (freeRight A) U) (Published5.RightMod.tensorπ_halfBraidingIso
        (M := (LocalMod.toRightMod A).obj (localImage P)) (localImage P).act_local _))

/-- The identity of the image of a local module commutes with the half-braidings. -/
theorem id_comm_localImage (hA : IsSeparableAlgebra A) (P : LocalModules (RevBraided.of A))
    (V : RightMod A) :
    𝟙 ((completionRight A).obj P.obj) ▷ V ≫
        (((Published5.RightMod.localCentre A).obj (localImage P)).2.β V).hom =
      (((centerFunctor (completionEquivalence hA)).obj (LocalModules.centre P)).2.β V).hom ≫
        V ◁ 𝟙 ((completionRight A).obj P.obj) :=
  comm_of_functor_obj (completionEquivalence hA)
    ((centerFunctor (completionEquivalence hA)).obj (LocalModules.centre P)).2
    ((Published5.RightMod.localCentre A).obj (localImage P)).2 (𝟙 ((completionRight A).obj P.obj))
    (fun U => (congrArg (· ≫ _) (id_whiskerRight _ _)).trans ((Category.id_comp _).trans
      ((halfBraiding_localImage P U).trans
        ((pushIso_functor_obj (completionEquivalence hA) (LocalModules.centre P).2 U).symm.trans
          ((congrArg (_ ≫ ·) (MonoidalCategory.whiskerLeft_id _ _)).trans
            (Category.comp_id _)).symm)))) V

/-- **The local modules of the proofs in the published centre.**  The equivalence between the two
categories of modules carries a local module of the proofs, in the Drinfeld centre, to the published
object of the centre. -/
noncomputable def centreIso (hA : IsSeparableAlgebra A) (P : LocalModules (RevBraided.of A)) :
    (centerFunctor (completionEquivalence hA)).obj (LocalModules.centre P) ≅
      (Published5.RightMod.localCentre A).obj (localImage P) :=
  @Center.isoMk _ _ _ _ _ ⟨𝟙 ((completionRight A).obj P.obj), id_comm_localImage hA P⟩ (IsIso.id _)

end Links5
