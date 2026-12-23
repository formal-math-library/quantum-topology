/-
The augmentation of the first three steps of the transform of a sheaf.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PullTensorExact
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PullTensorPairing
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PullbackSections
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.ExcessTensor
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.SingleExternal
import Canon.Lemmas.StatementNotions.KernelCalculus.Homology.AugmentationThreeSteps

/-!
# The augmentation of the first three steps of the transform of a sheaf

Pullback, total external product with a sheaf in degree zero and restriction to the diagonal map
to the pullback tensored with the sheaf, term by term.  At complexes bounded above of modules flat
on every open this is a quasi-isomorphism.  The composites are formed for abelian categories in
general, so that the kernel never compares the functors of complexes of sheaves.

## Main definitions and results

* `KernelCalculus.KhovanovStudies.KernelCut.totalModuleIso`
* `KernelCalculus.KhovanovStudies.KernelCut.quasiIso_pullTensorAugment`
-/

open CategoryTheory Category Limits ComplexShape HomologicalComplex₂

open CategoryTheory.Linear CategoryTheory.Linear.RightModule TensorProduct

noncomputable section

namespace KernelCalculus.KhovanovStudies.KernelCut

section Generic

section Rows

variable {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D] [Preadditive C₁]
  [Preadditive C₂] [Preadditive D] (F : C₁ ⥤ C₂ ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]

/-- The values of a bifunctor at the terms of a complex, as a functor to complexes. -/
def rowFunctor (L : CochainComplex C₂ ℤ) : C₁ ⥤ CochainComplex D ℤ where
  obj M := ((F.obj M).mapHomologicalComplex (up ℤ)).obj L
  map f := (NatTrans.mapHomologicalComplex (F.map f) (up ℤ)).app L
  map_id M := HomologicalComplex.hom_ext _ _ fun q => by simp
  map_comp f g := HomologicalComplex.hom_ext _ _ fun q => by simp

instance (L : CochainComplex C₂ ℤ) : (rowFunctor F L).Additive where
  map_add {_ _ f g} := HomologicalComplex.hom_ext _ _ fun q =>
    (NatTrans.congr_app (F.map_add (f := f) (g := g)) (L.X q)).trans rfl

variable [HasZeroObject C₂] [HasZeroObject D]

/-- The row of an object in degree zero is the value of the bifunctor in degree zero. -/
def rowSingleIso (P : C₂) :
    rowFunctor F ((HomologicalComplex.single C₂ (up ℤ) 0).obj P) ≅
      F.flip.obj P ⋙ HomologicalComplex.single D (up ℤ) 0 :=
  NatIso.ofComponents
    (fun M => (HomologicalComplex.singleMapHomologicalComplex (F.obj M) (up ℤ) 0).app P)
    fun f => HomologicalComplex.to_single_hom_ext (by
      simp [rowFunctor, HomologicalComplex.single_map_f_self,
        HomologicalComplex.singleMapHomologicalComplex_hom_app_self]
      erw [Category.assoc, Iso.inv_hom_id_assoc]
      exact ((F.map f).naturality_assoc _ _).symm)

variable [∀ K : HomologicalComplex₂ D (up ℤ) (up ℤ), K.HasTotal (up ℤ)]

/-- The total complex with an object in degree zero is the functor of the first variable applied
term by term. -/
def totalModuleIso (P : C₂) [(F.flip.obj P).Additive] :
    (F.mapBifunctorHomologicalComplex (up ℤ) (up ℤ) ⋙ (Functor.whiskeringRight _ _ _).obj
        (HomologicalComplex₂.totalFunctor D (up ℤ) (up ℤ) (up ℤ))).flip.obj
          ((HomologicalComplex.single C₂ (up ℤ) 0).obj P) ≅
      (F.flip.obj P).mapHomologicalComplex (up ℤ) :=
  (NatIso.ofComponents (fun _ => Iso.refl _)
      fun _ => (Category.comp_id _).trans (Category.id_comp _).symm :
    _ ≅ totalisation (rowFunctor F ((HomologicalComplex.single C₂ (up ℤ) 0).obj P))) ≪≫
    totalisationIso (rowSingleIso F P) ≪≫ totalisationSingleIso _

end Rows

universe v u v' u'

variable {A : Type u'} [Category.{v'} A] [Abelian A] {B : Type*} [Category* B] [Abelian B]
  {C : Type*} [Category* C] [Abelian C]
  [∀ K : HomologicalComplex₂ B (up ℤ) (up ℤ), K.HasTotal (up ℤ)] {R : Type u} [Ring R]
  [∀ L : HomologicalComplex₂ (ModuleCat.{v} R) (up ℤ) (up ℤ), L.HasTotal (up ℤ)] {σ : Type*}
  {G : σ → B ⥤ ModuleCat.{v} R} [∀ i, (G i).Additive] [∀ i, PreservesFiniteLimits (G i)]
  [∀ i, PreservesFiniteColimits (G i)]
  [∀ (i : σ) (J : Type), PreservesColimitsOfShape (Discrete J) (G i)]
  {Φ₁ : A ⥤ CochainComplex B ℤ} [Φ₁.Additive] {F₁ : A ⥤ B} [F₁.Additive]
  (τ₁ : Φ₁ ⟶ F₁ ⋙ HomologicalComplex.single B (up ℤ) 0) {V : B ⥤ C} [V.Additive]
  {M₂ : CochainComplex B ℤ ⥤ CochainComplex C ℤ} (γ : M₂ ≅ V.mapHomologicalComplex (up ℤ))
  {Φ₂ : C ⥤ CochainComplex B ℤ} [Φ₂.Additive] {F₂ : C ⥤ B} [F₂.Additive]
  (τ₂ : Φ₂ ⟶ F₂ ⋙ HomologicalComplex.single B (up ℤ) 0) {W : A ⥤ B} [W.Additive]
  (e : F₁ ⋙ V ⋙ F₂ ≅ W)

/-- An augmentation of three steps is a quasi-isomorphism at a complex bounded above at whose
terms both augmentations are. -/
theorem quasiIso_augmentThreeSteps_app [PreservesFiniteLimits V] [PreservesFiniteColimits V]
    [CochainComplex.MapsQuasiIsos (totalisation Φ₂)] (hG : JointlyReflectIsomorphisms G)
    (N : CochainComplex A ℤ) (b : ℤ) (hN : ∀ p, b < p → IsZero (N.X p))
    (h₁ : ∀ p, p ≤ b → QuasiIso (τ₁.app (N.X p)))
    (h₂ : ∀ p, QuasiIso (τ₂.app (V.obj (F₁.obj (N.X p))))) :
    QuasiIso ((FloerLinks.augmentThreeSteps τ₁ γ τ₂ e).app N) := by
  have := FloerLinks.quasiIso_augmentTwice_app τ₁ V τ₂ hG N b hN h₁ h₂
  unfold FloerLinks.augmentThreeSteps
  simp only [NatTrans.comp_app]
  infer_instance

end Generic

open _root_.KernelCalculus.AlgebraicGeometry _root_.AlgebraicGeometry
  _root_.KernelCalculus.AlgebraicGeometry.GradedRingDiagram
  _root_.AlgebraicGeometry.GradedRingDiagram

variable {P' Q' : Type} [Preorder P'] [Preorder Q'] {Z : GradedRingDiagram P'}
  {X : GradedRingDiagram Q'}

variable (φ : Map Z X) (P : Z.Modules)

/-- The pullback of a module flat on every open is flat on every open. -/
theorem isOpenwiseFlat_pull {M : X.Modules} (hM : IsOpenwiseFlat M) :
    IsOpenwiseFlat (pullModule φ M) := fun U => by
  obtain ⟨e⟩ := nonempty_tot_tensorWith_iso φ
    (fun _ hi => exactAt_bar_of_flat φ (fun V => hM (φ.base V)) hi) U
  let := (φ.app U).toRingHom.toAlgebra
  have := hM (φ.base U)
  have h : Module.Flat (Z.ring U) (Z.ring U ⊗[X.ring (φ.base U)] Tot M (φ.base U)) :=
    @Module.Flat.baseChange (X.ring (φ.base U)) (Z.ring U) (Tot M (φ.base U)) _ _ _ _ _ (hM _)
  have : Module.Flat (Z.ring U)
      ((ModuleCat.extendScalars (φ.app U).toRingHom).obj ((totFunctor (φ.base U)).obj M)) := h
  exact Module.Flat.of_linearEquiv e.toLinearEquiv

/-- **The augmentation to the pullback tensored with `P` is a quasi-isomorphism at complexes
bounded above of modules flat on every open.** -/
theorem quasiIso_pullTensorAugment (N : CochainComplex X.Modules ℤ) (b : ℤ)
    (hN : ∀ p, b < p → IsZero (N.X p)) (hflat : ∀ p, IsOpenwiseFlat (N.X p)) :
    QuasiIso ((FloerLinks.augmentThreeSteps (barToTensor φ.bimodule)
      (totalModuleIso (externalProduct Z Z) P)
      (barToTensor (Map.diagonal Z).bimodule) (φ.diagonalPullTensorIso P)).app N) :=
  quasiIso_augmentThreeSteps_app (barToTensor φ.bimodule) (totalModuleIso (externalProduct Z Z) P)
    (barToTensor (Map.diagonal Z).bimodule) (φ.diagonalPullTensorIso P)
    (RightModule.jointlyReflectIsomorphisms_valueAt (k := ℂ) (D := Z.Site)) N b hN
    (fun p _ => quasiIso_barToTensor_of_exactAt φ.bimodule fun _ hi =>
      exactAt_bar_of_flat φ (fun U => hflat p (φ.base U)) hi)
    (fun p => quasiIso_barToTensor_of_exactAt _ fun _ hi =>
      DerivedTensorOpen.exactAt_bar_diagonal_of_flat (pullModule φ (N.X p)) P
        (isOpenwiseFlat_pull φ (hflat p)) hi)

end KernelCalculus.KhovanovStudies.KernelCut

end
