/-
Fourier–Mukai transforms between points.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.Convolution
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ExternalLine
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PushforwardPoint
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.PointLike
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.SingleExternal

/-!
# Fourier–Mukai transforms between points

On a diagram that is a point every pullback is a restriction, so the transform of the line of
weight `j` in degree `i` is the twist `{j}` followed by the shift `[-i]`, and that of any bounded
coherent kernel is the sum of these over a basis of its bigraded cohomology: the tensor product
with the cohomology of the kernel.
-/

open CategoryTheory KernelCalculus.CategoryTheory CategoryTheory.Linear Limits

noncomputable section

namespace KernelCalculus.AlgebraicGeometry.GradedRingDiagram

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.GradedRingDiagram

open KernelCalculus

variable {P Q : Type} [Preorder P] [Preorder Q] {W : GradedRingDiagram P}
  {V : GradedRingDiagram Q}

/-- Morphisms of points identify the functions. -/
theorem bijective_app_pointLike [hW : IsPointLike W] [hV : IsPointLike V] (φ : Map W V) (U : P) :
    Function.Bijective (φ.app U) := by
  refine (Function.Bijective.of_comp_iff (φ.app U) (hV.bijective_algebraMap (φ.base U))).1 ?_
  rw [show ⇑(φ.app U) ∘ ⇑(algebraMap ℂ (V.ring (φ.base U))) = ⇑(algebraMap ℂ (W.ring U)) from
    funext fun r => (φ.app U).commutes r]
  exact hW.bijective_algebraMap U

section Line

variable [Nonempty P] [IsPointLike W] (j : ℤ)

/-- The generator of the line. -/
def lineGenerator (U : P) : (pointLikeLine W j).obj.obj (⟨U, j⟩ : W.Site) :=
  (GradedObject.singleObjApplyIso j (ModuleCat.of ℂ ℂ)).inv (1 : ℂ)

theorem bijective_lineGenerator (U : P) :
    Function.Bijective fun c : ℂ => c • lineGenerator (W := W) j U := by
  have h : (fun c : ℂ => c • lineGenerator (W := W) j U) =
      fun c => (GradedObject.singleObjApplyIso j (ModuleCat.of ℂ ℂ)).inv c :=
    funext fun c => ((map_smul (GradedObject.singleObjApplyIso j (ModuleCat.of ℂ ℂ)).inv.hom c
      (1 : ℂ)).symm.trans (congrArg _ (mul_one c)))
  rw [h]
  exact (GradedObject.singleObjApplyIso j (ModuleCat.of ℂ ℂ)).toLinearEquiv.symm.bijective

theorem subsingleton_pointLikeLine (U : P) {j' : ℤ} (h : j' ≠ j) :
    Subsingleton ((pointLikeLine W j).obj.obj (⟨U, j'⟩ : W.Site)) :=
  ModuleCat.subsingleton_of_isZero (GradedVectorPoint.isZero_line_apply ℂ h)

end Line

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Unique ι]
  (X : GradedRingDiagram {s : Finset ι // s.Nonempty}) [IsPointLike X]

instance : Nonempty {s : Finset ι // s.Nonempty} := ⟨chartPos {default}⟩

/-- Restriction to the square, external product with a sheaf, restriction to the diagonal and to
the second factor, as one functor of modules. -/
@[reducible] def kernelFunctor (N : (X.prod X).Modules) : X.Modules ⥤ X.Modules :=
  RightModule.restrict (k := ℂ)
      ((Map.fst X X).siteFunctor (bijective_app_pointLike (Map.fst X X))) ⋙
    (externalProduct (X.prod X) (X.prod X)).flip.obj N ⋙
      RightModule.restrict (k := ℂ)
          ((Map.diagonal (X.prod X)).siteFunctor (bijective_app_pointLike _)) ⋙
        RightModule.restrict (k := ℂ) (sndSite X X (chartPos {default}))

/-- The functor of a line. -/
@[reducible] def lineKernelFunctor (j : ℤ) : X.Modules ⥤ X.Modules :=
  kernelFunctor X (pointLikeLine (X.prod X) j)

/-- It is the twist. -/
def lineKernelFunctorIso (j : ℤ) : lineKernelFunctor X j ≅ X.twist j :=
  isoOfSiteValues fun A =>
    (Functor.isoWhiskerLeft
        (RightModule.restrict (k := ℂ)
          ((Map.fst X X).siteFunctor (bijective_app_pointLike (Map.fst X X))))
        (externalLineValueIso (N := pointLikeLine (X.prod X) j) (i := A.wt - j)
          (A := ((Map.diagonal (X.prod X)).siteFunctor (bijective_app_pointLike _)).obj
            ((sndSite X X (chartPos {default})).obj A))
          (Int.sub_add_cancel A.wt j) (lineGenerator j _) (bijective_lineGenerator j _)
          (fun _ h => subsingleton_pointLikeLine j _ h))).symm ≪≫
      NatIso.ofComponents
        (fun M => valueIso X M (A := ⟨chartPos {default}, A.wt - j⟩)
          (B := ⟨A.pos, A.wt - j⟩) rfl)
        fun φ => valueIso_naturality X φ _

/-- The transform of a sheaf in one degree. -/
def fourierMukaiSingleIso (N : (X.prod X).Modules) (i : ℤ) :
    (fourierMukai X X).obj ((DerivedCategory.singleFunctor (X.prod X).Modules i).obj N) ≅
      (kernelFunctor X N).mapDerivedCategory ⋙ shiftFunctor _ (-i) :=
  let R₁ := RightModule.restrict (k := ℂ)
    ((Map.fst X X).siteFunctor (bijective_app_pointLike (Map.fst X X)))
  let R₂ := RightModule.restrict (k := ℂ)
    ((Map.diagonal (X.prod X)).siteFunctor (bijective_app_pointLike _))
  let R₃ := RightModule.restrict (k := ℂ) (sndSite X X (chartPos {default}))
  let E := (externalProduct (X.prod X) (X.prod X)).flip.obj N
  let L := (DerivedCategory.singleFunctor (X.prod X).Modules i).obj N
  let e₁ : (derivedTensor (X.prod X)).flip.obj L ≅
      (derivedExternalProduct (X.prod X) (X.prod X)).flip.obj L ⋙
        derivedPullback (Map.diagonal (X.prod X)) :=
    NatIso.ofComponents (fun _ => Iso.refl _)
      fun _ => (Category.comp_id _).trans (Category.id_comp _).symm
  let e₂ : (derivedTensor (X.prod X)).flip.obj L ≅
      (E.mapDerivedCategory ⋙ R₂.mapDerivedCategory) ⋙ shiftFunctor _ (-i) :=
    e₁ ≪≫ Functor.isoWhiskerRight (derivedExternalProductSingleIso _ i) _ ≪≫
      Functor.isoWhiskerLeft _ (derivedPullbackIsoRestrict _ (bijective_app_pointLike _)) ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (R₂.mapDerivedCategory.commShiftIso (-i)) ≪≫
      (Functor.associator _ _ _).symm
  Functor.isoWhiskerRight
      (Functor.isoWhiskerRight (derivedPullbackIsoRestrict (Map.fst X X)
        (bijective_app_pointLike (Map.fst X X))) _ ≪≫ Functor.isoWhiskerLeft _ e₂)
      (derivedPushforwardSnd X X) ≪≫
    Functor.isoWhiskerLeft _ (derivedPushforwardSndUniqueIso X X) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (R₃.mapDerivedCategory.commShiftIso (-i)) ≪≫
      (Functor.associator _ _ _).symm) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (Functor.isoWhiskerLeft _
          (Functor.associator _ _ _ ≪≫
            Functor.isoWhiskerLeft _ (R₂.mapDerivedCategoryCompIso R₃) ≪≫
            E.mapDerivedCategoryCompIso (R₂ ⋙ R₃)) ≪≫
        R₁.mapDerivedCategoryCompIso (E ⋙ R₂ ⋙ R₃)) _

/-- The functor of a sheaf isomorphic to a line is the twist. -/
def kernelFunctorIso {N : (X.prod X).Modules} {j : ℤ} (e : N ≅ pointLikeLine (X.prod X) j) :
    kernelFunctor X N ≅ X.twist j :=
  Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight
    ((externalProduct (X.prod X) (X.prod X)).flip.mapIso e) _) ≪≫ lineKernelFunctorIso X j

/-- **The transform of a line in one degree is a twist and a shift.** -/
def fourierMukaiLineKernelIso {N : (X.prod X).Modules} {j : ℤ}
    (e : N ≅ pointLikeLine (X.prod X) j) (i : ℤ) :
    (fourierMukai X X).obj ((DerivedCategory.singleFunctor (X.prod X).Modules i).obj N) ≅
      X.derivedTwist j ⋙ shiftFunctor _ (-i) :=
  fourierMukaiSingleIso X N i ≪≫
    Functor.isoWhiskerRight (Functor.mapDerivedCategoryIso _ (kernelFunctorIso X e)) _

/-- The line of weight `0` in degree `0` is the kernel of the identity. -/
def fourierMukaiIdentityIso {O : (X.prod X).Modules} (e : O ≅ pointLikeLine (X.prod X) 0) :
    (fourierMukai X X).obj ((DerivedCategory.singleFunctor (X.prod X).Modules 0).obj O) ≅ 𝟭 _ :=
  have : Localization.Lifting DerivedCategory.Q
      (HomologicalComplex.quasiIso X.Modules (ComplexShape.up ℤ))
      ((𝟭 X.Modules).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q) (𝟭 _) :=
    ⟨Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm ≪≫
      Functor.isoWhiskerRight (Functor.mapHomologicalComplexIdIso _ _).symm _⟩
  fourierMukaiLineKernelIso X e 0 ≪≫
    Functor.isoWhiskerLeft _
      (shiftFunctorZero' (DerivedCategory X.Modules) (-0 : ℤ) neg_zero) ≪≫
    Functor.rightUnitor _ ≪≫
    (Functor.mapDerivedCategoryIso _ (F' := 𝟭 X.Modules) (isoOfSiteValues fun A =>
      NatIso.ofComponents (fun M => valueIso X M (A := ⟨A.pos, A.wt - 0⟩) (B := A) (sub_zero _))
        fun φ => valueIso_naturality X φ _)) ≪≫
    Localization.liftNatIso DerivedCategory.Q
      (HomologicalComplex.quasiIso X.Modules (ComplexShape.up ℤ))
      ((𝟭 X.Modules).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
      ((𝟭 X.Modules).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
      (𝟭 X.Modules).mapDerivedCategory (𝟭 _) (Iso.refl _)

end KernelCalculus.AlgebraicGeometry.GradedRingDiagram

end
