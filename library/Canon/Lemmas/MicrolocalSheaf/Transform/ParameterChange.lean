/-
The transforms commute with changes of parameters.
-/
import Canon.Lemmas.MicrolocalSheaf.Derived.FibreProjection
import Canon.Lemmas.MicrolocalSheaf.Transform.MicroSupport

/-!
# Change of parameters in the transforms

Inverse image along a change of the parameters commutes with the transforms of a profile that is
at most one, by base change along the projection forgetting the displacement.

## Main definitions

* `MicrolocalSheaf.Transform.quantizationParamIso`,
  `MicrolocalSheaf.Transform.inverseQuantizationParamIso`.
-/

universe w w' u

open CategoryTheory Limits TopologicalSpace TopCat.Sheaf.Microlocal

noncomputable section

namespace MicrolocalSheaf.Transform

variable {R : Type u} [Ring R]
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]
  [HasDerivedCategory.{w'} (ModuleCat.{u} R)]
  {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Type u} [TopologicalSpace P] [T2Space P] {Q : Type u} [TopologicalSpace Q] [T2Space Q]
  (g : C(Q, P)) (ψ : C(P × E × E, ℝ)) (hψ : ∀ v, ψ v ≤ 1)

/-- The forward transform commutes with a change of parameters. -/
def forwardTransformParamIso :
    forwardTransform R ψ ⋙ inverseImagePlus R (paramMap g) ≅
      inverseImagePlus R (paramMap g) ⋙ forwardTransform R (pullProfile g ψ) :=
  Functor.isoWhiskerRight (Functor.associator _ _ _).symm (inverseImagePlus R (paramMap g)) ≪≫
    fibreBaseChangeIso (V := E) (isCompact_closedBall (0 : E) 2) (paramMap (E := E) g)
      (inverseImagePlus R (backwardShiftMap E P) ⋙ cutOpenPlus R (openRegion ψ))
      (fun _ x hx => hasStalksIn_cutOpenPlus (openRegion ψ) _ x
        fun h => hx (openRegion_subset hψ h).1) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (inverseImagePlus R (backwardShiftMap E P))
      ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (cutOpenPlusPullbackIso (totalParamMap g) (openRegion ψ))
          (directImagePlus R (proj E Q)) ≪≫ Functor.associator _ _ _) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (inverseImagePlusSquareIso (f := totalParamMap g)
      (g := backwardShiftMap E P) (f' := backwardShiftMap E Q) (g' := paramMap g)
      (totalParamMap_backwardShiftMap g))
      (cutOpenPlus R (openRegion (pullProfile g ψ)) ⋙ directImagePlus R (proj E Q)) ≪≫
    Functor.associator _ _ _

/-- The backward transform commutes with a change of parameters. -/
def backwardTransformParamIso :
    backwardTransform R ψ ⋙ inverseImagePlus R (paramMap g) ≅
      inverseImagePlus R (paramMap g) ⋙ backwardTransform R (pullProfile g ψ) :=
  Functor.isoWhiskerRight (Functor.associator _ _ _).symm (inverseImagePlus R (paramMap g)) ≪≫
    fibreBaseChangeIso (V := E) (isCompact_closedBall (0 : E) 2) (paramMap (E := E) g)
      (inverseImagePlus R (forwardShiftMap E P) ⋙ cutClosedPlus R (closedRegion ψ))
      (fun _ x hx => hasStalksIn_cutClosedPlus (closedRegion ψ) _ x
        fun h => hx (closedRegion_subset hψ h).1) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (inverseImagePlus R (forwardShiftMap E P))
      ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (cutClosedPlusPullbackIso (totalParamMap g) (closedRegion ψ))
          (directImagePlus R (proj E Q)) ≪≫ Functor.associator _ _ _) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (inverseImagePlusSquareIso (f := totalParamMap g)
      (g := forwardShiftMap E P) (f' := forwardShiftMap E Q) (g' := paramMap g)
      (totalParamMap_forwardShiftMap g))
      (cutClosedPlus R (closedRegion (pullProfile g ψ)) ⋙ directImagePlus R (proj E Q)) ≪≫
    Functor.associator _ _ _

/-- The quantisation commutes with a change of parameters. -/
def quantizationParamIso :
    quantization R ψ ⋙ inverseImagePlus R (paramMap g) ≅
      inverseImagePlus R (paramMap g) ⋙ quantization R (pullProfile g ψ) :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (forwardTransform R ψ)
      (backwardTransformParamIso g 0 (fun _ => by simp)) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (forwardTransformParamIso g ψ hψ) (backwardTransform R 0) ≪≫
    Functor.associator _ _ _

/-- The quantisation of the inverse commutes with a change of parameters. -/
def inverseQuantizationParamIso :
    inverseQuantization R ψ ⋙ inverseImagePlus R (paramMap g) ≅
      inverseImagePlus R (paramMap g) ⋙ inverseQuantization R (pullProfile g ψ) :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (forwardTransform R 0) (backwardTransformParamIso g ψ hψ) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (forwardTransformParamIso g 0 (fun _ => by simp))
      (backwardTransform R (pullProfile g ψ)) ≪≫
    Functor.associator _ _ _

end MicrolocalSheaf.Transform
