import Canon.Lemmas.MicrolocalSheaf.Derived.CutPlus
import Canon.Lemmas.MicrolocalSheaf.Transform.Region

/-!
# The transforms of a profile

The forward transform of a profile `ψ` pulls back along `(w, z, p) ↦ (z - w, p)`, cuts to the open
region and pushes forward along the projection forgetting `w`; the backward one pulls back along
`(w, x, p) ↦ (x + w, p)` and cuts to the closed region. The quantisation of the fragment of `ψ` is
the forward transform followed by the backward one of the unit profile, and `inverseQuantization`
is the forward transform of the unit profile followed by the backward one of `ψ`.
-/

universe w u

open CategoryTheory Limits TopologicalSpace TopCat.Sheaf.Microlocal

noncomputable section

namespace MicrolocalSheaf.Transform

attribute [local instance] directImagePlusCommShift

variable (R : Type u) [Ring R]
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]
  {E : Type u} [NormedAddCommGroup E] {P : Type u} [TopologicalSpace P]

/-- The forward transform of a profile. -/
def forwardTransform (ψ : C(P × E × E, ℝ)) : DPlus R (base E P) ⥤ DPlus R (base E P) :=
  inverseImagePlus R (backwardShiftMap E P) ⋙ cutOpenPlus R (openRegion ψ) ⋙
    directImagePlus R (proj E P)

/-- The backward transform of a profile. -/
def backwardTransform (ψ : C(P × E × E, ℝ)) : DPlus R (base E P) ⥤ DPlus R (base E P) :=
  inverseImagePlus R (forwardShiftMap E P) ⋙ cutClosedPlus R (closedRegion ψ) ⋙
    directImagePlus R (proj E P)

/-- The quantisation of the fragment of a profile. -/
def quantization (ψ : C(P × E × E, ℝ)) : DPlus R (base E P) ⥤ DPlus R (base E P) :=
  forwardTransform R ψ ⋙ backwardTransform R 0

/-- The quantisation of the inverse of the fragment of a profile. -/
def inverseQuantization (ψ : C(P × E × E, ℝ)) : DPlus R (base E P) ⥤ DPlus R (base E P) :=
  forwardTransform R 0 ⋙ backwardTransform R ψ

instance (ψ : C(P × E × E, ℝ)) : (forwardTransform R ψ).CommShift ℤ :=
  inferInstanceAs ((_ ⋙ _ ⋙ _).CommShift ℤ)

instance (ψ : C(P × E × E, ℝ)) : (forwardTransform R ψ).IsTriangulated :=
  inferInstanceAs (inverseImagePlus R (backwardShiftMap E P) ⋙ cutOpenPlus R (openRegion ψ) ⋙
    directImagePlus R (proj E P)).IsTriangulated

instance (ψ : C(P × E × E, ℝ)) : (backwardTransform R ψ).CommShift ℤ :=
  inferInstanceAs ((_ ⋙ _ ⋙ _).CommShift ℤ)

instance (ψ : C(P × E × E, ℝ)) : (backwardTransform R ψ).IsTriangulated :=
  inferInstanceAs (inverseImagePlus R (forwardShiftMap E P) ⋙ cutClosedPlus R (closedRegion ψ) ⋙
    directImagePlus R (proj E P)).IsTriangulated

instance (ψ : C(P × E × E, ℝ)) : (quantization R ψ).CommShift ℤ :=
  inferInstanceAs ((forwardTransform R ψ ⋙ backwardTransform R 0).CommShift ℤ)

instance (ψ : C(P × E × E, ℝ)) : (quantization R ψ).IsTriangulated :=
  inferInstanceAs (forwardTransform R ψ ⋙ backwardTransform R 0).IsTriangulated

instance (ψ : C(P × E × E, ℝ)) : (inverseQuantization R ψ).CommShift ℤ :=
  inferInstanceAs ((forwardTransform R 0 ⋙ backwardTransform R ψ).CommShift ℤ)

instance (ψ : C(P × E × E, ℝ)) : (inverseQuantization R ψ).IsTriangulated :=
  inferInstanceAs (forwardTransform R 0 ⋙ backwardTransform R ψ).IsTriangulated

end MicrolocalSheaf.Transform
