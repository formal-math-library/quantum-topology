/-
Transforms and convolutions of complexes of coherent sheaves as complexes of modules.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.KernelTransform

/-!
# Transforms and convolutions as complexes of modules

The transform of a kernel and the convolution of kernels, on bounded derived categories of coherent
sheaves, are those on derived categories of all modules on the covers.

## Main definitions

* `FurtherTheory.EquivariantSheaf.transformToModules`
* `FurtherTheory.EquivariantSheaf.convolveToModules`
-/

open CategoryTheory AlgebraicGeometry

open AlgebraicGeometry.GradedRingDiagram (Map derivedPullback derivedTensor derivedPushforwardSnd
  fourierMukai convolution)

noncomputable section

namespace FurtherTheory.EquivariantSheaf

variable {ι P Q : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] [Preorder P] [Preorder Q]

section Transform

variable {X : GradedRingDiagram {s : Finset ι // s.Nonempty}} {Y : GradedRingDiagram Q}
  [IsSmoothProjective X] [IsSmoothVariety Y]

/-- **The transform of a kernel** as a functor of complexes of modules. -/
def transformToModules (K : BoundedDerived (X.prod Y)) :
    transform K ⋙ toModules Y ≅
      toModules X ⋙ (fourierMukai X Y).obj ((toModules (X.prod Y)).obj K) :=
  Functor.isoWhiskerLeft (pullback (Map.fst X Y) ⋙ tensor K) (rightAdjointToModules X Y) ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft (pullback (Map.fst X Y)) (tensorToModules K))
      (derivedPushforwardSnd X Y) ≪≫
    Functor.isoWhiskerRight (pullbackToModules (Map.fst X Y))
      ((derivedTensor (X.prod Y)).flip.obj ((toModules (X.prod Y)).obj K) ⋙
        derivedPushforwardSnd X Y)

end Transform

section Convolution

variable {X : GradedRingDiagram P} {Y : GradedRingDiagram {s : Finset ι // s.Nonempty}}
  {Z : GradedRingDiagram Q} [IsSmoothVariety X] [IsSmoothProjective Y] [IsSmoothVariety Z]

/-- **The convolution with a kernel** as a functor of complexes of modules. -/
def convolveToModules (L : BoundedDerived (Y.prod Z)) :
    convolve L ⋙ toModules (X.prod Z) ≅
      toModules (X.prod Y) ⋙ (convolution X Y Z).obj ((toModules (Y.prod Z)).obj L) :=
  Functor.isoWhiskerLeft (pullback (Map.proj₁₂ X Y Z) ⋙
      tensor ((pullback (Map.proj₂₃ X Y Z)).obj L)) (rightAdjointToModules Y (X.prod Z)) ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft (pullback (Map.proj₁₂ X Y Z))
      (tensorToModules ((pullback (Map.proj₂₃ X Y Z)).obj L) ≪≫
        Functor.isoWhiskerLeft _ ((derivedTensor (Y.prod (X.prod Z))).flip.mapIso
          ((pullbackToModules (Map.proj₂₃ X Y Z)).app L))))
      (derivedPushforwardSnd Y (X.prod Z)) ≪≫
    Functor.isoWhiskerRight (pullbackToModules (Map.proj₁₂ X Y Z))
      ((derivedTensor (Y.prod (X.prod Z))).flip.obj
        ((derivedPullback (Map.proj₂₃ X Y Z)).obj ((toModules (Y.prod Z)).obj L)) ⋙
        derivedPushforwardSnd Y (X.prod Z))

end Convolution

end FurtherTheory.EquivariantSheaf

end
