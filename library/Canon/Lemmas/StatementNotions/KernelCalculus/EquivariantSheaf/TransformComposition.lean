/-
Composites of Fourier–Mukai transforms on bounded derived categories of coherent sheaves.
-/
import Canon.Lemmas.StatementNotions.EquivariantSheaf.TransformToModules
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.KernelComposition

/-!
# Composites of transforms between bounded derived categories

Convolution of kernels is associative, the transform of a convolution is the composite of the
transforms, and transforms are triangulated functors.

## Main definitions

* `KernelCalculus.FurtherTheory.EquivariantSheaf.convolveAssocIso`
-/

open CategoryTheory AlgebraicGeometry

open AlgebraicGeometry.GradedRingDiagram KernelCalculus.AlgebraicGeometry.GradedRingDiagram

noncomputable section

namespace KernelCalculus.FurtherTheory.EquivariantSheaf

open _root_.FurtherTheory.EquivariantSheaf

variable {ι κ P Q : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] [LinearOrder κ] [Fintype κ]
  [Nonempty κ] [Preorder P] [Preorder Q]

/-- **Convolution is associative**: `R * (Q * P) ≅ (R * Q) * P`. -/
def convolveAssocIso {X : GradedRingDiagram P} {Y : GradedRingDiagram {s : Finset ι // s.Nonempty}}
    {Z : GradedRingDiagram {s : Finset κ // s.Nonempty}} {W : GradedRingDiagram Q}
    [IsSmoothVariety X] [IsSmoothProjective Y] [IsSmoothProjective Z] [IsSmoothVariety W]
    (A : BoundedDerived (X.prod Y)) (B : BoundedDerived (Y.prod Z))
    (C : BoundedDerived (Z.prod W)) :
    (convolve C).obj ((convolve B).obj A) ≅ (convolve ((convolve C).obj B)).obj A :=
  (toModules (X.prod W)).preimageIso <|
    (convolveToModules C).app _ ≪≫
      ((convolution X Z W).obj _).mapIso ((convolveToModules B).app A) ≪≫
      convolutionObjAssocIso X Y Z W _ _ _ ≪≫
      ((convolution X Y W).mapIso ((convolveToModules C).app B).symm).app _ ≪≫
      ((convolveToModules ((convolve C).obj B)).app A).symm

end KernelCalculus.FurtherTheory.EquivariantSheaf

end
