/-
Composites of Fourier–Mukai transforms on bounded derived categories of coherent sheaves.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.Exactness
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.KernelComposition
import Canon.Lemmas.StatementNotions.EquivariantSheaf.TransformToModules

/-!
# Composites of transforms between bounded derived categories

Convolution of kernels is associative, the transform of a convolution is the composite of the
transforms, and transforms are triangulated functors.

## Main definitions

* `FurtherTheory.EquivariantSheaf.convolveAssocIso`
* `FurtherTheory.EquivariantSheaf.transformCongr`
* `FurtherTheory.EquivariantSheaf.transformConvolveIso`

## Main results

* `FurtherTheory.EquivariantSheaf.exists_isTriangulated_transform`
-/

open CategoryTheory AlgebraicGeometry

open AlgebraicGeometry.GradedRingDiagram

noncomputable section

namespace FurtherTheory.EquivariantSheaf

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

variable {X : GradedRingDiagram {s : Finset ι // s.Nonempty}}

/-- Isomorphic kernels have isomorphic transforms. -/
def transformCongr {Y : GradedRingDiagram Q} [IsSmoothProjective X] [IsSmoothVariety Y]
    {A B : BoundedDerived (X.prod Y)} (e : A ≅ B) : transform A ≅ transform B :=
  Functor.fullyFaithfulCancelRight (toModules Y) <|
    transformToModules A ≪≫
      Functor.isoWhiskerLeft (toModules X) ((fourierMukai X Y).mapIso ((toModules _).mapIso e)) ≪≫
      (transformToModules B).symm

/-- **The transform of a convolution is the composite of the transforms.** -/
def transformConvolveIso {Y : GradedRingDiagram {s : Finset κ // s.Nonempty}}
    {Z : GradedRingDiagram Q} [IsSmoothProjective X] [IsSmoothProjective Y] [IsSmoothVariety Z]
    (A : BoundedDerived (X.prod Y)) (B : BoundedDerived (Y.prod Z)) :
    transform ((convolve B).obj A) ≅ transform A ⋙ transform B :=
  Functor.fullyFaithfulCancelRight (toModules Z) <|
    transformToModules _ ≪≫
      Functor.isoWhiskerLeft (toModules X) ((fourierMukai X Z).mapIso
        ((convolveToModules B).app A) ≪≫
          fourierMukaiConvolutionObjIso X Y Z _ _) ≪≫
      Functor.isoWhiskerRight (transformToModules A).symm
        ((fourierMukai Y Z).obj ((toModules (Y.prod Z)).obj B)) ≪≫
      Functor.isoWhiskerLeft (transform A)
        (transformToModules B).symm

instance {P : Type} [Preorder P] (X : GradedRingDiagram P) [IsSmoothVariety X] :
    (toModules X).CommShift ℤ :=
  inferInstanceAs
    ((DerivedCategory.Bounded.ι ⋙ (isCoherent X).ι.mapDerivedCategory).CommShift ℤ)

instance {P : Type} [Preorder P] (X : GradedRingDiagram P) [IsSmoothVariety X] :
    (toModules X).IsTriangulated :=
  inferInstanceAs (DerivedCategory.Bounded.ι ⋙ (isCoherent X).ι.mapDerivedCategory).IsTriangulated

/-- **Transforms are triangulated functors.** -/
theorem exists_isTriangulated_transform {Y : GradedRingDiagram Q} [IsSmoothProjective X]
    [IsSmoothVariety Y] (A : BoundedDerived (X.prod Y)) :
    ∃ _ : (transform A).CommShift ℤ, (transform A).IsTriangulated := by
  let e := transformToModules A
  let _ : (transform A).CommShift ℤ := Functor.CommShift.ofComp e ℤ
  have : NatTrans.CommShift e.hom ℤ := Functor.CommShift.ofComp_compatibility e ℤ
  exact ⟨inferInstance, (Functor.isTriangulated_iff_comp_right e).2 inferInstance⟩

end FurtherTheory.EquivariantSheaf

end
