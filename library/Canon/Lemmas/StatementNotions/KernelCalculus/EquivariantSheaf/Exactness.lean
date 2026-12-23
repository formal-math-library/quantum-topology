/-
Exactness of derived products, Fourier–Mukai transforms and convolution.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.Convolution
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.DerivedExternalTriangle

/-!
# Exactness of the operations on derived categories

The derived external and tensor products are exact functors of each variable, hence so are the
transform of a kernel and the convolution of kernels in either variable.  The shift isomorphisms
are those of totalisations, carried along the comparison isomorphisms.
-/

open CategoryTheory

noncomputable section

namespace KernelCalculus.AlgebraicGeometry.GradedRingDiagram

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.GradedRingDiagram

section Products

variable {P Q : Type} [Preorder P] [Preorder Q] (X : GradedRingDiagram P)
  (Y : GradedRingDiagram Q)

instance (A : DerivedCategory X.Modules) : ((derivedExternalProduct X Y).obj A).CommShift ℤ :=
  Functor.CommShift.ofIso (derivedExternalProductLeftIso X Y A) ℤ

instance (A : DerivedCategory X.Modules) : ((derivedExternalProduct X Y).obj A).IsTriangulated :=
  haveI := Functor.CommShift.ofIso_compatibility (derivedExternalProductLeftIso X Y A) ℤ
  Functor.isTriangulated_of_iso (derivedExternalProductLeftIso X Y A)

instance (B : DerivedCategory Y.Modules) :
    ((derivedExternalProduct X Y).flip.obj B).CommShift ℤ :=
  Functor.CommShift.ofIso (derivedExternalProductRightIso X Y B) ℤ

instance (B : DerivedCategory Y.Modules) :
    ((derivedExternalProduct X Y).flip.obj B).IsTriangulated :=
  haveI := Functor.CommShift.ofIso_compatibility (derivedExternalProductRightIso X Y B) ℤ
  Functor.isTriangulated_of_iso (derivedExternalProductRightIso X Y B)

instance (A : DerivedCategory X.Modules) : ((derivedTensor X).obj A).CommShift ℤ :=
  inferInstanceAs (((derivedExternalProduct X X).obj A ⋙
    derivedPullback (Map.diagonal X)).CommShift ℤ)

instance (A : DerivedCategory X.Modules) : ((derivedTensor X).obj A).IsTriangulated :=
  inferInstanceAs (((derivedExternalProduct X X).obj A ⋙
    derivedPullback (Map.diagonal X)).IsTriangulated)

instance (B : DerivedCategory X.Modules) : ((derivedTensor X).flip.obj B).CommShift ℤ :=
  inferInstanceAs (((derivedExternalProduct X X).flip.obj B ⋙
    derivedPullback (Map.diagonal X)).CommShift ℤ)

instance (B : DerivedCategory X.Modules) : ((derivedTensor X).flip.obj B).IsTriangulated :=
  inferInstanceAs (((derivedExternalProduct X X).flip.obj B ⋙
    derivedPullback (Map.diagonal X)).IsTriangulated)

end Products

section FourierMukai

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] {Q : Type} [Preorder Q]
  (X : GradedRingDiagram {s : Finset ι // s.Nonempty}) (Y : GradedRingDiagram Q)

instance (K : DerivedCategory (X.prod Y).Modules) : ((fourierMukai X Y).obj K).CommShift ℤ :=
  inferInstanceAs ((derivedPullback (Map.fst X Y) ⋙ (derivedTensor (X.prod Y)).flip.obj K ⋙
    derivedPushforwardSnd X Y).CommShift ℤ)

instance (K : DerivedCategory (X.prod Y).Modules) : ((fourierMukai X Y).obj K).IsTriangulated :=
  inferInstanceAs ((derivedPullback (Map.fst X Y) ⋙ (derivedTensor (X.prod Y)).flip.obj K ⋙
    derivedPushforwardSnd X Y).IsTriangulated)

end FourierMukai

section Convolution

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] {P R : Type} [Preorder P] [Preorder R]
  (X : GradedRingDiagram P) (Y : GradedRingDiagram {s : Finset ι // s.Nonempty})
  (Z : GradedRingDiagram R)

instance (K : DerivedCategory (Y.prod Z).Modules) : ((convolution X Y Z).obj K).CommShift ℤ :=
  inferInstanceAs ((derivedPullback (Map.proj₁₂ X Y Z) ⋙
    (derivedTensor (Y.prod (X.prod Z))).flip.obj ((derivedPullback (Map.proj₂₃ X Y Z)).obj K) ⋙
    derivedPushforwardSnd Y (X.prod Z)).CommShift ℤ)

instance (K : DerivedCategory (Y.prod Z).Modules) : ((convolution X Y Z).obj K).IsTriangulated :=
  inferInstanceAs ((derivedPullback (Map.proj₁₂ X Y Z) ⋙
    (derivedTensor (Y.prod (X.prod Z))).flip.obj ((derivedPullback (Map.proj₂₃ X Y Z)).obj K) ⋙
    derivedPushforwardSnd Y (X.prod Z)).IsTriangulated)

instance (K : DerivedCategory (X.prod Y).Modules) : ((convolution X Y Z).flip.obj K).CommShift ℤ :=
  inferInstanceAs ((derivedPullback (Map.proj₂₃ X Y Z) ⋙
    (derivedTensor (Y.prod (X.prod Z))).obj ((derivedPullback (Map.proj₁₂ X Y Z)).obj K) ⋙
    derivedPushforwardSnd Y (X.prod Z)).CommShift ℤ)

instance (K : DerivedCategory (X.prod Y).Modules) :
    ((convolution X Y Z).flip.obj K).IsTriangulated :=
  inferInstanceAs ((derivedPullback (Map.proj₂₃ X Y Z) ⋙
    (derivedTensor (Y.prod (X.prod Z))).obj ((derivedPullback (Map.proj₁₂ X Y Z)).obj K) ⋙
    derivedPushforwardSnd Y (X.prod Z)).IsTriangulated)

end Convolution

end KernelCalculus.AlgebraicGeometry.GradedRingDiagram

end
