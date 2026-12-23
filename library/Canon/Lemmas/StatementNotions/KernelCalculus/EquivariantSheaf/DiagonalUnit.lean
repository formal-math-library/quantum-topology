/-
Convolution with the diagonal.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ProjectionsFree
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.ComorphismTensor
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.DerivedTensorSymmetry
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.DiagonalGraph

/-!
# Convolution with the diagonal

If every function on an intersection of charts comes from each product over it, as on a separated
scheme, the sheaf of the diagonal is a unit on both sides for convolution of bounded coherent
kernels, naturally in the kernel, and its transform is the identity of bounded coherent complexes.

## Main results

* `KernelCalculus.AlgebraicGeometry.GradedRingDiagram.convolutionDiagonalLeftIso`
* `KernelCalculus.AlgebraicGeometry.GradedRingDiagram.convolutionDiagonalRightIso`
* `KernelCalculus.AlgebraicGeometry.GradedRingDiagram.fourierMukaiDiagonalIso`
-/

open CategoryTheory CategoryTheory.Linear

noncomputable section

namespace KernelCalculus.AlgebraicGeometry.GradedRingDiagram

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.GradedRingDiagram

open KernelCalculus

variable {ι : Type} [DecidableEq ι] [LinearOrder ι] [Fintype ι] [Nonempty ι] {P : Type}
  [Preorder P]
  {X : GradedRingDiagram {s : Finset ι // s.Nonempty}} [IsLocalizing X]
  (Z : GradedRingDiagram P) [IsLocalizing Z]
  (hX : ∀ U, Function.Surjective ((diagonalComorphism X).app U))
  {D : (X.prod X).Modules} (e : D ≅ (diagonalComorphism X).directImage.obj (unitSheaf X))

/-- Tensoring with an object and pushing forward, if that object is the image of a section with a
whole chart. -/
def pushforwardTensorImageIso {Q : Type} [Preorder Q] {A : GradedRingDiagram Q} [IsLocalizing A]
    {ρ : Comorphism (X.prod A) A} (p : Map (X.prod A) A) [p.HasFreeFunctions]
    (hp : ρ.IsSectionOf p) (hρ : ρ.IsSectionOf (Map.snd X A))
    (hj : Comorphism.IsSectionOf.HasWholeChart ρ) {K : DerivedCategory (X.prod A).Modules}
    (f : K ≅ (DerivedCategory.singleFunctor (X.prod A).Modules 0).obj
      (ρ.directImage.obj (unitSheaf A))) :
    (isBoundedCoherent A).ι ⋙ derivedPullback p ⋙ (derivedTensor (X.prod A)).obj K ⋙
        derivedPushforwardSnd X A ≅ (isBoundedCoherent A).ι :=
  Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _
      (Functor.isoWhiskerRight ((derivedTensor (X.prod A)).mapIso f) _)) ≪≫
    Functor.isoWhiskerLeft _ (Functor.associator _ _ _).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight hp.derivedTensorImageBoundedIso _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (hρ.derivedPushforwardImageIso hj) ≪≫
    Functor.rightUnitor _

omit [LinearOrder ι] [Fintype ι] [Nonempty ι] [IsLocalizing X] [IsLocalizing Z] in
include hX e in
/-- The pullback of the diagonal to the first two factors. -/
theorem nonempty_derivedPullback_proj₁₂_iso :
    Nonempty ((derivedPullback (Map.proj₁₂ X X Z)).obj
        ((DerivedCategory.singleFunctor (X.prod X).Modules 0).obj D) ≅
      (DerivedCategory.singleFunctor (X.prod (X.prod Z)).Modules 0).obj
        ((leftGraph X Z).directImage.obj (unitSheaf (X.prod Z)))) := by
  obtain ⟨i⟩ := (leftGraph X Z).nonempty_derivedPullback_image_iso (diagonalComorphism X)
    (Map.proj₁₂ X X Z) hX (surjective_leftGraph Z hX) (ker_leftGraph Z hX)
  exact ⟨(derivedPullback _).mapIso ((DerivedCategory.singleFunctor _ 0).mapIso e) ≪≫ i⟩

omit [LinearOrder ι] [Fintype ι] [Nonempty ι] [IsLocalizing X] [IsLocalizing Z] in
include hX e in
/-- The pullback of the diagonal to the last two factors. -/
theorem nonempty_derivedPullback_proj₂₃_iso :
    Nonempty ((derivedPullback (Map.proj₂₃ Z X X)).obj
        ((DerivedCategory.singleFunctor (X.prod X).Modules 0).obj D) ≅
      (DerivedCategory.singleFunctor (X.prod (Z.prod X)).Modules 0).obj
        ((rightGraph X Z).directImage.obj (unitSheaf (Z.prod X)))) := by
  obtain ⟨i⟩ := (rightGraph X Z).nonempty_derivedPullback_image_iso (diagonalComorphism X)
    (Map.proj₂₃ Z X X) hX (surjective_rightGraph Z hX) (ker_rightGraph Z hX)
  exact ⟨(derivedPullback _).mapIso ((DerivedCategory.singleFunctor _ 0).mapIso e) ≪≫ i⟩

/-- **The diagonal is a unit for convolution on the side of `X × Y`**, naturally in the bounded
coherent kernel. -/
def convolutionDiagonalLeftIso :
    (isBoundedCoherent (X.prod Z)).ι ⋙ convolution X X Z ⋙
        (evaluation _ _).obj ((DerivedCategory.singleFunctor (X.prod X).Modules 0).obj D) ≅
      (isBoundedCoherent (X.prod Z)).ι :=
  Functor.isoWhiskerLeft _ (NatIso.ofComponents (fun _ => Iso.refl _)
      (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm) :
    convolution X X Z ⋙
        (evaluation _ _).obj ((DerivedCategory.singleFunctor (X.prod X).Modules 0).obj D) ≅
      derivedPullback (Map.proj₂₃ X X Z) ⋙ (derivedTensor (X.prod (X.prod Z))).obj
          ((derivedPullback (Map.proj₁₂ X X Z)).obj
            ((DerivedCategory.singleFunctor (X.prod X).Modules 0).obj D)) ⋙
        derivedPushforwardSnd X (X.prod Z)) ≪≫
    pushforwardTensorImageIso (Map.proj₂₃ X X Z) (isSectionOf_leftGraph_proj₂₃ X Z)
      (isSectionOf_leftGraph_snd X Z) (hasWholeChart_leftGraph Z)
      (nonempty_derivedPullback_proj₁₂_iso Z hX e).some

/-- **The diagonal is a unit for convolution on the side of `Y × Z`**, naturally in the bounded
coherent kernel. -/
def convolutionDiagonalRightIso :
    (isBoundedCoherent (Z.prod X)).ι ⋙ (convolution Z X X).obj
        ((DerivedCategory.singleFunctor (X.prod X).Modules 0).obj D) ≅
      (isBoundedCoherent (Z.prod X)).ι :=
  Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft (derivedPullback (Map.proj₁₂ Z X X))
      (Functor.isoWhiskerRight ((derivedTensorSymmetry (X.prod (Z.prod X))).app
          ((derivedPullback (Map.proj₂₃ Z X X)).obj
            ((DerivedCategory.singleFunctor (X.prod X).Modules 0).obj D))).symm
        (derivedPushforwardSnd X (Z.prod X)))) ≪≫
    pushforwardTensorImageIso (Map.proj₁₂ Z X X) (isSectionOf_rightGraph_proj₁₂ X Z)
      (isSectionOf_rightGraph_snd X Z) (hasWholeChart_rightGraph Z)
      (nonempty_derivedPullback_proj₂₃_iso Z hX e).some

/-- **The transform of the diagonal is the identity of bounded coherent complexes.** -/
def fourierMukaiDiagonalIso :
    (isBoundedCoherent X).ι ⋙
        (fourierMukai X X).obj ((DerivedCategory.singleFunctor (X.prod X).Modules 0).obj D) ≅
      (isBoundedCoherent X).ι :=
  Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft (derivedPullback (Map.fst X X))
      (Functor.isoWhiskerRight ((derivedTensorSymmetry (X.prod X)).app
          ((DerivedCategory.singleFunctor (X.prod X).Modules 0).obj D)).symm
        (derivedPushforwardSnd X X))) ≪≫
    pushforwardTensorImageIso (Map.fst X X) (isSectionOf_diagonal_fst X)
      (isSectionOf_diagonal_snd X) hasWholeChart_diagonal
      ((DerivedCategory.singleFunctor (X.prod X).Modules 0).mapIso e)

end KernelCalculus.AlgebraicGeometry.GradedRingDiagram

end
