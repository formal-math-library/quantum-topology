/-
Convolution with the diagonal of the chains.
-/
import Canon.Lemmas.StatementNotions.KernelCalculus.Abstract.FunctorValue
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Sheaves.BubblePushforward
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Sheaves.KernelConvolution
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.DiagonalUnit

/-!
# Convolution with the diagonal of the chains

On every pair of intersections of charts the ideal of equal chains is the kernel of the map to the
functions of the union of the two sets of charts, so the sheaf of the diagonal is the direct image
of the structure sheaf and is a unit for convolution of bounded coherent kernels.

## Main results

* `KernelCalculus.CautisKamnitzer.diagonalSheafImageIso`
* `KernelCalculus.CautisKamnitzer.convolutionDiagonalSheafLeftIso`,
  `convolutionDiagonalSheafRightIso`
* `KernelCalculus.CautisKamnitzer.fourierMukaiDiagonalSheafIso`
* `KernelCalculus.CautisKamnitzer.nonempty_kernelComp_diagonalSheaf_left`,
  `CautisKamnitzer.nonempty_kernelComp_diagonalSheaf_right`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry GradedRingDiagram
  KernelCalculus.AlgebraicGeometry.GradedRingDiagram

open scoped TensorProduct

namespace KernelCalculus.AlgebraicGeometry.GradedRingDiagram

variable {ι : Type} [DecidableEq ι] [LinearOrder ι] [Fintype ι] [Nonempty ι] {P : Type}
  [Preorder P] {X : GradedRingDiagram {s : Finset ι // s.Nonempty}} [IsLocalizing X]
  (Z : GradedRingDiagram P) [IsLocalizing Z] {K : DerivedCategory (X.prod X).Modules}
  {D : (X.prod X).Modules} (hK : K = (DerivedCategory.singleFunctor (X.prod X).Modules 0).obj D)
  (hX : ∀ U, Function.Surjective ((diagonalComorphism X).app U))
  (e : D ≅ (diagonalComorphism X).directImage.obj (unitSheaf X))

/-- `convolutionDiagonalLeftIso` for an object equal to the sheaf of the diagonal. -/
def convolutionDiagonalLeftIsoOfEq :
    (isBoundedCoherent (X.prod Z)).ι ⋙ convolution X X Z ⋙ (evaluation _ _).obj K ≅
      (isBoundedCoherent (X.prod Z)).ι := by
  subst hK
  exact convolutionDiagonalLeftIso Z hX e

/-- `convolutionDiagonalRightIso` for an object equal to the sheaf of the diagonal. -/
def convolutionDiagonalRightIsoOfEq :
    (isBoundedCoherent (Z.prod X)).ι ⋙ (convolution Z X X).obj K ≅
      (isBoundedCoherent (Z.prod X)).ι := by
  subst hK
  exact convolutionDiagonalRightIso Z hX e

/-- `fourierMukaiDiagonalIso` for an object equal to the sheaf of the diagonal. -/
def fourierMukaiDiagonalIsoOfEq :
    (isBoundedCoherent X).ι ⋙ (fourierMukai X X).obj K ≅ (isBoundedCoherent X).ι := by
  subst hK
  exact fourierMukaiDiagonalIso e

end KernelCalculus.AlgebraicGeometry.GradedRingDiagram

namespace KernelCalculus.CautisKamnitzer

open _root_.CautisKamnitzer

variable {N n : ℕ} (hn : n ≤ N) (d : ℤ) (w : Fin 2 → ℤ)

/-- The map to the union restricts both factors and multiplies. -/
theorem diagonalComorphism_chartDiagram (U : ChartSet n × ChartSet n) :
    (diagonalComorphism (chartDiagram hn d w)).app U =
      Algebra.TensorProduct.productMap
        (chartRes hn (le_chartUnion_left U)) (chartRes hn (le_chartUnion_right U)) :=
  Algebra.TensorProduct.ext' fun a b =>
    (diagonalComorphism_tmul (chartDiagram hn d w) U a b).trans
      (Algebra.TensorProduct.productMap_apply_tmul _ _ a b).symm

/-- The chains over two sets of charts and over their union. -/
theorem equalPairs_chartUnion (U : ChartSet n × ChartSet n) :
    EqualPairs (chartChain hn U.1) (chartChain hn U.2) (chartChain hn (chartUnion U))
      (chartFrames hn U.1) (chartFrames hn U.2)
      (chartRes hn (le_chartUnion_left U)) (chartRes hn (le_chartUnion_right U)) :=
  equalPairs_chartChain hn U

/-- The functions of equal chains come from the product. -/
theorem surjective_diagonalComorphism (U : ChartSet n × ChartSet n) :
    Function.Surjective ((diagonalComorphism (chartDiagram hn d w)).app U) := by
  rw [diagonalComorphism_chartDiagram]
  exact (equalPairs_chartUnion hn U).diag_surjective

/-- **The sheaf of the diagonal is the direct image of the structure sheaf.** -/
def diagonalSheafImageIso : diagonalSheaf hn d w ≅
    (diagonalComorphism (chartDiagram hn d w)).directImage.obj (unitSheaf (chartDiagram hn d w)) :=
  (diagonalComorphism (chartDiagram hn d w)).structureSheafImageIso
    (locusIdeal hn hn fun _ _ M M' => M = M')
    (fun h x hx => res_mem_locusIdeal hn hn (fun _ _ M M' => M = M') h x hx)
    (fun U x => ((equalPairs_chartUnion hn U).diag_eq_zero_iff x).symm.trans
      (by rw [diagonalComorphism_chartDiagram]; rfl))
    (surjective_diagonalComorphism hn d w)

variable [LinearOrder (Fin n → Fin 2)] {P : Type} [Preorder P] (Z : GradedRingDiagram P)
  [IsLocalizing Z]

/-- **The diagonal is a unit for convolution on the side of the source**, naturally in the bounded
coherent kernel. -/
def convolutionDiagonalSheafLeftIso :
    (isBoundedCoherent ((chartDiagram hn d w).prod Z)).ι ⋙
        convolution (chartDiagram hn d w) (chartDiagram hn d w) Z ⋙
        (evaluation _ _).obj ((DerivedCategory.singleFunctor
          ((chartDiagram hn d w).prod (chartDiagram hn d w)).Modules 0).obj
            (diagonalSheaf hn d w)) ≅
      (isBoundedCoherent ((chartDiagram hn d w).prod Z)).ι :=
  convolutionDiagonalLeftIsoOfEq Z
    (K := (DerivedCategory.singleFunctor
      ((chartDiagram hn d w).prod (chartDiagram hn d w)).Modules 0).obj (diagonalSheaf hn d w))
    (StatementNotions.obj_eq_of_functorValue_eq rfl) (surjective_diagonalComorphism hn d w)
      (diagonalSheafImageIso hn d w)

/-- **The diagonal is a unit for convolution on the side of the target**, naturally in the bounded
coherent kernel. -/
def convolutionDiagonalSheafRightIso :
    (isBoundedCoherent (Z.prod (chartDiagram hn d w))).ι ⋙
        (convolution Z (chartDiagram hn d w) (chartDiagram hn d w)).obj
          ((DerivedCategory.singleFunctor
            ((chartDiagram hn d w).prod (chartDiagram hn d w)).Modules 0).obj
              (diagonalSheaf hn d w)) ≅
      (isBoundedCoherent (Z.prod (chartDiagram hn d w))).ι :=
  convolutionDiagonalRightIsoOfEq Z
    (K := (DerivedCategory.singleFunctor
      ((chartDiagram hn d w).prod (chartDiagram hn d w)).Modules 0).obj (diagonalSheaf hn d w))
    (StatementNotions.obj_eq_of_functorValue_eq rfl) (surjective_diagonalComorphism hn d w)
      (diagonalSheafImageIso hn d w)

/-- **The transform of the diagonal is the identity of bounded coherent complexes.** -/
def fourierMukaiDiagonalSheafIso :
    (isBoundedCoherent (chartDiagram hn d w)).ι ⋙
        (fourierMukai (chartDiagram hn d w) (chartDiagram hn d w)).obj
          ((DerivedCategory.singleFunctor
            ((chartDiagram hn d w).prod (chartDiagram hn d w)).Modules 0).obj
              (diagonalSheaf hn d w)) ≅
      (isBoundedCoherent (chartDiagram hn d w)).ι :=
  fourierMukaiDiagonalIsoOfEq
    (K := (DerivedCategory.singleFunctor
      ((chartDiagram hn d w).prod (chartDiagram hn d w)).Modules 0).obj (diagonalSheaf hn d w))
    (StatementNotions.obj_eq_of_functorValue_eq rfl) (diagonalSheafImageIso hn d w)

omit [LinearOrder (Fin n → Fin 2)] in
/-- **The diagonal composed with a bounded coherent kernel is the kernel.** -/
theorem nonempty_kernelComp_diagonalSheaf_left {a : ℕ} {ha : a ≤ N}
    (K : DerivedCategory ((chartDiagram ha d w).prod (chartDiagram hn d w)).Modules)
    (hK : isBoundedCoherent _ K) :
    Nonempty (kernelComp ((DerivedCategory.singleFunctor _ 0).obj (diagonalSheaf hn d w)) K ≅ K) :=
  letI := wordOrder n
  ⟨(convolutionDiagonalSheafRightIso hn d w (chartDiagram ha d w)).app ⟨K, hK⟩⟩

omit [LinearOrder (Fin n → Fin 2)] in
/-- **A bounded coherent kernel composed with the diagonal is the kernel.** -/
theorem nonempty_kernelComp_diagonalSheaf_right {b : ℕ} {hb : b ≤ N}
    (K : DerivedCategory ((chartDiagram hn d w).prod (chartDiagram hb d w)).Modules)
    (hK : isBoundedCoherent _ K) :
    Nonempty (kernelComp K ((DerivedCategory.singleFunctor _ 0).obj (diagonalSheaf hn d w)) ≅ K) :=
  letI := wordOrder n
  ⟨(convolutionDiagonalSheafLeftIso hn d w (chartDiagram hb d w)).app ⟨K, hK⟩⟩

end KernelCalculus.CautisKamnitzer

end
