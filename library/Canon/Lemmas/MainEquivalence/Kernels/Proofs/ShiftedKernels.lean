import Canon.Lemmas.MainEquivalence.Kernels.Proofs.KernelsOfSheaves
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.LinearActionKernels
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.StructureSheafMaps

/-!
# Kernels of shifted colours

A map from the family of representations to that of half-twisted crystals preserves colimits.  So
the kernel of the shift of a sheaf is the shift of its kernel.

## Main result

* `MainEquivalence.IsActionKernelClass.mul_toPoint`
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat ClassicalLanglands SSet
  MonoidalCategory LanglandsStatement LanglandsSpectral LanglandsTheory SatakeTheory.MainEquivalence
open DerivedGeometry.Prestack (isStableCategory_qcoh SheafClasses sheafClass pullbackClass toPoint)
open LanglandsTheory.RanTuples (Labels)
open SatakeTheory.DerivedFoundations (exists_isShift)
open SatakeTheory.Tori (toSkeleton_colourPullback)
open Simplicial

noncomputable section

namespace MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {BG : Prestack k}
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})} {n s : ℕ}
  {e : Fin (n + 1) → Fin s} {a : SheafClasses (spreadPrestack X BG (Labels.{u} n))}
  {f : SheafClasses (labelsActionFibre L e).deRham}

/-- **The kernel of the shift of a sheaf** is the shift of its kernel. -/
theorem IsActionKernelClass.mul_toPoint (hH : HopfAlgebra.IsReductive k H)
    (hS : PreservesValuesAndColimits (representationFamily.proj X BG) (automorphicFamily.proj k H X)
      S) (h : IsActionKernelClass S hG e a f) {J : sheafColours (Prestack.point k)} {m : ℤ}
    (hJ : ∀ (Y : Prestack k) (M N : Prestack.qcohHo.obj (Opposite.op Y)),
      IsShift (Prestack.QCoh Y : SSet.{u + 1}) m M.as.as N.as.as →
        Nonempty ((toSheafColours Y).obj M ⊗ (colourPullback (toPoint Y)).obj J ≅
          (toSheafColours Y).obj N)) :
    IsActionKernelClass S hG e (a * pullbackClass (toPoint _) (toSkeleton J))
      (f * pullbackClass (toPoint _) (toSkeleton J)) := by
  have hL := (leftFibrations_chains (X := X) hH).1
  obtain ⟨𝒦, h𝒦⟩ := exists_isActionKernel hS.choose hG e hL
  have key {Y : Prestack k} {M N : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌}
      (h : IsShift (Prestack.QCoh Y : SSet.{u + 1}) m M N) :
      sheafClass M * pullbackClass (toPoint Y) (toSkeleton J) = sheafClass N := by
    obtain ⟨i⟩ := hJ Y (hoObj M) (hoObj N) h
    rw [← toSkeleton_colourPullback]
    exact (Skeleton.toSkeleton_tensorObj _ _).symm.trans (toSkeleton_eq_toSkeleton_iff.2 ⟨i⟩)
  obtain ⟨A, rfl⟩ := Prestack.exists_sheafClass_eq a
  obtain ⟨B, hB⟩ := exists_isShift (isStableCategory_qcoh (spreadPrestack X BG (Labels.{u} n))) m A
  have hAB := (hB B).2 ⟨Iso.refl _⟩
  have hA := h𝒦.isActionKernelClass hL ((toSheafColours _).obj (hoObj A))
  have hB' := h𝒦.isActionKernelClass hL ((toSheafColours _).obj (hoObj B))
  obtain rfl := h.unique hS.choose hL hA
  obtain ⟨C, hC, ⟨i⟩⟩ := h𝒦
  have hF := preservesSmallColimits_valueSheaves hG hH hS e hC
  have hD := isStableCategory_qcoh (labelsActionFibre L e).deRham
  have := hD.quasicategory
  have := (isStableCategory_qcoh (spreadPrestack X BG (Labels.{u} n))).quasicategory
  have hF' := hAB.map fun _ _ => isSuspension_map ((preservesSmallColimits_iff _).1 hF _ fun _ =>
    inferInstance) fun _ => isZeroVertex_app_of_preservesSmallColimits hF hD.exists_zero
  have e₁ (M : (Prestack.QCoh (spreadPrestack X BG (Labels.{u} n)) : SSet.{u + 1}) _⦋0⦌) :
      toSkeleton ((toSheafColours _).obj (𝒦.obj ((toSheafColours _).obj (hoObj M)))) =
        sheafClass ((C ≫ chainSheaves hG e).app _ M) :=
    toSkeleton_eq_toSkeleton_iff.2 ⟨(toSheafColours _).mapIso (i.app (hoObj M))⟩
  exact (congrArg₂ (IsActionKernelClass S hG e) (key hAB).symm ((e₁ B).trans ((key hF').symm.trans
    (congrArg (· * _) (e₁ A).symm)))).mp hB'

end MainEquivalence

end
