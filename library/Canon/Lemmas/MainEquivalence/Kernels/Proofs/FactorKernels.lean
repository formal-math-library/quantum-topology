import Canon.Lemmas.MainEquivalence.Hecke.Proofs.TotalColours
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ShiftedKernels
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.EmbeddedClasses

/-!
# Kernels of colours with a shift

A colour acts on bundles with a kernel.  The kernel of the product of the colour with a shift from
the point is the product of the kernel with this shift.  So both vanish at the same chains.

## Main results

* `MainEquivalence.IsActionKernel.toSkeleton_withFactor`: the kernel.
* `MainEquivalence.IsActionKernel.vanishesAt_withFactor_iff`: where it vanishes.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra DerivedGeometry Opposite InfinityCat
  MonoidalCategory LanglandsStatement LanglandsSpectral LanglandsTheory SSet SatakeTheory
  SatakeTheory.MainEquivalence ClassicalLanglands
open DerivedGeometry.Prestack (isStableCategory_qcoh toPoint point)
open LanglandsTheory.RanTuples (Labels)

namespace MainEquivalence.IsActionKernel

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {L : StackLine (bunStack X (hopfGroup k H))} {B : Prestack k}
  (hH : IsReductive k H) {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {S : representationFamily X B ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hp : S ≫ automorphicFamily.proj k H X = representationFamily.proj X B} {n s : ℕ}
  {e : Fin (n + 1) → Fin s} {𝒦 : sheafColours (spreadPrestack X B (Labels.{u} n)) ⥤
    StableHomotopy (isStableCategory_qcoh (labelsActionFibre L e).deRham)}

include hH

/-- **The kernel of a colour with a shift** is the shift of the kernel. -/
theorem toSkeleton_withFactor (hS : PreservesValuesAndColimits (representationFamily.proj X B)
      (automorphicFamily.proj k H X) S) (h𝒦 : IsActionKernel hp hG e 𝒦)
    {J : sheafColours (point k)} {w : ℤ}
    (hJ : ∀ (Y : Prestack k) (M N : Prestack.qcohHo.obj (op Y)),
      IsShift (Prestack.QCoh Y : SSet.{u + 1}) w M.as.as N.as.as →
        Nonempty ((toSheafColours Y).obj M ⊗ (colourPullback (toPoint Y)).obj J ≅
          (toSheafColours Y).obj N)) (M : sheafColours (spreadPrestack X B (Labels.{u} n))) :
    toSkeleton ((toSheafColours (labelsActionFibre L e).deRham).obj
        (𝒦.obj (LabelWord.withFactor J M))) =
      toSkeleton ((toSheafColours (labelsActionFibre L e).deRham).obj (𝒦.obj M)) *
        Prestack.pullbackClass (toPoint (labelsActionFibre L e).deRham) (toSkeleton J) := by
  have hL := (leftFibrations_chains (X := X) hH).1
  have h := (h𝒦.isActionKernelClass hL M).mul_toPoint hH hS hJ
  rw [← Tori.toSkeleton_colourPullback (toPoint (spreadPrestack X B _)),
    ← Skeleton.toSkeleton_tensorObj] at h
  exact (h𝒦.isActionKernelClass hL _).unique hp hL h

/-- **The kernels of colours with a shift** vanish where those of the colours do. -/
theorem vanishesAt_withFactor_iff {A Λ : Type u} [CommRing A] [HopfAlgebra k A] [AddCommGroup Λ]
    [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : Pinning k H Λ} {Pd : Pinning k A (Module.Dual ℤ Λ)}
    {η : classifyingPoints k A ⟶ B.obj} (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
    (h𝒦 : IsActionKernel hp hG e 𝒦) {J : Discrete ℕ ⥤ sheafColours (point k)}
    (hJ : ∀ n, ∃ E, Nonempty (E ⊗ J.obj n ≅ 𝟙_ _))
    (hJ' : ∀ (Y : Prestack k) (n : ℕ) (M N : Prestack.qcohHo.obj (op Y)),
      IsShift (Prestack.QCoh Y : SSet.{u + 1}) n M.as.as N.as.as →
        Nonempty ((toSheafColours Y).obj M ⊗ (colourPullback (toPoint Y)).obj (J.obj ⟨n⟩) ≅
          (toSheafColours Y).obj N)) (w : ℕ)
    (M : sheafColours (spreadPrestack X B (Labels.{u} n))) {q : (labelsActionFibre L e).obj} :
    VanishesAt (toSkeleton ((toSheafColours _).obj
        (𝒦.obj (LabelWord.withFactor (J.obj ⟨w⟩) M)))) q ↔
      VanishesAt (toSkeleton ((toSheafColours _).obj (𝒦.obj M))) q := by
  obtain ⟨E, ⟨l⟩⟩ := hJ ⟨w⟩
  have h₁ := h𝒦.toSkeleton_withFactor hH hS.1 (fun Y => hJ' Y w) M
  let g := Prestack.pullbackClass (toPoint (labelsActionFibre L e).deRham)
  have hE : g (toSkeleton (J.obj ⟨w⟩)) * g (toSkeleton E) = 1 := by
    rw [← map_mul, mul_comm, ← Skeleton.toSkeleton_tensorObj,
      Prestack.toSkeleton_eq_toSkeleton_iff.2 ⟨l⟩]
    exact map_one g
  refine ⟨fun h => ?_, fun h => h₁ ▸ h.mul _⟩
  exact ((congrArg (· * g (toSkeleton E)) h₁).trans ((mul_assoc _ _ _).trans
    ((congrArg (_ * ·) hE).trans (mul_one _)))) ▸ h.mul (g (toSkeleton E))

end MainEquivalence.IsActionKernel

end
