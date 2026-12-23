import Canon.Lemmas.LanglandsTheory.Sections.CoCartesianValues
import Canon.Lemmas.SatakeTheory.Existence.KernelTensor
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.MiddleFamily
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.TensorEdges
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.Fibration

/-!
# Tensoring with a kernel keeps coCartesian edges where the kernel does

On the points of a left fibration with universal pushes coCartesian edges of sheaves have universal
values.  So tensoring with a kernel carries a coCartesian edge of the sheaves on the tuples with a
bundle for each class of labels to a coCartesian edge as soon as the kernel has one over its image.

## Main results

* `SatakeTheory.isCoCartesianEdge_kernelTensor`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet
  LanglandsSpectral LanglandsTheory

noncomputable section

namespace SatakeTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H) (W : Prestack k) (τ : PointwiseTensor (moduleFamilyProj k))
  (K : nerve FactorisationOperad.{u + 1} ⟶ middleSheaves k H (spectralSpace X W))
  (hK : K ≫ middleSheaves.proj k H (spectralSpace X W) = 𝟙 _)

include hH in
/-- **Tensoring with a kernel keeps coCartesian edges** over whose images the kernel is
coCartesian. -/
theorem isCoCartesianEdge_kernelTensor {e : (spaceSheaves (spectralSpace X W)) _⦋1⦌}
    (he : IsCoCartesianEdge (spaceSheaves.proj (spectralSpace X W)) e)
    (hKe : IsCoCartesianEdge (middleSheaves.proj k H (spectralSpace X W))
      (K.app _ ((spaceSheaves.proj (spectralSpace X W)).app _ e))) :
    IsCoCartesianEdge (middleSheaves.proj k H (spectralSpace X W))
      ((kernelTensor (spectralSpace X W) H τ K hK).app _ e) := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have hM := leftFibrations_dgLift
    (leftFibrations_middleSpace W (leftFibrations_chains (X := X) hH).1)
  refine (isCoCartesianEdge_iff_isLocallyCoCartesianEdge (isCoCartesianFibration_middleSheaves hH W)
    _).2 (isLocallyCoCartesianEdge_of_fillsHornsOverEdge (fillsHornsOverEdge_of_isUniversalEdge hM
      (isUniversalEdge_tensor hm τ hM ((kernelPair (spectralSpace X W) H K hK).app _ e)
        (fun c => exists_keepsProjection_middleSpace hH W _ c) ?_ ?_)))
  · have e₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst _ _ _ :
      kernelPair (spectralSpace X W) H K hK ≫ pullback.fst _ _ = _) (op ⦋1⦌)) e
    exact Eq.mpr (congrArg (fun x => ∀ a, IsCoCartesianEdge (moduleFamilyProj k)
      (x.2.1.app (op ⦋1⦌) a)) e₁) fun a =>
        Sections.isCoCartesianEdge_values_of_isCoCartesianEdge hm
          (leftFibrations_spectralPoints X W) (liftsAlongOutputs_spectralPoints X W)
          (hasPartitionExtensions_moduleFamilyProj k) he _
  · have e₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd _ _ _ :
      kernelPair (spectralSpace X W) H K hK ≫ pullback.snd _ _ = _) (op ⦋1⦌)) e
    exact Eq.mpr (congrArg (IsUniversalEdge _ _ (moduleFamilyProj k)) e₂)
      (isUniversalEdge_of_isCoCartesianEdge hM (hasUniversalPushes_middleSheaves hH W _) hKe)

end SatakeTheory

end
