import Canon.Lemmas.SatakeTheory.Existence.KernelTensor
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.ActionSums

/-!
# Tensoring with a kernel preserves colimits

## Main results

* `SatakeTheory.preservesSmallColimits_fibreMap_kernelTensor`
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory InfinityCat DerivedGeometry LanglandsStatement LanglandsSpectral
  LanglandsTheory

noncomputable section

namespace SatakeTheory

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {V : Over (operationTuples X).left} (τ : PointwiseTensor (moduleFamilyProj k))
  (K : nerve FactorisationOperad.{u + 1} ⟶ middleSheaves k H V)
  (hK : K ≫ middleSheaves.proj k H V = 𝟙 _) [InnerFibration (spaceSheaves.proj V)]
  [InnerFibration (middleSheaves.proj k H V)]

/-- **Tensoring with a kernel preserves small colimits** over every tuple. -/
theorem preservesSmallColimits_fibreMap_kernelTensor
    (hM : leftFibrations (lift (middleSpace.toOperation k H V) (middleSpace.toAlgebras k H V)))
    (Y : FactorisationOperad.{u + 1}) :
    SSet.PreservesSmallColimits.{u} (fibreMap (kernelTensor V H τ K hK)
      (kernelTensor_proj V H τ K hK) (nerveEquiv.symm Y)) := by
  let s : (nerve FactorisationOperad.{u + 1}) _⦋0⦌ := nerveEquiv.symm Y
  have := quasicategory_fibre (spaceSheaves.proj V) s
  have := quasicategory_fibre (middleSheaves.proj k H V) s
  let b : (fibre (middleSheaves.proj k H V) s : SSet.{u + 1}) _⦋0⦌ :=
    ⟨K.app _ s, (vertex_mem_fibre_iff _ _ _).2 (ConcreteCategory.congr_hom
      (NatTrans.congr_app hK _) s)⟩
  have h : fibreMap (kernelTensor V H τ K hK) (kernelTensor_proj V H τ K hK) s ≫ Subcomplex.ι _ =
      lift (fibreMap (middleSheaves.fromSpace k H V) (middleSheaves.fromSpace_proj k H V) s)
        (SSet.const b) ≫ fibrePair _ _ s ≫ sheafTensor _ _ τ := by
    have e : lift (fibreMap (middleSheaves.fromSpace k H V) (middleSheaves.fromSpace_proj k H V) s)
        (SSet.const b) ≫ fibrePair _ _ s = Subcomplex.ι _ ≫ kernelPair V H K hK := by
      refine pullback.hom_ext ?_ ?_
      · rw [kernelPair, fibrePair]
        simp only [Category.assoc, pullback.lift_fst, lift_fst_assoc]
        rfl
      · rw [kernelPair, fibrePair]
        simp only [Category.assoc, pullback.lift_snd, lift_snd_assoc]
        exact (SSet.const_comp b _).trans (((congrArg (· ≫ K) (fibre_ι_comp
          (spaceSheaves.proj V) s)).trans (SSet.const_comp s K)).symm.trans (Category.assoc _ _ _))
    rw [← Category.assoc, e]
    rfl
  refine (preservesSmallColimits_iff.{u} _).2 fun S hS D d hD => ?_
  refine isColimitCocone_sheafTensor hM τ h hS hD.1 0 ?_ fun j hj => ?_
  · exact (preservesSmallColimits_iff.{u} _).1 (preservesSmallColimits_fibreMap_fromSpace s) _
      hS D d hD
  · obtain rfl : j = 1 := by omega
    exact (congrArg HasInvertibleLegs (SSet.comp_const D b)).mpr (HasInvertibleLegs.const _)

end SatakeTheory

end
