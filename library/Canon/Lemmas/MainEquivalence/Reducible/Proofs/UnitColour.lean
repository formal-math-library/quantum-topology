import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.UnitBijective
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.AddedLabel
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.TensorSummands

/-!
# The structure sheaf as a colour

On the local systems of an affine group on a proper curve, the colour of the trivial representation
and of the delta crystal at a point is the structure sheaf.

## Main results

* `SatakeTheory.MainEquivalence.IsPushedClass.factorsFiniteSums`: homology of compact sheaves.
* `SatakeTheory.MainEquivalence.exists_isColour_structureSheaf`: the colour of a compact crystal.
* `SatakeTheory.MainEquivalence.isWeightColour_structureSheaf`: its weight.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet InfinityCat DerivedGeometry HopfAlgebra
  DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral SatakeTheory.CoarseFunctor
  SatakeTheory.Tori MonoidalCategory

open LanglandsTheory.RanTuples (Labels)
open Triangulated.CompactThick (factorsFiniteSums)
open scoped TensorProduct Simplicial

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- **Homology of compact sheaves is compact.** -/
theorem IsPushedClass.factorsFiniteSums {P S : Prestack k} {p : P ⟶ S}
    {x : (QCoh P : SSet.{u + 1}) _⦋0⦌} {y : (QCoh S : SSet.{u + 1}) _⦋0⦌}
    (h : IsPushedClass p (sheafClass x) (sheafClass y))
    (hx : factorsFiniteSums.{u} (StableHomotopy (isStableCategory_qcoh P)) (hoObj x)) :
    factorsFiniteSums.{u} (StableHomotopy (isStableCategory_qcoh S)) (hoObj y) := by
  obtain ⟨η, hη⟩ := isPushedClass_sheafClass_iff.1 h
  have hF := preservesSmallColimits_underlyingPullback_field p
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh S)
    (hD := isStableCategory_qcoh P) hF
  have := FurtherTheory.StableHomotopy.hasCoproducts (hC := isStableCategory_qcoh P)
    (isCocomplete_qcoh P)
  have := FurtherTheory.StableHomotopy.preservesCoproducts (hC := isStableCategory_qcoh S)
    (hD := isStableCategory_qcoh P) (isCocomplete_qcoh S) hF
  exact Functor.IsUniversalArrowTo.factorsFiniteSums (Q := StableHomotopy.map
    (isStableCategory_qcoh S) (isStableCategory_qcoh P) (underlyingPullback p)) hη hx

variable {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- **The structure sheaf is a colour** of a compact crystal with one label, the delta crystal at a
point. -/
theorem exists_isColour_structureSheaf (BL : Prestack k) (x : point k ⟶ schemeDeRham X) :
    ∃ N : StableHomotopy (isStableCategory_qcoh (tuplesDeRham X (Labels.{u} 0))),
      factorsFiniteSums.{u} _ N ∧ IsColour (universalMap X BL) (fun _ : Labels.{u} 0 => 1) N
        (hoObj (structureSheaf (localSystems X BL))) := by
  have := quasicategory_dgAlgebra k
  have : Unique (Labels.{u} 0) := inferInstanceAs (Unique (ULift (Fin 1)))
  obtain ⟨z, -⟩ := exists_withConstant_entryPoint (ι := Labels.{u} 0) x
  obtain ⟨D, hD⟩ := exists_isPushedClass (isUniversallyLeftAdjointable_toTuples X z) 1
  obtain ⟨n, rfl⟩ := exists_sheafClass_eq D
  have h := hD.mul_pullback (isUniversallyLeftAdjointable_toTuples X z)
    (leftFibrations_toTuples X z) (isPullback_toPoint_lift (Y := localSystems X BL) z) 1
  rw [← sheafClass_structureSheaf] at hD
  refine ⟨hoObj n, hD.factorsFiniteSums (factorsFiniteSums_structureSheaf
    (isPerfectArtinStack_pointPrestack k)), isColour_hoObj_iff.2 ?_⟩
  rw [map_one, map_one, mul_one, mul_one] at h
  rw [valuesClass, Finset.prod_congr rfl fun _ _ => map_one _, Finset.prod_const_one, one_mul,
    sheafClass_structureSheaf]
  refine h.comp_iff.1 ?_
  rw [Prestack.prod.lift_fst]
  exact isPushedClass_id _

/-- **The structure sheaf is a colour** of weight zero. -/
theorem isWeightColour_structureSheaf {B : Type u} [CommRing B] [HopfAlgebra k B] {BM : Prestack k}
    {ηM : classifyingPoints k B ⟶ BM.obj} (hηM : IsClassifyingStack k B ηM)
    (ζ : B →ₐc[k] AddMonoidAlgebra k ℤ) (x : point k ⟶ schemeDeRham X) :
    IsWeightColour X ηM ζ 0 (hoObj (structureSheaf (localSystems X BM))) := by
  have := quasicategory_dgAlgebra k
  have h₁ : IsRepresentationClass ηM (degreeZero (𝟙_ (FDComod.{u, u} k B))) 1 := by
    obtain ⟨c, hc, -⟩ := exists_isRepresentationClass hηM
    rw [← pow_zero (c (degreeZero (𝟙_ (FDComod.{u, u} k B))))]
    exact isRepresentationClass_tensorPow hηM (hc _) 0
  obtain ⟨N, -, hN⟩ := exists_isColour_structureSheaf BM x
  refine ⟨0, fun _ => 𝟙_ _, 0, fun _ => 1, N, fun _ => ⟨inferInstance, fun v => ?_, h₁⟩,
    by simp, hN⟩
  change (ζ : B →ₗ[k] AddMonoidAlgebra k ℤ).lTensor k (v ⊗ₜ 1) = _
  rw [LinearMap.lTensor_tmul]
  exact congrArg (v ⊗ₜ[k] ·) (map_one ζ)

end SatakeTheory.MainEquivalence

end
