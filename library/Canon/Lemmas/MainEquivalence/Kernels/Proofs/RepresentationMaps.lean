import Canon.Lemmas.MainEquivalence.Deformations.Proofs.LinearSheaves
import Canon.Lemmas.MainEquivalence.Kernels.OppositeValues
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.LinearActionKernels
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.MapsFromUnit
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.UnitKernelFunctions
import Canon.Lemmas.MainEquivalence.Reducible.DualMaps

/-!
# Maps between the kernels of representations

The maps between the kernels by which the duals of representations act are the families of maps of
the representations, over the set of the values of the endomorphisms of the unit kernel.

## Main result

* `MainEquivalence.exists_pointValues_kernels`
-/

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra SSet LanglandsStatement
  DerivedGeometry SatakeTheory SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence SatakeTheory.Tori
  InfinityCat LanglandsSpectral MonoidalCategory Opposite
open DerivedGeometry.Prestack (isStableCategory_qcoh sheafClass)
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace MainEquivalence

attribute [local instance] quasicategory_dgAlgebra additiveColours

/-- The class of a sheaf at the only label. -/
private theorem toSkeleton_eq_spreadClass {k : Type u} [Field k] [CharZero k]
    {X : Over (Spec (CommRingCat.of k))} {B : Prestack k} (M : sheafColours B) :
    toSkeleton ((colourPullback (entryValue X B (⟨0⟩ : Labels.{u} 0))).obj M) =
      spreadClass X fun _ : Labels.{u} 0 => toSkeleton M := by
  have : Subsingleton (Labels.{u} 0) := inferInstanceAs (Subsingleton (ULift (Fin 1)))
  rw [spreadClass, Fintype.prod_subsingleton _ (⟨0⟩ : Labels.{u} 0)]
  exact Tori.toSkeleton_colourPullback _ _

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : IsReductive k H) {A : Type u} [CommRing A] [HopfAlgebra k A]
  [ConnectedSpace (PrimeSpectrum A)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : Pinning k H Λ} {Pd : Pinning k A (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k A ⟶ BG.obj}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (θ : CanonicalSquareRoot X.hom) (hA : IsReductive k A) (hdual : P.IsDual Pd)
  (hη : IsClassifyingStack k A η) (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
  {𝒦 : sheafColours (spreadPrestack X BG (Labels.{u} 0)) ⥤
    StableHomotopy (isStableCategory_qcoh (labelsActionFibre L (id : Fin (0 + 1) → _)).deRham)}
  (h𝒦 : IsActionKernel hS.1.choose hG id 𝒦) (m : ValueTensor 𝒦)
  -- the duals of representations
  {G : _} (hR : IsRealisation η G) {V : (FDComod.{u, u} k A)ᵒᵖ ⥤ sheafColours BG} [V.Monoidal]
  (hV : DualPairing hR.sheaves V)

include hL h𝒦 in
omit [ConnectedSpace (PrimeSpectrum H)] [ConnectedSpace (PrimeSpectrum A)] in
/-- The kernel of the trivial representation is that of the unit. -/
theorem isActionKernelClass_unit : IsActionKernelClass S hG id 1 (sheafClass (𝒦.obj
    ((V ⋙ colourPullback (entryValue X BG (⟨0⟩ : Labels.{u} 0))).obj (op (𝟙_ _)))).as.as) :=
  have h : toSkeleton ((V ⋙ colourPullback (entryValue X BG (⟨0⟩ : Labels.{u} 0))).obj
      (op (𝟙_ _))) = 1 :=
    CategoryTheory.toSkeleton_eq_toSkeleton_iff.2 ⟨(Functor.Monoidal.εIso _).symm⟩
  h ▸ h𝒦.isActionKernelClass hL _

include hL hH θ hA hdual hη hS h𝒦 hV

/-- **The kernel of the trivial representation** has no maps to those of the other irreducible
representations. -/
theorem eq_zero_of_simple {U : FDComod.{u, u} k A} [Simple U] (hU : IsEmpty (U ≅ 𝟙_ _))
    (f : (V ⋙ colourPullback (entryValue X BG (⟨0⟩ : Labels.{u} 0)) ⋙ 𝒦).obj (op (𝟙_ _)) ⟶
      (V ⋙ colourPullback (entryValue X BG (⟨0⟩ : Labels.{u} 0)) ⋙ 𝒦).obj (op U)) : f = 0 := by
  let _ : HasRightDual U := (FDComod.nonempty_hasRightDual U).some
  let U' : FDComod.{u, u} k A := Uᘁ
  have : Simple U' := simple_rightDual hA.isSemisimple_comod (V := U)
  have hU' : IsEmpty (U' ≅ 𝟙_ _) :=
    ⟨fun i => hU.false (leftDualIso (exactPairingCongrRight i.symm) exactPairingUnit)⟩
  let _ := BraidedCategory.exactPairing_swap U U'
  have hc : toSkeleton (hR.sheaves.obj U') = toSkeleton (V.obj (op U)) :=
    CategoryTheory.toSkeleton_eq_toSkeleton_iff.2
      ⟨leftDualIso (Functor.Monoidal.mapExactPairing hR.sheaves U' U) (hV.exact U)⟩
  exact eq_zero_of_isActionKernelClass hL hH θ hA hdual hη hS (V := fun _ => U')
    (i₀ := (⟨0⟩ : Labels.{u} 0)) hU' (fun _ => hc ▸ hR.isRepresentationClass_sheaves U')
      Function.injective_id (isActionKernelClass_unit hL hS h𝒦)
        (toSkeleton_eq_spreadClass (V.obj (op U)) ▸ h𝒦.isActionKernelClass hL _) f

/-- **Maps between the kernels of representations** are families of maps of the representations. -/
theorem exists_pointValues_kernels :
    ∃ B : Type (u + 1), Nonempty (PointValues
      (m.comap (V ⋙ colourPullback (entryValue X BG (⟨0⟩ : Labels.{u} 0)))).op.toValues B) := by
  have : Algebra.Smooth k A := hA.1
  have : TensorCat.IsLocallyFinite k (FDComod.{u, u} k A) :=
    { abelian := ⟨inferInstance, rfl⟩
      finite_hom := fun M N => inferInstanceAs (Module.Finite k (FDComod.homSubmodule M N))
      hasFiniteLength := FDComod.hasFiniteLength }
  have : TensorCat.IsSemisimple (FDComod.{u, u} k A) :=
    ⟨fun N => (hA.isActSemisimple N).isSemisimpleObject⟩
  have : Simple (𝟙_ (FDComod.{u, u} k A)) :=
    FDComod.simple_of_finrank_eq_one _ FDComod.finrank_tensorUnit
  have : MonoidalPreadditive (sheafColours BG) := monoidalPreadditive_colours _
  have := hR.additive_sheaves
  have : V.Additive := hV.areDual.additive
  have : (colourPullback (entryValue X BG (⟨0⟩ : Labels.{u} 0))).Additive :=
    additive_colourPullback _
  have : 𝒦.Additive := h𝒦.additive hH hS.1
  obtain ⟨B, ⟨φ⟩⟩ := IsActionKernelClass.exists_algEquiv_end hL hH hS
    (isActionKernelClass_unit hL hS h𝒦 (V := V))
  refine ⟨B, exists_pointValues_op (m.comap _) (fun U => ?_)
    (fun U _ hU => eq_zero_of_simple hL hH θ hA hdual hη hS h𝒦 hR hV hU) φ.toRingEquiv
      fun c b => ?_⟩
  · obtain ⟨r⟩ := FDComod.nonempty_hasRightDual U
    exact ⟨r.rightDual, ⟨r.exact⟩⟩
  · have h : 𝒦.map ((V ⋙ colourPullback (entryValue X BG (⟨0⟩ : Labels.{u} 0))).map
        (c • 𝟙 (𝟙_ (FDComod.{u, u} k A))).op) = c • 𝟙 _ :=
      (congrArg 𝒦.map ((congrArg (colourPullback _).map (hV.areDual.map_center
        (fun _ _ => colourScalar_whiskerRight _ _ c) (hR.map_smul_id _ c))).trans
          (colourPullback_map_colourScalar _ _ c))).trans (h𝒦.map_colourScalar hH hS.1 hS.2.1 _ c)
    refine (congrFun ((congrArg φ h).trans (map_smul φ c 1)) b).trans ?_
    rw [map_one]
    exact mul_one c

end MainEquivalence

end
