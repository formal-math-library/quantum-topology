import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.LosingKernels
import Canon.Lemmas.MainEquivalence.Parabolic.LargerPoles
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.SummedClasses

/-!
# Kernels of all representations of one degree

Representations of one degree are sums of irreducible ones, so the kernels by which their colours
act vanish where those of the irreducible ones do.  If the highest weights of the irreducible ones
have values of at most the degree at a weight of the group, the kernels have poles of at most this
order in its irreducible representation with this highest weight.

## Main results

* `MainEquivalence.vanishesAt_of_degree`: the points where the kernels vanish.
* `MainEquivalence.hasKernelPoles_of_degree`: their poles.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra DerivedGeometry Opposite LanglandsStatement
  LanglandsSpectral LanglandsTheory SSet SatakeTheory TensorCat SatakeTheory.MainEquivalence
  SatakeTheory.CoarseFunctor ClassicalLanglands
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open LanglandsTheory.RanTuples (Labels)
open SatakeTheory.Tori (entryValue)

namespace MainEquivalence

attribute [local instance] additiveColours

section Vanishing

variable {k H A : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {s : ℕ} {e : Fin 1 → Fin s} {B : Prestack k}
  [CommRing A] [HopfAlgebra k A] {ψ : A →ₐc[k] AddMonoidAlgebra k ℤ} {w : ℕ}
  [IsLocallyFinite k (FDComod.{u, u} k A)] [IsSemisimple (FDComod.{u, u} k A)]
  {V : (levelRepresentations ψ).FullSubcategoryᵒᵖ ⥤ sheafColours B} [V.Additive]
  {𝒦 : sheafColours (spreadPrestack X B (Labels.{u} 0)) ⥤
    StableHomotopy (isStableCategory_qcoh (labelsActionFibre L e).deRham)} [𝒦.Additive]

/-- **The kernels of representations of one degree** vanish where those of the irreducible ones
do. -/
theorem vanishesAt_of_degree {a : (labelsActionFibre L e).obj}
    (ha : IsField ((labelsActionFibre L e).p.obj a))
    (h : ∀ U : (ofDegreeProperty (boundedRepresentations ψ) w).FullSubcategory, Simple U.obj →
      VanishesAt (toSkeleton ((toSheafColours _).obj (𝒦.obj ((colourPullback (entryValue X B
        ⟨0⟩)).obj (V.obj (op ((degreeInclusion _ w ⋙ ofBounded ψ).obj U))))))) a)
    (U : (ofDegreeProperty (boundedRepresentations ψ) w).FullSubcategory) :
    VanishesAt (toSkeleton ((toSheafColours _).obj (𝒦.obj ((colourPullback (entryValue X B
      ⟨0⟩)).obj (V.obj (op ((degreeInclusion _ w ⋙ ofBounded ψ).obj U))))))) a := by
  have := additive_colourPullback (entryValue X B (⟨0⟩ : Labels.{u} 0))
  let K : (levelRepresentations ψ).FullSubcategoryᵒᵖ ⥤
      StableHomotopy (isStableCategory_qcoh (labelsActionFibre L e).deRham) :=
    V ⋙ colourPullback (entryValue X B ⟨0⟩) ⋙ 𝒦
  let E : (ofDegreeProperty (boundedRepresentations ψ) w).FullSubcategory ⥤
      (levelRepresentations ψ).FullSubcategory := degreeInclusion _ w ⋙ ofBounded ψ
  have : E.Additive := ⟨rfl⟩
  obtain ⟨n, N, i, p, hN, hs⟩ := exists_sum_of_simple_op (k := k)
    (fun i r => ofDegreeProperty_of_retract i r) (F := E.op ⋙ K) U
  exact vanishesAt_of_sum ha i p hs fun j => h (N j) (hN j)

end Vanishing

variable {k H Λ A Ad : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {s : ℕ} {e : Fin 1 → Fin s} {B : Prestack k}
  [CommRing A] [HopfAlgebra k A] {ψ : A →ₐc[k] AddMonoidAlgebra k ℤ} {w : ℕ}
  [IsLocallyFinite k (FDComod.{u, u} k A)] [IsSemisimple (FDComod.{u, u} k A)]
  {V : (levelRepresentations ψ).FullSubcategoryᵒᵖ ⥤ sheafColours B} [V.Additive]
  {𝒦 : sheafColours (spreadPrestack X B (Labels.{u} 0)) ⥤
    StableHomotopy (isStableCategory_qcoh (labelsActionFibre L e).deRham)} [𝒦.Additive]
  [CommRing Ad] [HopfAlgebra k Ad] [Algebra.FiniteType k Ad]
  [ConnectedSpace (PrimeSpectrum Ad)] (hH : IsReductive k H) (hAd : IsReductive k Ad)
  {P : Pinning k H Λ} {Pd : Pinning k Ad (Module.Dual ℤ Λ)} (hdual : P.IsDual Pd)
  {η : classifyingPoints k Ad ⟶ B.obj} (hη : IsClassifyingStack k Ad η)
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {S : representationFamily X B ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
  {hp : S ≫ automorphicFamily.proj k H X = representationFamily.proj X B}
  (h𝒦 : IsActionKernel hp hG e 𝒦) {G : _} (hR : IsRealisation η G)

include hH hAd hdual hη hL hS h𝒦

/-- **The kernels of representations of one degree** have poles of at most this order. -/
theorem hasKernelPoles_of_degree {ξ : Λ} {W : FDComod.{u, u} k H} [Simple W]
    (hW : P.toBorelTorus.IsHighestWeight W ξ) {m : ℕ} (b : Module.Basis (Fin m) k W)
    (h : ∀ U : (ofDegreeProperty (boundedRepresentations ψ) w).FullSubcategory, Simple U.obj →
      ∃ (V₀ : FDComod.{u, u} k Ad) (ν : Module.Dual ℤ Λ), Simple V₀ ∧ Pd.IsHighestWeight V₀ ν ∧
        ν ξ ≤ w ∧ Nonempty (V.obj (op ((degreeInclusion _ w ⋙ ofBounded ψ).obj U)) ≅
          hR.sheaves.obj V₀))
    (U : (ofDegreeProperty (boundedRepresentations ψ) w).FullSubcategory) :
    HasKernelPoles (fun j ↦ ∑ i with e i = j, (w : ℤ)) (FDComod.coeff W b)
      (toSkeleton ((toSheafColours _).obj (𝒦.obj ((colourPullback (entryValue X B ⟨0⟩)).obj
        (V.obj (op ((degreeInclusion _ w ⋙ ofBounded ψ).obj U))))))) := by
  intro Y hY hf v y hy
  by_contra hc
  refine hf (vanishesAt_of_degree hY (fun U' hU' => by_contra fun hf' => hc ?_) U)
  obtain ⟨V₀, ν, _, hν, hw, ⟨i⟩⟩ := h U' hU'
  have hk : IsHighestKernel Pd.toBorelTorus η S hG e (fun _ => ν) (toSkeleton
      ((toSheafColours _).obj (𝒦.obj ((colourPullback (entryValue X B ⟨0⟩)).obj
        (V.obj (op ((degreeInclusion _ w ⋙ ofBounded ψ).obj U'))))))) := by
    refine ⟨fun _ => toSkeleton (V.obj (op ((degreeInclusion _ w ⋙ ofBounded ψ).obj U'))),
      fun _ => ⟨V₀, inferInstance, hν,
        Prestack.toSkeleton_eq_toSkeleton_iff.2 ⟨i⟩ ▸ hR.isRepresentationClass_sheaves V₀⟩, ?_⟩
    rw [Fin.prod_univ_one, ← Tori.toSkeleton_colourPullback]
    exact h𝒦.isActionKernelClass hL _
  exact (hk.hasKernelPoles hH hAd hdual hη hS hW (FDComod.isComatrix_coeff W b)
    (fun a c ↦ ⟨b.coord a, b c, rfl⟩) hY hf' hy).mono fun _ => Finset.sum_le_sum fun _ _ => hw

end MainEquivalence

end
