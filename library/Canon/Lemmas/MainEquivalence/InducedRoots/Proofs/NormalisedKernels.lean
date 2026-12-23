import Canon.Lemmas.MainEquivalence.Kernels.NormalisedMaps
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.RepresentationMaps

/-!
# Normalised maps from the kernels of highest parts

Let `M` be a reductive group, and let the largest parts of the values of a functor on graded
representations be the kernels of the duals of their highest parts, which are representations of the
dual group of `M`.  Then the inclusions of these parts can be chosen to respect products.

## Main result

* `MainEquivalence.exists_normalisedKernelMaps`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory HopfAlgebra DerivedGeometry Opposite
  InfinityCat LanglandsStatement LanglandsSpectral LanglandsTheory SSet SatakeTheory FDComod
  SatakeTheory.MainEquivalence SatakeTheory.Tori SatakeTheory.CoarseFunctor Functor.LaxMonoidal
open ClassicalLanglands hiding schemePrestack
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open LanglandsTheory.RanTuples (Labels)
open SatakeTheory.Parabolic

namespace MainEquivalence

attribute [local instance] quasicategory_dgAlgebra additiveColours Functor.monoidalOp

variable {k H' Λ A A' Q : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H']
  [HopfAlgebra k H'] [Algebra.FiniteType k H'] [ConnectedSpace (PrimeSpectrum H')]
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [ConnectedSpace (PrimeSpectrum A)] [CommRing A'] [HopfAlgebra k A']
  [ConnectedSpace (PrimeSpectrum A')] [CommRing Q] [HopfAlgebra k Q]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH' : IsReductive k H') {P' : Pinning k H' Λ}
  -- the dual groups
  (hA : IsReductive k A) (hA' : IsReductive k A') {T : BorelTorus k A (Module.Dual ℤ Λ)}
  {Pd' : Pinning k A' (Module.Dual ℤ Λ)} {l : Module.Dual ℤ Λ →+ ℤ}
  (hl₀ : ∀ ν, T.IsDominantWeight ν → 0 ≤ l ν)
  {π : A →ₐc[k] Q} {ι : Q →ₐc[k] A'} {ρ : A' →ₐc[k] Q} {ζ : A' →ₐc[k] AddMonoidAlgebra k ℤ}
  (hD : IsLeviDatum T.torus l π ι ρ ζ)
  (D : HighestPart ((AddMonoidAlgebra.mapDomainBialgHom k l).comp T.torus) (ι.comp π))
  (hdual' : P'.IsDual Pd') {BM : Prestack k} {η' : classifyingPoints k A' ⟶ BM.obj}
  (hη' : IsClassifyingStack k A' η') (θ : CanonicalSquareRoot X.hom)
  {S' : representationFamily X BM ⟶ (automorphicFamily k H' X : SSet.{u + 1})}
  (hS' : IsSatakeMap P'.toBorelTorus Pd'.toBorelTorus η' S')
  -- the kernels
  {L' : StackLine (bunStack X (hopfGroup k H'))} {χ' : RatioFamily.{u, u + 1} L'}
  {hχ' : IsDetRatio χ'} {hG' : leftFibrations (nerveMap (HeckeChain.toBase χ' hχ'))}
  (hL' : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H') (X := X))))
  {𝒦' : sheafColours (spreadPrestack X BM (Labels.{u} 0)) ⥤
    StableHomotopy (isStableCategory_qcoh (labelsActionFibre L' (id : Fin (0 + 1) → _)).deRham)}
  (h𝒦' : IsActionKernel hS'.1.choose hG' id 𝒦') {m : ValueTensor 𝒦'}
  {G' : _} (hR' : IsRealisation η' G') {V : (FDComod.{u, u} k A')ᵒᵖ ⥤ sheafColours BM} [V.Monoidal]
  (hV : DualPairing hR'.sheaves V)
  -- a function that cuts out the open cell
  {d : A} {g : GroupLike k (ParabolicFunctions T.torus l)} (hd : IsCellFunction T.torus l d g)
  (hg : IsGroupLikeElem k (ι (π d)))
  -- the largest parts
  {K : (boundedRepresentations
    ((AddMonoidAlgebra.mapDomainBialgHom k l).comp T.torus)).FullSubcategoryᵒᵖ ⥤
      StableHomotopy (isStableCategory_qcoh (labelsActionFibre L' (id : Fin (0 + 1) → _)).deRham)}
  {p : (m.comap (V ⋙ colourPullback (entryValue X BM (⟨0⟩ : Labels.{u} 0)))).CrossTensor K}
  (t : ValueTensor.LargestParts p) (a : (ofBounded _ ⋙ D.functor).op ⋙
    (V ⋙ colourPullback (entryValue X BM (⟨0⟩ : Labels.{u} 0))) ⋙ 𝒦' ≅ t.functor)

include hH' hA hA' hl₀ hD hdual' hη' θ hS' hL' h𝒦' hR' hV hd a in
/-- **Normalised maps from the kernels of highest parts.** -/
theorem exists_normalisedKernelMaps {p₁ : (boundedRepresentations
      ((AddMonoidAlgebra.mapDomainBialgHom k l).comp T.torus)).FullSubcategory}
    (h₁ : 0 < p₁.obj.1.as) (e₁ : (ofBounded _ ⋙ D.functor).obj p₁ ≅ characterObj _ hg) :
    ∃ κ : (ofBounded _ ⋙ D.functor).op ⋙
        (V ⋙ colourPullback (entryValue X BM (⟨0⟩ : Labels.{u} 0))) ⋙ 𝒦' ⟶ K,
      (∀ q, ∃ x : 𝒦'.obj _ ≅ 𝒦'.obj _, κ.app q = x.hom ≫ a.hom.app q ≫ t.incl q) ∧
      (∀ q, p.tensor (κ.app (op p₁)) (κ.app q) =
        ((V ⋙ colourPullback (entryValue X BM (⟨0⟩ : Labels.{u} 0))) ⋙ 𝒦').map
          (μ (ofBounded _ ⋙ D.functor).op (op p₁) q) ≫ κ.app (op p₁ ⊗ q)) ∧
      ∃ P : ObjectProperty (boundedRepresentations
          ((AddMonoidAlgebra.mapDomainBialgHom k l).comp T.torus)).FullSubcategoryᵒᵖ, P (𝟙_ _) ∧
        ∀ q q', Simple ((ofBounded _ ⋙ D.functor).obj q) ∨
            IsZero ((ofBounded _ ⋙ D.functor).obj q) → P q' →
          P (op q ⊗ q') ∧ ∃ x : 𝒦'.obj _ ≅ 𝒦'.obj _,
            p.tensor (x.hom ≫ κ.app (op q)) (κ.app q') =
              ((V ⋙ colourPullback (entryValue X BM (⟨0⟩ : Labels.{u} 0))) ⋙ 𝒦').map
                (μ (ofBounded _ ⋙ D.functor).op (op q) q') ≫ κ.app (op q ⊗ q') := by
  have : Algebra.Smooth k A' := hA'.1
  have : MonoidalPreadditive (sheafColours BM) := monoidalPreadditive_colours _
  have := hR'.additive_sheaves
  have : V.Additive := hV.areDual.additive
  have : (colourPullback (entryValue X BM (⟨0⟩ : Labels.{u} 0))).Additive :=
    additive_colourPullback _
  have : 𝒦'.Additive := h𝒦'.additive hH' hS'.1
  obtain ⟨B, ⟨v⟩⟩ := exists_pointValues_kernels hL' hH' θ hA' hdual' hη' hS' h𝒦' m hR' hV
  exact HighestPart.exists_normalisedMaps hA hl₀ hD D hd hg v t a h₁ e₁

end MainEquivalence

end
