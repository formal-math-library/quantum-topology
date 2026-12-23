import Canon.Lemmas.SatakeTheory.Existence.Assembly.Proofs.KernelSection
import Canon.Lemmas.SatakeTheory.Existence.Assembly.Proofs.OneStepKept
import Canon.Lemmas.SatakeTheory.Existence.Assembly.Proofs.RegularValues
import Canon.Lemmas.SatakeTheory.Existence.Assembly.Values.Proofs.ConvolvedGenerators
import Canon.Lemmas.SatakeTheory.Existence.Representations.SimpleSystem

/-!
# The functor of a kernel

Let `r` and `S` be monoidal functors on the representations of a connected reductive group with
classifying stack `W`: `r` gives the sheaves of the representations over one label on the spectral
space, and `S` crystals on the local Hecke spaces.  Tensoring with the kernel of both and pushing
forward to the local Hecke spaces keeps the operations, and takes `r V` to `S V`.

## Main results

* `SatakeTheory.preservesSmallColimits_fibreMap_comp`: small colimits on fibres.
* `SatakeTheory.keptGenerators_pushforward`: the operations are kept on generators.
* `SatakeTheory.keepsTransports_pushforward`: the operations are kept, and the values over one label.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  DerivedGeometry.Prestack DerivedGeometry.TrivialTorsors InfinityCat ClassicalLanglands
  LanglandsStatement SSet LanglandsSpectral LanglandsTheory FactorisationOperad TensorCat
open LanglandsTheory.UnitAssociative (steps)
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo)

noncomputable section

namespace SatakeTheory

/-- Small colimits on fibres are preserved by composites. -/
theorem preservesSmallColimits_fibreMap_comp {S A B D : SSet.{u + 1}} {p : A ⟶ S} {q : B ⟶ S}
    {r : D ⟶ S} {f : A ⟶ B} {g : B ⟶ D} (hf : f ≫ q = p) (hg : g ≫ r = q) (h : (f ≫ g) ≫ r = p)
    {s : S _⦋0⦌} (h₁ : SSet.PreservesSmallColimits.{u} (fibreMap f hf s))
    (h₂ : SSet.PreservesSmallColimits.{u} (fibreMap g hg s)) :
    SSet.PreservesSmallColimits.{u} (fibreMap (f ≫ g) h s) := by
  have e : fibreMap (f ≫ g) h s = fibreMap f hf s ≫ fibreMap g hg s := rfl
  exact e ▸ PresentableObj.preservesSmallColimits_comp h₁ h₂

variable {k H A : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [ConnectedSpace (PrimeSpectrum A)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H) (hA : HopfAlgebra.IsReductive k A) {W : Prestack k}
  {η : classifyingPoints k A ⟶ W.obj} (hη : IsClassifyingStack k A η)
  (τ : PointwiseTensor (moduleFamilyProj k))
  (K : nerve FactorisationOperad.{u + 1} ⟶ middleSheaves k H (spectralSpace X W))
  (hK : K ≫ middleSheaves.proj k H (spectralSpace X W) = 𝟙 _)
  (hKu : ∀ {Y Z : FactorisationOperad.{u + 1}} (f : Y ⟶ Z), (∃ c, IsSeparateAt Z c) →
    (∀ {x x' u}, GoesTo f x u → GoesTo f x' u → x.1 = x'.1) →
      (indexFunctor (middleSheaves.proj k H (spectralSpace X W))).IsStronglyCocartesian f
        ((nerveHoFunctor K).map f))
  {G : middleSheaves k H (spectralSpace X W) ⟶ localHeckeSheaves k H X}
  (hG' : IsRightAdjointOver (sheafFamily.proj _ _) (middleSheaves.proj k H (spectralSpace X W))
    (middleSheaves.fromChains k H (spectralSpace X W)) G)
  {𝒱 : ObjectProperty ((truncation 2).obj (spaceSheaves (spectralSpace X W))).HomotopyCategory}

include hH hA hη hKu hG' in
/-- **The operations are kept on generators.** -/
theorem keptGenerators_pushforward {R : SheafClasses W} (hR : SplitsProducts W R)
    (h𝒱 : ∀ v : (fibre (sheafFamily.proj (spectralSpace.toOperation X W)
      (spectralSpace.toAlgebras X W)) (nerveEquiv.symm (steps.{u + 1} 1)) : SSet.{u + 1}) _⦋0⦌,
    colourClass (leftFibrations_lift_spectralSpace X W) v (0 : Fin 1) =
      firstLabelClass X R (U := steps.{u + 1} 1) (a := (0 : Fin 1)) rfl → 𝒱 (hoObj v.1))
    (hj : ∀ ⦃d : FactorisationColour.{u + 1}⦄, d.isHecke = true → d.cluster = ⊥ → ∀ ⦃x⦄,
      HasStepsIn (indexFunctor (spaceSheaves.proj (spectralSpace X W))) 𝒱
        (steps (labelCount (single d))) x → KeepsAt
          (indexFunctor (spaceSheaves.proj (spectralSpace X W)))
          (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
            (automorphicPoints.toAlgebras k H X)))
          (mapHo (kernelTensor (spectralSpace X W) H τ K hK ≫ G)) (joinLabels (single d)) x)
    (hm : ∀ ⦃x⦄, HasStepsIn (indexFunctor (spaceSheaves.proj (spectralSpace X W))) 𝒱 (steps 2) x →
      KeepsAt (indexFunctor (spaceSheaves.proj (spectralSpace X W)))
        (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
          (automorphicPoints.toAlgebras k H X)))
        (mapHo (kernelTensor (spectralSpace X W) H τ K hK ≫ G)) (convolveSteps 1) x) :
    KeptGenerators (indexFunctor (spaceSheaves.proj (spectralSpace X W)))
      (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X)))
      (mapHo (kernelTensor (spectralSpace X W) H τ K hK ≫ G)) 𝒱 where
  keepsAt_of_hasOneStep {Y Z} f {c} hc hf x := by
    have := quasicategory_dgAlgebra k
    have : Algebra.Smooth k A := hA.1
    have hq : IsCoCartesianFamily (moduleFamilyProj k) := isCoCartesianFamily_moduleFamilyProj k
    exact keepsAt_pushforward_of_hasOneStep hH τ K hK
      (hKu f ⟨c, hc⟩ fun {x x' _} ⟨h, _⟩ ⟨h', _⟩ => Subtype.ext (hf _ _ _ _ x.1.2 x'.1.2 h h')) hG'
      (isPerfectArtinStack_of_isClassifyingStack hη) hη.2.1.2.1
      (isFullyFaithfulPullback_prodSnd (hq := hq) hA hη) hf hc x
  keepsAt_joinLabels := hj
  keepsAt_convolve := hm
  isRetractOfSteps Z hZ y hy :=
    isRetractOfSteps_spectralSpace (isCoCartesianFibration_spectralSheaves X W) h𝒱 hR hZ hy

variable [RightRigidCategory (FDComod.{u, u} k A)]
  {S : OneLabelFunctor (FDComod.{u, u} k A) (indexFunctor (sheafFamily.proj
    (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)))}
  {r : OneLabelFunctor (FDComod.{u, u} k A) (indexFunctor (spaceSheaves.proj (spectralSpace X W)))}
  (hr : ∀ V, ∃ O, r.toFunctor.obj V = HomotopyCategory.mk O ∧
    IsGivenAtLabels X η 0 (PowerRepresentation.ofComodule V) O)
  [PreservesFiniteCoproducts S.toFiber] [PreservesFiniteCoproducts r.toFiber]
  {κ : ∀ U, (kernelFunctor hH W S τ r).toFunctor.obj (op U, U) ⟶ (nerveHoFunctor K).obj (steps 1)}
  (hκ : IsCoendSection (kernelFunctor hH W S τ r) (nerveHoFunctor K) κ)
  (hs : IsFiberSum (indexFunctor (middleSheaves.proj k H (spectralSpace X W))) (steps 1)
    fun a : SimpleClass (FDComod.{u, u} k A) => κ a.out)

include hA hη hKu hG' hr hκ hs in
/-- **Tensoring with the kernel and pushing forward** keeps the operations, and has the values of
`S`. -/
theorem keepsTransports_pushforward
    (hGk : ∀ Y b, KeepsTransports (middleSheaves.proj k H (spectralSpace X W))
      (sheafFamily.proj _ _) G (positionMap Y b))
    (hGc : ∀ s, SSet.PreservesSmallColimits.{u} (fibreMap G hG'.comp_proj s))
    (hj : ∀ {T : sheafColours (pointSlice W (η.left.app _ (trivialTorsor k A))) ⥤ sheafColours W}
      (_ : colourPullback (pointSlice.toBase W (η.left.app _ (trivialTorsor k A))) ⊣ T)
      ⦃d : FactorisationColour.{u + 1}⦄, d.isHecke = true → d.cluster = ⊥ → ∀ ⦃x⦄,
      HasStepsIn (indexFunctor (spaceSheaves.proj (spectralSpace X W)))
        (stepObjects X (toSkeleton (T.obj (𝟙_ _)))) (steps (labelCount (single d))) x → KeepsAt
          (indexFunctor (spaceSheaves.proj (spectralSpace X W)))
          (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
            (automorphicPoints.toAlgebras k H X)))
          (mapHo (kernelTensor (spectralSpace X W) H τ K hK ≫ G)) (joinLabels (single d)) x) :
    (∀ {Y Z : FactorisationOperad.{u + 1}} (f : Y ⟶ Z),
      KeepsTransports (spaceSheaves.proj (spectralSpace X W)) (sheafFamily.proj _ _)
        (kernelTensor (spectralSpace X W) H τ K hK ≫ G) f) ∧
      ∀ V, ∃ i : S.toFunctor.obj V ≅
          (mapHo (kernelTensor (spectralSpace X W) H τ K hK ≫ G)).obj (r.toFunctor.obj V),
        (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
          (automorphicPoints.toAlgebras k H X))).IsHomLift (𝟙 (steps 1)) i.hom := by
  have := quasicategory_dgAlgebra k
  have := hA.isSemisimple_comod
  have : HasFiniteBiproducts (FDComod.{u, u} k A) := Abelian.hasFiniteBiproducts
  have := quasicategory_middleSheaves (X := X) hH W
  have : InnerFibration (sheafFamily.proj (middleSpace.toOperation k H (spectralSpace X W))
    (middleSpace.toAlgebras k H (spectralSpace X W))) :=
      (isCoCartesianFibration_middleSheaves (X := X) hH W).1
  have := quasicategory_localHeckeSheaves (X := X) hH
  obtain ⟨Λ, a, l₀, ⟨e₀⟩, hne, hV⟩ := FDComod.exists_simpleSystem k A
  have hs' := hs.comp_equiv a
  obtain ⟨hadd⟩ : Nonempty (Preadditive ((indexFunctor (middleSheaves.proj k H
      (spectralSpace X W))).Fiber (steps 1))) :=
    nonempty_preadditive_fiber (isStableCategory_fibreQCat _ _ (steps 1))
  have hG := isBiadditive_actionFunctor_kernelFunctor hH W S τ r
  refine ⟨fun {Y Z} f => ?_, exists_iso_pushforward hH hA hη τ hr K hK hκ hs' e₀ hne hV hG hG'⟩
  -- the regular representation
  obtain ⟨T, adj, -⟩ := exists_affineProjection (isCoCartesianFamily_moduleFamilyProj k)
    (pointSlice.toBase W (η.left.app _ (trivialTorsor k A))) (pointSlice.leftFibrations_points W _)
      (isAffineMorphism_trivialTorsor hη).1
  refine (keptGenerators_pushforward hH hA hη τ K hK hKu hG'
    (𝒱 := stepObjects X (toSkeleton (T.obj (𝟙_ _)))) (splitsProducts_trivialTorsor hA hη adj)
    (fun v hv => ⟨v, hv, rfl⟩) (hj adj) fun x hx =>
      keepsAt_convolveSteps_pushforward hH τ K hK hA hη hr hκ hs' e₀ hne hV hG hG' hGk hGc
        (fun v v' hv hv' => exists_iso_of_stepObjects hv hv') (fun v ⟨w, hw, e⟩ => e ▸
          exists_isFiberSum_regularSheaf hA hη adj hr hw) hx).keepsTransports
    (isCoCartesianFibration_spectralSheaves X W) (isCoCartesianFibration_localHeckeSheaves hH)
      (isDetectedOnStrata_localHeckeSheaves hH) ?_ f
  exact (Category.assoc _ _ _).trans
    ((congrArg _ hG'.comp_proj).trans (kernelTensor_proj _ H τ K hK))

end SatakeTheory

end
