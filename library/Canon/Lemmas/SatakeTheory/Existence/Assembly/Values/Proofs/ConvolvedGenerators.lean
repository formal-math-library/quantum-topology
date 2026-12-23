import Canon.Lemmas.SatakeTheory.Existence.Assembly.Values.ConvolvedSums
import Canon.Lemmas.SatakeTheory.Existence.Assembly.Values.Proofs.FinalValues
import Canon.Lemmas.SatakeTheory.Existence.GeneratorCriterion
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.KernelColimits
import Canon.Lemmas.SatakeTheory.Existence.Pairs.MapSums
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.Proofs.MemberSums

/-!
# Convolutions of generators

Tensoring with the kernel of two monoidal functors `r` and `S`, followed by push-forward to the
local Hecke spaces, keeps the convolutions of small sums of values of `r`.

## Main results

* `SatakeTheory.keepsSums_map_pushforward`: coproducts over one label are kept.
* `SatakeTheory.keepsAt_convolveSteps_pushforward`: convolutions of small sums of values are kept.
-/

universe w u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands LanglandsStatement SSet LanglandsSpectral LanglandsTheory
open LanglandsTheory.UnitAssociative (steps)
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo mapHo_comp mapHo_comp_indexFunctor)

noncomputable section

namespace SatakeTheory

/-- One of several steps with one label each. -/
theorem stepAt_steps {p : ℕ} (a : Fin p) (ha : IsSingleStep (steps.{w} p) a) :
    stepAt a ha = singleStep a :=
  eq_singleStep fun b => (positionAt_eq_some_iff (a := b) (b := (0 : Fin 1))).trans eq_comm

/-- **Coproducts of the objects over one object are kept** by maps of families that preserve small
colimits on the fibres. -/
theorem isFiberSum_map_of_preservesSmallColimits {S : Type (u + 1)} [Category.{0} S]
    {A M : SSet.{u + 1}} {p : A ⟶ nerve S} {m : M ⟶ nerve S} [Quasicategory A] [Quasicategory M]
    [InnerFibration p] [InnerFibration m] {g : A ⟶ M} (hg : g ≫ m = p) {s : (nerve S) _⦋0⦌}
    (hc : SSet.IsCocomplete.{u} (fibre p s : SSet.{u + 1}))
    (h : SSet.PreservesSmallColimits.{u} (fibreMap g hg s)) {Λ : Type u}
    {z : Λ → ((truncation 2).obj A).HomotopyCategory} {z' : ((truncation 2).obj A).HomotopyCategory}
    {u : ∀ l, z l ⟶ z'} (hz : (indexFunctor p).obj z' = nerveEquiv s)
    (hu : ∀ l, (indexFunctor p).IsHomLift (𝟙 (nerveEquiv s)) (u l))
    (hs : IsFiberSum (indexFunctor p) (nerveEquiv s) u) :
    IsFiberSum (indexFunctor m) (nerveEquiv s) fun l => (mapHo g).map (u l) := by
  have := quasicategory_fibre p s
  have := quasicategory_fibre m s
  have : PreservesColimitsOfShape (Discrete Λ) (mapHo (fibreMap g hg s)) :=
    DiscreteDiagram.preservesCoproducts _ hc
      (fun J hJ D d hD => (preservesSmallColimits_iff.{u} _).1 h _ (fun _ => hJ) D d hD) Λ
  exact isFiberSum_map_of_fibre hg (G := fibreMap g hg s) (Subcomplex.lift_ι _ _) hz hu hs

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H) {W : Prestack k} (τ : PointwiseTensor (moduleFamilyProj k))
  (K : nerve FactorisationOperad.{u + 1} ⟶ middleSheaves k H (spectralSpace X W))
  (hK : K ≫ middleSheaves.proj k H (spectralSpace X W) = 𝟙 _)
  {G : middleSheaves k H (spectralSpace X W) ⟶ localHeckeSheaves k H X}

include hH

/-- **Coproducts over one label are kept** in the members of tuples, after tensoring with the kernel
and pushing forward. -/
theorem keepsSums_map_pushforward (hGp : G ≫ sheafFamily.proj _ _ = middleSheaves.proj k H _)
    (hGc : ∀ s, SSet.PreservesSmallColimits.{u} (fibreMap G hGp s)) {Θ : Type u}
    {E : Θ → ((truncation 2).obj (spaceSheaves (spectralSpace X W))).HomotopyCategory} {z : _}
    {j : ∀ l, E l ⟶ z}
    (hz : (indexFunctor (spaceSheaves.proj (spectralSpace X W))).obj z = steps 1)
    (hj : ∀ l, (indexFunctor (spaceSheaves.proj (spectralSpace X W))).IsHomLift (𝟙 (steps 1)) (j l))
    (hjs : IsFiberSum (indexFunctor (spaceSheaves.proj (spectralSpace X W))) (steps 1) j) :
    KeepsSums (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X)))
      fun l => (mapHo (kernelTensor (spectralSpace X W) H τ K hK ≫ G)).map (j l) := by
  have := quasicategory_localHeckeSheaves (X := X) hH
  have := quasicategory_middleSheaves (X := X) hH W
  have := (isCoCartesianFibration_localHeckeSheaves (X := X) hH).1
  have := (isCoCartesianFibration_middleSheaves (X := X) hH W).1
  have : InnerFibration (spaceSheaves.proj (spectralSpace X W)) :=
    (isCoCartesianFibration_spectralSheaves X W).1
  have hl := leftFibrations_middleSpace W (leftFibrations_chains (X := X) hH).1
  have h₁ := isFiberSum_map_of_preservesSmallColimits (kernelTensor_proj _ H τ K hK)
    (s := nerveEquiv.symm (steps 1))
    (isCocomplete_fibre_sheafFamily (leftFibrations_lift_spectralSpace X W) _)
    (preservesSmallColimits_fibreMap_kernelTensor τ K hK hl (steps 1)) hz hj hjs
  have e₁ : mapHo (kernelTensor (spectralSpace X W) H τ K hK) ⋙ indexFunctor
      (middleSheaves.proj k H (spectralSpace X W)) =
      indexFunctor (spaceSheaves.proj (spectralSpace X W)) := by
    rw [mapHo_comp_indexFunctor, kernelTensor_proj]
  have e₂ : mapHo (kernelTensor (spectralSpace X W) H τ K hK ≫ G) ⋙ indexFunctor (sheafFamily.proj
      (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)) =
      indexFunctor (spaceSheaves.proj (spectralSpace X W)) := by
    rw [mapHo_comp_indexFunctor, Category.assoc, hGp, kernelTensor_proj]
  have hj₁ (l) : (indexFunctor (middleSheaves.proj k H (spectralSpace X W))).IsHomLift (𝟙 (steps 1))
      ((mapHo (kernelTensor (spectralSpace X W) H τ K hK)).map (j l)) := by
    have := hj l
    rw [← e₁] at this
    exact isHomLift_map_of_comp _ _ _ (j l)
  have h₂ := isFiberSum_map_of_preservesSmallColimits hGp (s := nerveEquiv.symm (steps 1))
    (isCocomplete_fibre_sheafFamily hl _) (hGc _)
    ((congrArg (fun F : _ ⥤ _ => F.obj z) e₁).trans hz) hj₁ h₁
  refine keepsSums_localHeckeSheaves hH (fun l => ?_) ?_
  · have := hj l
    rw [← e₂] at this
    exact isHomLift_map_of_comp _ _ _ (j l)
  · rw [mapHo_comp]
    exact h₂

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]
  [ConnectedSpace (PrimeSpectrum A)] (hA : HopfAlgebra.IsReductive k A)
  {η : classifyingPoints k A ⟶ W.obj} (hη : IsClassifyingStack k A η)
  [RightRigidCategory (FDComod.{u, u} k A)]
  {S : OneLabelFunctor (FDComod.{u, u} k A) (indexFunctor (sheafFamily.proj
    (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)))}
  {r : OneLabelFunctor (FDComod.{u, u} k A) (indexFunctor (spaceSheaves.proj (spectralSpace X W)))}
  (hr : ∀ V, ∃ O, r.toFunctor.obj V = HomotopyCategory.mk O ∧
    IsGivenAtLabels X η 0 (PowerRepresentation.ofComodule V) O)
  {κ : ∀ U, (kernelFunctor hH W S τ r).toFunctor.obj (op U, U) ⟶ (nerveHoFunctor K).obj (steps 1)}
  (hκ : IsCoendSection (kernelFunctor hH W S τ r) (nerveHoFunctor K) κ)
  {Λ : Type u} {V : Λ → FDComod.{u, u} k A} [∀ l, Simple (V l)]
  (hs : IsFiberSum (indexFunctor (middleSheaves.proj k H (spectralSpace X W))) (steps 1)
    fun l => κ (V l))
  {l₀ : Λ} (e₀ : V l₀ ≅ 𝟙_ _) (hne : ∀ l, l ≠ l₀ → IsEmpty (V l ≅ 𝟙_ _))
  (hV : ∀ U : FDComod.{u, u} k A, ∃ (n : ℕ) (s : Fin n → Λ) (j : ∀ i, V (s i) ⟶ U)
    (q : ∀ i, U ⟶ V (s i)), ∑ i, q i ≫ j i = 𝟙 U)
  [Preadditive ((indexFunctor (middleSheaves.proj k H (spectralSpace X W))).Fiber (steps 1))]
  (hG : ∀ U, IsBiadditive (CategoryTheory.Prod.sectR U _ ⋙
    (actionFunctor hH W τ r (kernelFunctor hH W S τ r)).toFiber))
  (hG' : IsRightAdjointOver (sheafFamily.proj _ _) (middleSheaves.proj k H (spectralSpace X W))
    (middleSheaves.fromChains k H (spectralSpace X W)) G)

include hA hη hr hκ hs e₀ hne hV hG hG'

/-- **Convolutions of small sums of values are kept** by tensoring with the kernel and pushing
forward. -/
theorem keepsAt_convolveSteps_pushforward
    (hGk : ∀ Y b, KeepsTransports (middleSheaves.proj k H (spectralSpace X W))
      (sheafFamily.proj _ _) G (positionMap Y b))
    (hGc : ∀ s, SSet.PreservesSmallColimits.{u} (fibreMap G hG'.comp_proj s))
    {𝒱 : ObjectProperty ((truncation 2).obj (spaceSheaves (spectralSpace X W))).HomotopyCategory}
    (h𝒱 : ∀ ⦃v v'⦄, 𝒱 v → 𝒱 v' → ∃ i : v ≅ v', (indexFunctor
      (spaceSheaves.proj (spectralSpace X W))).IsHomLift (𝟙 (steps 1)) i.hom)
    (hv : ∀ ⦃v⦄, 𝒱 v → ∃ (J : Type u) (U : J → FDComod.{u, u} k A)
      (ι : ∀ j, r.toFunctor.obj (U j) ⟶ v), (∀ j, (indexFunctor
        (spaceSheaves.proj (spectralSpace X W))).IsHomLift (𝟙 (steps 1)) (ι j)) ∧
          IsFiberSum (indexFunctor (spaceSheaves.proj (spectralSpace X W))) (steps 1) ι)
    {x : ((truncation 2).obj (spaceSheaves (spectralSpace X W))).HomotopyCategory}
    (hx : HasStepsIn (indexFunctor (spaceSheaves.proj (spectralSpace X W))) 𝒱 (steps 2) x) :
    KeepsAt (indexFunctor (spaceSheaves.proj (spectralSpace X W)))
      (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X)))
      (mapHo (kernelTensor (spectralSpace X W) H τ K hK ≫ G)) (convolveSteps 1) x := by
  have := quasicategory_localHeckeSheaves (X := X) hH
  have := quasicategory_middleSheaves (X := X) hH W
  obtain ⟨ι, h⟩ := exists_isCoendImage_kernelTensor hH W τ K hK hκ r hs
  have hQ := isCoCartesianFibration_localHeckeSheaves (X := X) hH
  have hM := isCoCartesianFibration_middleSheaves (X := X) hH W
  have hS : mapHo (kernelTensor (spectralSpace X W) H τ K hK ≫ G) ⋙ indexFunctor
      (sheafFamily.proj (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X)) =
      indexFunctor (spaceSheaves.proj (spectralSpace X W)) := by
    rw [mapHo_comp_indexFunctor, Category.assoc, hG'.comp_proj, kernelTensor_proj]
  have hk : ∀ (a : Fin 2) x, KeepsAt (indexFunctor (spaceSheaves.proj (spectralSpace X W)))
      (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X)))
      (mapHo (kernelTensor (spectralSpace X W) H τ K hK ≫ G)) (singleStep a) x := by
    intro a x y φ hφ
    rw [mapHo_comp]
    have := h.keepsMembers a x φ hφ
    have e : singleStep.{u + 1} a = positionMap (steps 2) a := selectSteps_eq_positionMap _
    rw [e] at this ⊢
    exact KeepsTransports.keepsAt hM hG'.comp_proj (hGk _ _) _ _ this
  intro y φ hφ
  have hx₂ := IsHomLift.domain_eq (indexFunctor (spaceSheaves.proj (spectralSpace X W)))
    (convolveSteps 1) φ
  have hP : HasTuples (indexFunctor (spaceSheaves.proj (spectralSpace X W))) :=
    hasTuples_spectralSheaves X W
  choose v m hm using fun a : Fin 2 => hP.hasImages (singleStep a) x hx₂
  have hva : ∀ a, 𝒱 (v a) := fun a =>
    hx a ⟨rfl, rfl⟩ (m a) (stepAt_steps.{u + 1} a ⟨rfl, rfl⟩ ▸ hm a)
  choose i hi using fun a => h𝒱 (hva a) (hva 0)
  obtain ⟨J, U, κ', hκ', hs'⟩ := hv (hva 0)
  have hK₁ := IsHomLift.codomain_eq (indexFunctor (spaceSheaves.proj (spectralSpace X W)))
    (singleStep (0 : Fin 2)) (m 0)
  have hm' : ∀ a, (indexFunctor (spaceSheaves.proj (spectralSpace X W))).IsStronglyCocartesian
      (singleStep a) (m a ≫ (i a).hom) := fun a => by
    have := hm a
    have := hi a
    exact isStronglyCocartesian_comp_isIso _ _ _
  refine r.keepsAt_convolveSteps hP (hasTuples_localHeckeSheaves hH) hS
    hk hκ' (keepsSums_spectralSheaves hκ' hs')
    (keepsSums_map_pushforward hH τ K hK hG'.comp_proj hGc hK₁ hκ' hs') (fun Z z j hj hjs => ?_)
    (fun l l' => keepsAt_pushforward_pair hH hA hη τ hr K hK hκ hs e₀ hne hV hG hG' (U l) (U l'))
    (fun a => m a ≫ (i a).hom) hm' φ hφ
  have hz : (indexFunctor (spaceSheaves.proj (spectralSpace X W))).obj z = steps 1 := by
    rcases isEmpty_or_nonempty (Fin 2 → J) with _ | ⟨⟨l⟩⟩
    · obtain ⟨ψ, hψ, -⟩ := (hjs (𝟙 (steps 1)) (fun _ => Option.some_ne_none _) hK₁ isEmptyElim
        isEmptyElim).exists
      have : (indexFunctor (spaceSheaves.proj (spectralSpace X W))).IsHomLift (𝟙 (steps 1)) ψ := hψ
      exact IsHomLift.domain_eq (indexFunctor (spaceSheaves.proj (spectralSpace X W)))
        (𝟙 (steps 1)) ψ
    · exact IsHomLift.codomain_eq (indexFunctor (spaceSheaves.proj (spectralSpace X W)))
        (𝟙 (steps 1)) (j l)
  refine (keepsSums_map_pushforward hH τ K hK hG'.comp_proj hGc hz hj hjs.isFiberSum).isSumOver
    ((congrArg (fun F : _ ⥤ _ => F.obj z) hS).trans hz) fun l => ?_
  have := hj l
  rw [← hS] at this
  exact isHomLift_map_of_comp _ _ _ (j l)

end SatakeTheory
