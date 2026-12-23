import Canon.Lemmas.CategoryTheory.Monoidal.LatticeFunctor.Int
import Canon.Lemmas.CategoryTheory.TensorInverse
import Canon.Lemmas.MainEquivalence.DegreeParts.ChangedValues
import Canon.Lemmas.MainEquivalence.DegreeParts.InvariantFamilies
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.EquivariantProducts

/-!
# The torus step for universal invariant arrows

Groups act on sheaves `C i` on `A × (L × W i)` that have jointly universal invariant arrows to
inverse images of a sheaf `N` on `A × (L × T)`.  If the product of `C i` with a sheaf `J` and a
kernel comes from a sheaf `R i` on `A × W i`, then direct images of the `R i` have jointly universal
invariant arrows to inverse images of the direct image of the product of `N`, `J` and the kernel.

## Main results

* `SatakeTheory.MainEquivalence.exists_isInvariantSum_kernel`: products with a kernel.
* `SatakeTheory.MainEquivalence.exists_isUniversalInvariant_directImage`: the torus step.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Functor.LaxMonoidal DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral
open Limits (HasBinaryBiproducts HasColimitsOfShape PreservesColimitsOfShape)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- Universally left adjointable maps stay so in products. -/
theorem isUniversallyLeftAdjointable_prodMap_id (A : Prestack k) {V T : Prestack k} {p : V ⟶ T}
    (hp : IsUniversallyLeftAdjointable p) : IsUniversallyLeftAdjointable (prod.map (𝟙 A) p) :=
  isUniversallyLeftAdjointable_of_isPullback (MorphismProperty.of_isPullback
    (P := SSet.leftHornInclusions.{u + 1}.rlp) (LanglandsTheory.isPullback_points_prodSnd A T).flip
      A.property) (Tori.isPullback_prodMap_id A p).flip hp

variable {A L T V : Prestack k}

namespace ActedSheaf

variable {H : Type*} [Group H] {W : Prestack k} {s : H → (W ⟶ W)}
  (hs : ∀ σ τ, s σ ≫ s τ = s (σ * τ)) {f : W ⟶ V} (hf : ∀ σ, s σ ≫ f = f)

/-- The inverse image of a sheaf with an action on `A × W` to `A × (L × W)`. -/
abbrev overProduct (L : Prestack k) (R : ActedSheaf fun σ τ => prodMap_of_comp A (hs σ τ)) :
    ActedSheaf fun σ τ => prodMap_of_comp A (prodMap_of_comp L (hs σ τ)) :=
  R.pullback (fun σ τ => prodMap_of_comp A (prodMap_of_comp L (hs σ τ)))
    (prod.map (𝟙 A) (prod.snd L W)) fun _ => (prodMap_of_comp A (prod.map_snd _ _)).trans
      (prodMap_of_comp A rfl).symm

/-- The inverse image of a kernel on `L × V` to `A × (L × W)`. -/
abbrev ofKernel (A : Prestack k) (K : sheafColours (prod L V)) :
    ActedSheaf fun σ τ => prodMap_of_comp A (prodMap_of_comp L (hs σ τ)) :=
  ofBase (fun σ => prodMap_of_comp A (prodMap_of_comp L (hf σ)))
    ((colourPullback (prod.snd A (prod L V))).obj K)

end ActedSheaf

variable {q : V ⟶ T} {K : sheafColours (prod L V)} {I : Type}
  {H : I → Type u} [∀ i, Group (H i)] [∀ i, Finite (H i)] {W : I → Prestack k}
  {s : ∀ i, H i → (W i ⟶ W i)} (hs : ∀ i σ τ, s i σ ≫ s i τ = s i (σ * τ)) {f : ∀ i, W i ⟶ V}
  (hf : ∀ i σ, s i σ ≫ f i = f i) (hfq : ∀ i, IsUniversallyLeftAdjointable (f i ≫ q))
  (hK : ∀ i, IsUnit (toSkeleton (ActedSheaf.ofKernel (hs i) (hf i) A K).obj))
  (R : ∀ i, ActedSheaf fun σ τ => prodMap_of_comp A (hs i σ τ))
  (C : ∀ i, ActedSheaf fun σ τ => prodMap_of_comp A (prodMap_of_comp L (hs i σ τ)))
  {π : ∀ i, prod A (prod L (W i)) ⟶ prod A (prod L T)}
  (hπ : ∀ i, prod.map (𝟙 A) (prod.map (𝟙 L) (f i)) ≫ prod.map (𝟙 A) (prod.map (𝟙 L) q) = π i)
  (hπ' : ∀ i σ, prod.map (𝟙 A) (prod.map (𝟙 L) (s i σ)) ≫ π i = π i)
  {N : sheafColours (prod A (prod L T))} {t : ∀ i, (C i).obj ⟶ (colourPullback (π i)).obj N}
  (ht : IsUniversalInvariant (fun i => (C i).toBase (hπ' i)) t)
  (J : sheafColours (prod A (prod L T))) {φ : ∀ i, (ActedSheaf.overProduct (hs i) L (R i)).obj ≅
    (((ActedSheaf.ofBase (hπ' i) J).tensor (C i)).tensor
      (ActedSheaf.ofKernel (hs i) (hf i) A K)).obj}
  (hφ : ∀ i, (ActedSheaf.overProduct (hs i) L (R i)).IsEquivariant
    (((ActedSheaf.ofBase (hπ' i) J).tensor (C i)).tensor (ActedSheaf.ofKernel (hs i) (hf i) A K))
      (φ i).hom)

include hfq hK hπ ht hφ in
/-- **Products with a kernel** of universal invariant arrows. -/
theorem exists_isInvariantSum_kernel :
    ∃ (G : I → sheafColours (prod A (prod L T)))
      (w : ∀ i, (ActedSheaf.overProduct (hs i) L (R i)).obj ⟶ (kernelTensorOver q K A ⋙
        colourPullback (prod.map (𝟙 A) (prod.map (𝟙 L) (f i)))).obj (G i))
      (hw : ∀ i, (kernelTensorOver q K A ⋙
        colourPullback (prod.map (𝟙 A) (prod.map (𝟙 L) (f i)))).IsUniversalArrowTo (w i))
      (ω : ∀ i, G i ⟶ J ⊗ N), IsInvariantSum
        (fun i => (ActedSheaf.onKernelArrows (hs i) q K (R i) (hf i)).move (hw i)) ω ∧
      ∀ i, w i ≫ (kernelTensorOver q K A ⋙
          colourPullback (prod.map (𝟙 A) (prod.map (𝟙 L) (f i)))).map (ω i) =
        (φ i).hom ≫ timesValue (colourPullback (prod.map (𝟙 A) (prod.map (𝟙 L) (f i))))
          ((colourPullback (prod.snd A (prod L V))).obj K) (colourPullback_of_comp (hπ i))
          ((colourPullback (π i)).obj J ◁ t i ≫ μ (colourPullback (π i)) J N) := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  have hπu (i) : IsUniversallyLeftAdjointable (π i) :=
    ((prodMap_of_comp A (prodMap_of_comp L rfl)).symm.trans (hπ i)) ▸
      isUniversallyLeftAdjointable_prodMap_id A (isUniversallyLeftAdjointable_prodMap_id L (hfq i))
  have hr (i) : (colourPullback (π i)).IsRightAdjoint := isRightAdjoint_colourPullback hm (hπu i)
  have hu (i) : ∃ (G : _) (u : (C i).obj ⟶ (colourPullback (π i)).obj G),
      (colourPullback (π i)).IsUniversalArrowTo u :=
    ⟨_, _, (Adjunction.ofIsRightAdjoint (colourPullback (π i))).isUniversalArrowTo_unit (C i).obj⟩
  choose G u hu using hu
  have hu' (i) := isUniversalArrowTo_whiskerLeft (hπu i) (hu i) J
  let _ (Y : Prestack k) : Preadditive (sheafColours Y) := RankOne.preadditiveColours hm Y
  have (Y : Prestack k) := RankOne.hasZeroObjectColours hm Y
  have := CoarseFunctor.isIdempotentComplete_colours hm (prod A (prod L T))
  have := CoarseFunctor.hasCoproductsColours hm (prod A (prod L T))
  have (J : Type) : HasColimitsOfShape (Discrete J) (sheafColours (prod A (prod L T))) :=
    Limits.hasColimitsOfShape_of_equivalence (Discrete.equivalence Equiv.ulift.{u})
  have := Tori.preservesCoproducts_tensorLeft (hq := hm) J
  have : PreservesColimitsOfShape (Discrete I) (tensorLeft J) :=
    Limits.preservesColimitsOfShape_of_equiv (Discrete.equivalence Equiv.ulift.{u}) _
  have : HasBinaryBiproducts (sheafColours (prod A (prod L T))) := .of_hasBinaryCoproducts
  have : (tensorLeft J).Additive := additive_of_preservesCoproducts.{u}
  obtain ⟨ω, hω, hωt⟩ := ht.exists_isInvariantSum_map hu
    (fun _ hn => isIso_nsmul_id_sheafColours hn) (tensorLeft J)
    (fun i => ((ActedSheaf.ofBase (hπ' i) J).tensor (C i)).toBase (hπ' i))
    (fun i X x => (colourPullback (π i)).obj J ◁ x ≫ μ (colourPullback (π i)) J X)
    (fun i _ _ x φ => whiskerLeft_comp_μ _ _ x φ)
    (fun i _ σ x => (C i).act_whiskerLeft (hπ' i) J σ x) hu'
  have hE (i) : (tensorRight ((colourPullback (prod.map (𝟙 A) (prod.map (𝟙 L) (f i)))).obj
      ((colourPullback (prod.snd A (prod L V))).obj K))).IsEquivalence := by
    obtain ⟨Y, ⟨e⟩, ⟨e'⟩⟩ := (isUnit_toSkeleton_iff _).1 (hK i)
    exact tensorRight_isEquivalence_of_inverse e' e
  have hφ' (i) (σ : H i) {Y} (x : ((ActedSheaf.ofBase (hπ' i) J).tensor (C i)).obj ⟶
      (colourPullback (prod.map (𝟙 A) (prod.map (𝟙 L) (f i)))).obj Y) :=
    (ActedObject.act_comp_of_equivariant _ _
      (fun σ => colourPullback_of_comp (prodMap_of_comp A (prodMap_of_comp L (hf i σ))))
      (hφ i σ) _).trans (congrArg ((φ i).hom ≫ ·) (ActedSheaf.act_whiskerRight
        (fun σ => prodMap_of_comp A (prodMap_of_comp L (hf i σ))) _
          ((colourPullback (prod.snd A (prod L V))).obj K) σ x))
  have key (i) := ActedObject.exists_isUniversalArrowTo_timesValue
    (R := ActedSheaf.overProduct (hs i) L (R i)) (c := (ActedSheaf.ofBase (hπ' i) J).tensor (C i))
    (colourPullback (prod.map (𝟙 A) (prod.map (𝟙 L) (f i))))
    ((colourPullback (prod.snd A (prod L V))).obj K) (colourPullback_of_comp (hπ i))
    (fun σ => colourPullback_of_comp (hπ' i σ))
    (fun σ => colourPullback_of_comp (prodMap_of_comp A (prodMap_of_comp L (hf i σ))))
    (fun σ => congrArg (kernelTensorOver q K A ⋙ ·)
      (colourPullback_of_comp (prodMap_of_comp A (prodMap_of_comp L (hf i σ))))) (φ := φ i)
    (hφ' i) (hu' i)
  choose w hw hmove hwφ using key
  refine ⟨_, w, hw, ω, ?_, fun i => (hwφ i (ω i)).trans ?_⟩
  · rw [show (fun i => (ActedSheaf.onKernelArrows (hs i) q K (R i) (hf i)).move (hw i)) = _ from
      funext fun i => funext (hmove i)]
    exact hω
  · exact congrArg (fun x => (φ i).hom ≫
      timesValue (colourPullback (prod.map (𝟙 A) (prod.map (𝟙 L) (f i))))
        ((colourPullback (prod.snd A (prod L V))).obj K) (colourPullback_of_comp (hπ i)) x) (hωt i)

include hfq hK hπ ht hφ in
/-- **The torus step for universal invariant arrows.** -/
theorem exists_isUniversalInvariant_directImage (hA : IsPerfectArtinStack A)
    (hL : IsPerfectArtinStack L) (K' : sheafColours (prod L V)) [ExactPairing K' K]
    {Φ : sheafColours (prod L T) ⥤ sheafColours V} [Φ.IsEquivalence]
    (hΦ : HasTransform (prod.map (𝟙 L) q) (prod.snd L V) K Φ) (M : ∀ i, ActedSheaf (hs i))
    {a : ∀ i, (colourPullback (prod.snd A (W i))).obj (M i).obj ⟶ (R i).obj}
    (ha : ∀ i, IsDirectImage _ (a i))
    (has : ∀ i σ, (colourPullback (prod.snd A (W i))).map ((M i).move σ).hom ≫
      pullImage (prod.map_snd (𝟙 A) (s i σ)) (a i) = a i ≫ ((R i).move σ).hom)
    {P : sheafColours V} {ε : (colourPullback (prod.snd A (prod L V) ≫ prod.snd L V)).obj P ⟶
      (kernelTensorOver q K A).obj (J ⊗ N)} (hε : IsDirectImage _ ε) :
    ∃ t' : ∀ i, (M i).obj ⟶ (colourPullback (f i)).obj P,
      IsUniversalInvariant (fun i => (M i).toBase (hf i)) t' ∧
        ∀ i, (colourPullback (prod.snd A (prod L (W i)) ≫ prod.snd L (W i))).map (t' i) ≫
            pullImage (map_map_snd_snd (f i)) ε =
          restrictImage (u := prod.map (𝟙 A) (prod.snd L (W i))) (p := prod.snd A (W i))
              (p' := prod.snd A (prod L (W i)) ≫ prod.snd L (W i)) (prod.map_snd _ _) (a i) ≫
            (φ i).hom ≫ timesValue (colourPullback (prod.map (𝟙 A) (prod.map (𝟙 L) (f i))))
              ((colourPullback (prod.snd A (prod L V))).obj K) (colourPullback_of_comp (hπ i))
              ((colourPullback (π i)).obj J ◁ t i ≫ μ (colourPullback (π i)) J N) := by
  obtain ⟨G, w, hw, ω, hω, hω'⟩ :=
    exists_isInvariantSum_kernel hs hf hfq hK R C hπ hπ' ht J hφ
  obtain ⟨t', ht', htw⟩ :=
    exists_isUniversalInvariant_torusStep hs hf hA hL K' hΦ hfq M R ha has hw hω hε
  exact ⟨t', ht', fun i => (htw i).trans (congrArg (restrictImage _ (a i) ≫ ·) (hω' i))⟩

end SatakeTheory.MainEquivalence

end
