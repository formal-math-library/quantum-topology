import Canon.Lemmas.MainEquivalence.Action.KernelParts
import Canon.Lemmas.MainEquivalence.Action.Proofs.DualColours
import Canon.Lemmas.MainEquivalence.Action.Proofs.ExteriorFunctors
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.AffinePushforward
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.TupleProducts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.AffineInclusions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.LabelledAdjoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Strata.Proofs.DiagonalParts

/-!
# Functors with labels from local systems to bundles

The left adjoint of a Langlands functor extends to sheaves on local systems with a tuple of points,
with values in half-twisted crystals on bundles with a tuple of points.  It keeps exterior products
with crystals on the tuples, and takes the tensor product with the restriction of a dualisable
colour to the action of this colour.  So do the parts of the values in the kernel of another
Langlands functor, and the values at direct images along affine maps.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.IsLabelledPair`: functors with labels.
* `SatakeTheory.CoarseFunctor.IsLabelledFunctor.isLabelledPair`: left adjoints.
* `SatakeTheory.CoarseFunctor.IsLabelledPair.comp_kernelPart`: parts in the kernel.
* `SatakeTheory.CoarseFunctor.IsLabelledPair.pushforward`: direct images.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat LanglandsStatement SSet ClassicalLanglands LanglandsTheory
  DerivedGeometry.Prestack SatakeTheory.ModuleFibre LanglandsSpectral MainEquivalence
open LanglandsTheory.RanTuples (Labels)
open LanglandsStatement.HeckeActionOperad (moduleObject)

noncomputable section

namespace SatakeTheory.CoarseFunctor

section Generators

variable {k : Type u} [Field k] [CharZero k]

/-- **The product of a perfect stack with a perfect cover** is a perfect cover. -/
theorem IsPerfectCover.prodMap_id {W Y T : Prestack k} {q : Y ⟶ T} (hq : IsPerfectCover q)
    (hW : IsPerfectArtinStack W) : IsPerfectCover (prod.map (𝟙 W) q) := by
  have := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have := quasicategory_moduleFamily k
  have : (sheafPullback q).ReflectsIsomorphisms := hq.reflectsIsomorphisms
  have : SSet.leftFibrations.{u + 1}.IsStableUnderBaseChange :=
    inferInstanceAs (leftHornInclusions.rlp).IsStableUnderBaseChange
  have s := isPullback_points_of_bases (isPullback_points_prodSnd W T)
    (isPullback_points_prodSnd W Y) (prod.map_snd (𝟙 W) q)
    ((Prestack.prod.map_fst _ _).trans (Category.comp_id _))
  exact ⟨isPerfectArtinStack_prod hW hq.isPerfectArtinStack,
    hq.isUniversallyLeftAdjointable.of_isPullback hq.leftFibrations s.flip,
    MorphismProperty.of_isPullback s.flip hq.leftFibrations,
    reflectsIsomorphisms_sheafPullback_prodMap W q⟩

/-- **Sheaves on local systems with a tuple of points** have compact generators. -/
theorem hasCompactGenerators_localSystemsWithTuples {X : Over (Spec (CommRingCat.of k))}
    [IsProper X.hom] [Smooth X.hom] {BG : Prestack k}
    (hLS : IsPerfectArtinStack (localSystems X BG)) (ι : Type u) [Finite ι] [Nonempty ι] :
    HasCompactGenerators.{u}
      (StableHomotopy (isStableCategory_qcoh (localSystemsWithTuples X BG ι))) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨Y, q, hq⟩ := exists_isPerfectCover_tuplesDeRham X ι
  exact .of_colours (hm := isCoCartesianFamily_moduleFamilyProj k)
    (hq.prodMap_id hLS).hasCompactGenerators

/-- Exterior products with the values of a functor. -/
theorem whiskerLeft_exteriorSheaves {A : SSet.{u + 1}} {W T : Prestack k}
    (c : A ⟶ (QCoh W : SSet.{u + 1})) (m : (QCoh (prod W T) : SSet.{u + 1}) ⊗
      (QCoh (prod W T) : SSet.{u + 1}) ⟶ (QCoh (prod W T) : SSet.{u + 1})) :
    (QCoh T : SSet.{u + 1}) ◁ c ≫ exteriorSheaves m =
      lift (fst _ _ ≫ underlyingPullback (prod.snd W T))
        (snd _ _ ≫ c ≫ underlyingPullback (prod.fst W T)) ≫ m := by
  rw [← Category.assoc, comp_lift, whiskerLeft_fst_assoc, whiskerLeft_snd_assoc]

/-- **Direct images commute with tensor products** with dualisable classes. -/
theorem nonempty_tensorClass_pushforward_iso {Y Z : Prestack k} (f : Y ⟶ Z)
    {r : StableHomotopy (isStableCategory_qcoh Y) ⥤ StableHomotopy (isStableCategory_qcoh Z)}
    (adj : StableHomotopy.map _ _ (underlyingPullback f) ⊣ r) (V A : sheafColours Z)
    [ExactPairing V A] : Nonempty (Tori.tensorClass (pullbackClass f (toSkeleton V)) ⋙ r ≅
      r ⋙ Tori.tensorClass (toSkeleton V)) := by
  let _ : ExactPairing A V := BraidedCategory.exactPairing_swap V A
  let F := colourPullback f
  let _ : ExactPairing (F.obj A) (F.obj V) := Functor.Monoidal.mapExactPairing F A V
  obtain ⟨a⟩ := nonempty_adjunction_tensorClass A V
  obtain ⟨a'⟩ := nonempty_adjunction_tensorClass (F.obj A) (F.obj V)
  rw [Tori.toSkeleton_colourPullback, Tori.toSkeleton_colourPullback] at a'
  obtain ⟨i⟩ := Tori.nonempty_tensorClass_comp_sheafPullback_iso f (toSkeleton A)
  exact ⟨(adj.comp a').rightAdjointUniq ((a.comp adj).ofNatIsoLeft i)⟩

end Generators

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {m : ℕ}

/-- **Functors with labels to half-twisted crystals** from the sheaves on a prestack `W`, for
example the stack of local systems: they keep exterior products with crystals on the tuples of
points, and take tensor products with the restriction of a dualisable colour to its action. -/
structure IsLabelledPair {W : Prestack k}
    (ρ : prod W (tuplesDeRham X (Labels.{u} m)) ⟶ spreadPrestack X BG (Labels.{u} m))
    (P₀ : StableHomotopy (isStableCategory_qcoh W) ⥤
      StableHomotopy (isStableCategory_halfTwisted L))
    (P₁ : StableHomotopy (isStableCategory_qcoh (prod W (tuplesDeRham X (Labels.{u} m)))) ⥤
      StableHomotopy (isStableCategory_halfTwistedProd L (pointsStack X (Labels.{u} m)))) :
    Prop where
  /-- The values at exterior products. -/
  exterior [Quasicategory (DGAlgebra k)] {hq : IsCoCartesianFamily (moduleFamilyProj k)} {T}
    (hT : (qcohMonoidal hq (rootedTuples L (m + 1)).deRham).IsTensorProduct T) {T'}
    (hT' : (qcohMonoidal hq (prod W (tuplesDeRham X (Labels.{u} m)))).IsTensorProduct T')
    {E : (QCoh (tuplesDeRham X (Labels.{u} m)) : SSet.{u + 1}) ⊗ (halfTwisted L : SSet.{u + 1}) ⟶
      halfTwistedProd L (pointsStack X (Labels.{u} m))}
    (hE : E ≫ (halfTwistedProd L _).ι =
      lift (fst _ _ ≫ underlyingPullback (Tori.tuplePart (squareRootGerbe L) (Labels.{u} m)))
        (snd _ _ ≫ halfTwistedFst L _ ≫ (halfTwistedProd L _).ι) ≫ T) :
    Nonempty (StableHomotopy.map₂ (isStableCategory_qcoh (tuplesDeRham X (Labels.{u} m)))
          (isStableCategory_qcoh W) (isStableCategory_qcoh _) (exteriorSheaves T') ⋙
        (Functor.whiskeringRight _ _ _).obj P₁ ≅
      StableHomotopy.map₂ (isStableCategory_qcoh (tuplesDeRham X (Labels.{u} m)))
          (isStableCategory_halfTwisted L)
          (isStableCategory_halfTwistedProd L (pointsStack X (Labels.{u} m))) E ⋙
        (Functor.whiskeringLeft _ _ _).obj P₀)
  /-- The values at tensor products with restrictions of colours. -/
  action (j : Labels.{u} m) (V A : sheafColours BG) [ExactPairing V A]
    {O : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌}
    (hO : sheafClass O = pullbackClass (Tori.entryValue X BG j) (toSkeleton V))
    {a : (halfTwistedProd L (pointsStack X (Labels.{u} m)) : SSet.{u + 1}) ⟶
      halfTwistedProd L (pointsStack X (Labels.{u} m))} (ha : IsSheafAction hS hG O a) :
    Nonempty (Tori.tensorClass (pullbackClass ρ (sheafClass O)) ⋙ P₁ ≅
      P₁ ⋙ StableHomotopy.map _ _ a)

variable {hS hG}

/-- The action of a sheaf preserves small colimits. -/
theorem IsSheafAction.preservesSmallColimits (hH : HopfAlgebra.IsReductive k H)
    {O : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌}
    {a : (halfTwistedProd L (pointsStack X (Labels.{u} m)) : SSet.{u + 1}) ⟶
      halfTwistedProd L (pointsStack X (Labels.{u} m))} (ha : IsSheafAction hS hG O a) :
    SSet.PreservesSmallColimits.{u} a := by
  have := (isStableCategory_halfTwistedProd L (pointsStack X (Labels.{u} m))).quasicategory
  refine preservesSmallColimits_of_isAction (hS := hS) (hG := hG) hH
    (PresentableObj.preservesSmallColimits_id _) (e := id) (C := O) ?_
  exact (congrArg (IsAction χ hχ id _ · _) (Category.id_comp _)).mpr ha

omit [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] in
/-- **Direct images along affine maps**, followed by functors with labels, are functors with
labels. -/
theorem IsLabelledPair.pushforward {W Z : Prestack k}
    {ρ : prod W (tuplesDeRham X (Labels.{u} m)) ⟶ spreadPrestack X BG (Labels.{u} m)}
    {P₀ : StableHomotopy (isStableCategory_qcoh W) ⥤
      StableHomotopy (isStableCategory_halfTwisted L)}
    {P₁ : StableHomotopy (isStableCategory_qcoh (prod W (tuplesDeRham X (Labels.{u} m)))) ⥤
      StableHomotopy (isStableCategory_halfTwistedProd L (pointsStack X (Labels.{u} m)))}
    (hP : IsLabelledPair hS hG ρ P₀ P₁) (hZ : IsPerfectArtinStack Z) (hW : IsPerfectArtinStack W)
    {s : Z ⟶ W} (hs : IsAffineMorphism (Hom.points s))
    {r₀ : StableHomotopy (isStableCategory_qcoh Z) ⥤ StableHomotopy (isStableCategory_qcoh W)}
    (adj₀ : StableHomotopy.map _ _ (underlyingPullback s) ⊣ r₀)
    {r₁ : StableHomotopy (isStableCategory_qcoh (prod Z (tuplesDeRham X (Labels.{u} m)))) ⥤
      StableHomotopy (isStableCategory_qcoh (prod W (tuplesDeRham X (Labels.{u} m))))}
    (adj₁ : StableHomotopy.map _ _ (underlyingPullback (prod.map s (𝟙 _))) ⊣ r₁) :
    IsLabelledPair hS hG (prod.map s (𝟙 _) ≫ ρ) (r₀ ⋙ P₀) (r₁ ⋙ P₁) := by
  refine ⟨fun {_ hm T} hT {T'} hT' {E} hE => ?_, fun j V A _ {O} hO {a} ha => ?_⟩
  · obtain ⟨n, hn⟩ := Operators.exists_tensorProduct
      (qcohMonoidal hm (prod W (tuplesDeRham X (Labels.{u} m))))
    obtain ⟨i⟩ := hP.exterior hT hn hE
    obtain ⟨j⟩ := nonempty_pushforward_iso_tuples X (Labels.{u} m) hZ hW hs hn hT' adj₀ adj₁
    exact ⟨Functor.isoWhiskerRight j.symm ((Functor.whiskeringRight _ _ _).obj P₁) ≪≫
      Functor.isoWhiskerRight i ((Functor.whiskeringLeft _ _ _).obj r₀)⟩
  · obtain ⟨i⟩ := hP.action j V A hO ha
    let F := colourPullback (Tori.entryValue X BG j)
    let G := colourPullback ρ
    let _ : ExactPairing (F.obj V) (F.obj A) := Functor.Monoidal.mapExactPairing F V A
    let _ : ExactPairing (G.obj (F.obj V)) (G.obj (F.obj A)) :=
      Functor.Monoidal.mapExactPairing G _ _
    obtain ⟨j⟩ := nonempty_tensorClass_pushforward_iso _ adj₁ (G.obj (F.obj V)) (G.obj (F.obj A))
    rw [Tori.toSkeleton_colourPullback, Tori.toSkeleton_colourPullback, ← hO,
      pullbackClass_pullbackClass] at j
    exact ⟨Functor.isoWhiskerRight j P₁ ≪≫ Functor.isoWhiskerLeft r₁ i⟩

variable {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
  {c₁ : (halfTwistedProd L (pointsStack X (Labels.{u} m)) : SSet.{u + 1}) ⟶
    QCoh (localSystemsWithTuples X BG (Labels.{u} m))}
  {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
    StableHomotopy (isStableCategory_halfTwisted L)}
  {e₁ : StableHomotopy (isStableCategory_qcoh (localSystemsWithTuples X BG (Labels.{u} m))) ⥤
    StableHomotopy (isStableCategory_halfTwistedProd L (pointsStack X (Labels.{u} m)))}
  (hH : HopfAlgebra.IsReductive k H) (hL : IsDetLine L)
  (hLS : IsPerfectArtinStack (localSystems X BG)) (hI : IsIdentityOnTuples S)
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] {η : classifyingPoints k Hd ⟶ BG.obj}
  (hU : IsUnitalAt (satakeFamily.proj hχ S)
    (pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S) (IsTrivialColour X η))
  (hc : IsLabelledFunctor hS hG c c₁) (hc₀ : SSet.PreservesSmallColimits.{u} c)
  (adj : e ⊣ StableHomotopy.map _ _ c)

include hH hL hLS hI hU hc hc₀ adj

/-- **The left adjoint of a functor with labels** exists. -/
theorem IsLabelledFunctor.exists_leftAdjoint :
    ∃ e₁ : StableHomotopy (isStableCategory_qcoh (localSystemsWithTuples X BG (Labels.{u} m))) ⥤
        StableHomotopy (isStableCategory_halfTwistedProd L (pointsStack X (Labels.{u} m))),
      Nonempty (e₁ ⊣ StableHomotopy.map _ _ c₁) := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨T, hT⟩ := Operators.exists_tensorProduct
    (qcohMonoidal hm (rootedTuples L (m + 1)).deRham)
  obtain ⟨T', hT'⟩ := Operators.exists_tensorProduct
    (qcohMonoidal hm (localSystemsWithTuples X BG (Labels.{u} m)))
  obtain ⟨E, hE⟩ := exists_exteriorFamily hT (fst (QCoh (tuplesDeRham X (Labels.{u} m)) :
    SSet.{u + 1}) (halfTwisted L : SSet.{u + 1})) (snd _ _ ≫ halfTwistedFst L _)
  replace hE := hE.trans (congrArg (fun w => lift _ w ≫ T) (Category.assoc _ _ _))
  obtain ⟨e₁, adj₁, -⟩ := exists_leftAdjoint_tuples hH hL hLS hT hE hT' hc₀
    hc.preservesSmallColimits (hc.areNaturallyEquivalent_exterior hI hU (leftFibrations_chains hH).1
      (Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ) hT hE hT') adj
  exact ⟨e₁, ⟨adj₁⟩⟩

variable (adj₁ : e₁ ⊣ StableHomotopy.map _ _ c₁)

include adj₁

/-- **Left adjoints of a functor with labels** are functors with labels. -/
theorem IsLabelledFunctor.isLabelledPair (hone : ∀ {s : ℕ} (e : Fin (0 + 1) → Fin s)
      {O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}, sheafClass O = 1 →
      ∀ N : Δ[0] ⟶ (fibre (globalAutomorphicFamily.proj χ hχ)
        (nerveEquiv.symm (moduleObject s)) : SSet.{u + 1}), IsAction χ hχ e
          (SSet.const O ≫ fromSpreadSheaves X BG 0 ≫ fibreMap S hS.choose _) N N) :
    IsLabelledPair hS hG (restrictToTuple X BG (Labels.{u} m)) e e₁ where
  exterior hT _ hT' _ hE := by
    have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
    obtain ⟨e', adj', ⟨i⟩⟩ := exists_leftAdjoint_tuples hH hL hLS hT hE hT' hc₀
      hc.preservesSmallColimits (hc.areNaturallyEquivalent_exterior hI hU
        (leftFibrations_chains hH).1 hA hT hE hT') adj
    exact ⟨Functor.isoWhiskerLeft _
      ((Functor.whiskeringRight _ _ _).mapIso (adj₁.leftAdjointUniq adj')) ≪≫ i⟩
  action j V A _ _ hO _ ha := hc.nonempty_tensorClass_comp_iso ha hH hone j V A hO adj₁

/-- **Parts in the kernel** of a functor with labels form functors with labels. -/
theorem IsLabelledPair.comp_kernelPart
    (he : IsLabelledPair hS hG (restrictToTuple X BG (Labels.{u} m)) e e₁) {W : Prestack k}
    {ρ : prod W (tuplesDeRham X (Labels.{u} m)) ⟶ spreadPrestack X BG (Labels.{u} m)}
    {P₀ : StableHomotopy (isStableCategory_qcoh W) ⥤
      StableHomotopy (isStableCategory_halfTwisted L)}
    {P₁ : StableHomotopy (isStableCategory_qcoh (prod W (tuplesDeRham X (Labels.{u} m)))) ⥤
      StableHomotopy (isStableCategory_halfTwistedProd L (pointsStack X (Labels.{u} m)))}
    (hP : IsLabelledPair hS hG ρ P₀ P₁)
    {ℓ : StableHomotopy (isStableCategory_halfTwisted L) ⥤ _} {u : 𝟭 _ ⟶ ℓ}
    (hℓ : Triangulated.IsLocalisation (StableHomotopy.map _ (isStableCategory_qcoh _)
      c).kernel.leftOrthogonal u)
    {ℓ₁ : StableHomotopy (isStableCategory_halfTwistedProd L (pointsStack X (Labels.{u} m))) ⥤ _}
    {u₁ : 𝟭 _ ⟶ ℓ₁} (hℓ₁ : Triangulated.IsLocalisation (StableHomotopy.map _
      (isStableCategory_qcoh _) c₁).kernel.leftOrthogonal u₁) :
    IsLabelledPair hS hG ρ (P₀ ⋙ ℓ) (P₁ ⋙ ℓ₁) := by
  let C₀ := isStableCategory_qcoh (localSystems X BG)
  let D₀ := isStableCategory_halfTwisted L
  let C₁ := isStableCategory_qcoh (localSystemsWithTuples X BG (Labels.{u} m))
  let D₁ := isStableCategory_halfTwistedProd L (pointsStack X (Labels.{u} m))
  have hD₀ := isCocomplete_halfTwisted L
  have hD₁ := isCocomplete_halfTwistedProd L (pointsStack X (Labels.{u} m))
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (hC := D₀) hD₀
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (hC := D₁) hD₁
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (hC := C₀) (isCocomplete_qcoh _)
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (hC := C₁) (isCocomplete_qcoh _)
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u} (hC := D₀) (hD := C₀) hc₀
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u} (hC := D₁) (hD := C₁)
    hc.preservesSmallColimits
  have := FurtherTheory.StableHomotopy.preservesCoproducts (hC := D₀) (hD := C₀) hD₀ hc₀
  have := FurtherTheory.StableHomotopy.preservesCoproducts (hC := D₁) (hD := C₁) hD₁
    hc.preservesSmallColimits
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  refine ⟨fun {_ hm T} hT {T'} hT' {E} hE => ?_, fun j V A _ {O} hO {a} ha => ?_⟩
  · obtain ⟨Y, q, hq⟩ := exists_isPerfectCover_tuplesDeRham X (Labels.{u} m)
    obtain ⟨_, hT₀⟩ := exists_isPresentable_qcoh_tuplesDeRham X (Labels.{u} m)
    obtain ⟨n, hn⟩ := Operators.exists_tensorProduct
      (qcohMonoidal hm (localSystemsWithTuples X BG (Labels.{u} m)))
    have h₁ := isGeneratingProduct_halfTwisted hH hT hE hL
    have h₂ := isGeneratingProduct_sheaves hn hq hLS hT₀
    have := h₁.hasCompactGenerators.1
    obtain ⟨-, _, G, hG, hG'⟩ := h₂.hasCompactGenerators
    choose _ _ using StableHomotopy.exists_isTriangulated_map₂_obj
      (hA := isStableCategory_qcoh (tuplesDeRham X (Labels.{u} m))) (hC := D₀) (hD := D₁)
        h₁.preservesColimits
    have := StableHomotopy.preservesCoproducts_map₂_obj (hD₀ := D₀) (hD₁ := D₁)
      (hA := isStableCategory_qcoh (tuplesDeRham X (Labels.{u} m))) h₁.preservesColimits hD₀
    let p := StableHomotopy.map₂ (isStableCategory_qcoh (tuplesDeRham X (Labels.{u} m))) D₀ D₁ E
    let q := StableHomotopy.map₂ (isStableCategory_qcoh (tuplesDeRham X (Labels.{u} m))) C₀ C₁
      (exteriorSheaves n)
    have h₃ M : (q.obj M).PreservesZeroMorphisms :=
      have : (q.obj M).Additive := h₂.additive M
      inferInstance
    obtain ⟨i⟩ := hP.exterior hT hT' hE
    obtain ⟨j⟩ := he.exterior hT hn hE
    obtain ⟨κ⟩ := StableHomotopy.nonempty_map₂_iso (hC := D₀) (hD := C₁)
      (hA := isStableCategory_qcoh (tuplesDeRham X (Labels.{u} m)))
      (hc.areNaturallyEquivalent_exterior hI hU (leftFibrations_chains hH).1
        (Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ) hT hE hn)
    let κ' : p ⋙ (Functor.whiskeringRight _ _ _).obj (StableHomotopy.map D₁ C₁ c₁) ≅
        q ⋙ (Functor.whiskeringLeft _ _ _).obj (StableHomotopy.map D₀ C₀ c) :=
      eqToIso (StableHomotopy.map₂_comp E c₁).symm ≪≫ κ ≪≫
        eqToIso ((congrArg _ (whiskerLeft_exteriorSheaves c n).symm).trans
          (StableHomotopy.map₂_whiskerLeft _ c))
    obtain ⟨v⟩ := Triangulated.nonempty_whiskering_iso adj hG hG' adj₁ hℓ hℓ₁ p fun M =>
      ⟨q.obj M, h₃ M, ⟨κ'.app M⟩, ⟨j.app M⟩⟩
    exact ⟨Functor.isoWhiskerRight i ((Functor.whiskeringRight _ _ _).obj ℓ₁) ≪≫
      Functor.isoWhiskerRight v ((Functor.whiskeringLeft _ _ _).obj P₀)⟩
  · obtain ⟨_, h⟩ := exists_isPresentable_halfTwistedProd hH L (Labels.{u} m)
    have : LocallySmall.{u} (StableHomotopy D₁) := locallySmall_hoFunctor h.2.1
    obtain ⟨-, _, G, hG, hG'⟩ := hasCompactGenerators_localSystemsWithTuples hLS (Labels.{u} m)
    have ha' := ha.preservesSmallColimits hH
    obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u} (hC := D₁) (hD := D₁) ha'
    have := FurtherTheory.StableHomotopy.preservesCoproducts (hC := D₁) (hD := D₁) hD₁ ha'
    obtain ⟨t, ht, e⟩ := exists_tensorClass_eq_map
      (pullbackClass (restrictToTuple X BG (Labels.{u} m)) (sheafClass O))
    obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u} (hC := C₁) (hD := C₁) ht
    let τ : StableHomotopy C₁ ⥤ StableHomotopy C₁ :=
      Tori.tensorClass (pullbackClass (restrictToTuple X BG (Labels.{u} m)) (sheafClass O))
    have : τ.PreservesZeroMorphisms := by
      rw [show τ = StableHomotopy.map C₁ C₁ t from e]
      infer_instance
    obtain ⟨i⟩ := hP.action j V A hO ha
    obtain ⟨j⟩ := he.action j V A hO ha
    obtain ⟨κ⟩ := hc.nonempty_action_comp_iso ha
    obtain ⟨v⟩ := Triangulated.nonempty_kernelPart_iso (τ := τ) adj₁ hG hG' adj₁ hℓ₁ hℓ₁ _ κ j
    exact ⟨Functor.isoWhiskerRight i ℓ₁ ≪≫ Functor.isoWhiskerLeft P₁ v⟩

end SatakeTheory.CoarseFunctor

end
