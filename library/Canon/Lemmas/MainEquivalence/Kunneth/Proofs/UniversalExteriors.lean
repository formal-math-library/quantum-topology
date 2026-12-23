import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.TupleProducts

/-!
# Exterior products of universal arrows

Let two functors that preserve small colimits agree on exterior products with the sheaves on `T`,
and let the functor without `T` have a left adjoint.  If the exterior products generate, then the
exterior product of a unit of the adjunction with any sheaf on `T` is a universal arrow.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `MainEquivalence.isUniversalArrowTo_exterior`: exterior products that generate.
* `MainEquivalence.isUniversalArrowTo_tuples`: crystals on tuples of points.
-/

universe w u

open CategoryTheory Simplicial MonoidalCategory SSet InfinityCat InfinityCat.Operators
  DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory
  SatakeTheory.CoarseFunctor CategoryTheory.Triangulated CategoryTheory.Triangulated.CompactThick
  ExteriorProduct AlgebraicGeometry LanglandsStatement ClassicalLanglands SatakeTheory.Tori
  SatakeTheory.ModuleFibre
open CartesianMonoidalCategory (fst snd lift)
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory.StableHomotopy

variable [UnivLE.{w, u}] {A D₀ D₁ C₀ C₁ : SSet.{u}} {hA : IsStableCategory A}
  {hD₀ : IsStableCategory D₀} {hD₁ : IsStableCategory D₁} {hC₀ : IsStableCategory C₀}
  {hC₁ : IsStableCategory C₁}

/-- **Exterior products of units** are universal, under a Künneth formula. -/
theorem isUniversalArrowTo_of_products (cA : SSet.IsCocomplete.{w} A)
    (cD₀ : SSet.IsCocomplete.{w} D₀) (cD₁ : SSet.IsCocomplete.{w} D₁)
    (cC₀ : SSet.IsCocomplete.{w} C₀) (cC₁ : SSet.IsCocomplete.{w} C₁)
    {E : A ⊗ D₀ ⟶ D₁} (hE : PreservesColimitsInEachVariable.{w} E)
    {Q : A ⊗ C₀ ⟶ C₁} (hQ : PreservesColimitsInEachVariable.{w} Q)
    {c₀ : D₀ ⟶ C₀} (hc₀ : SSet.PreservesSmallColimits.{w} c₀)
    {c₁ : D₁ ⟶ C₁} (hc₁ : SSet.PreservesSmallColimits.{w} c₁)
    (κ : map₂ hA hD₀ hD₁ E ⋙ (Functor.whiskeringRight _ _ _).obj (map hD₁ hC₁ c₁) ≅
      map₂ hA hC₀ hC₁ Q ⋙ (Functor.whiskeringLeft _ _ _).obj (map hD₀ hC₀ c₀))
    {e₀ : StableHomotopy hC₀ ⥤ StableHomotopy hD₀} (adj₀ : e₀ ⊣ map hD₀ hC₀ c₀)
    [∀ M, ((map₂ hA hD₀ hD₁ E).obj M).Additive] [∀ M, ((map₂ hA hC₀ hC₁ Q).obj M).Additive]
    {𝒩 : ObjectProperty (StableHomotopy hA)} [𝒩.IsStableUnderShift ℤ]
    {ℳ : StableHomotopy hA → ObjectProperty (StableHomotopy hA)}
    {ι : StableHomotopy hA → StableHomotopy hA → Type*} (f : ∀ N M, ι N M → (N ⟶ M))
    (hp : ∀ N, 𝒩 N → ∀ X, factorsFiniteSums.{w} (StableHomotopy hD₀) X →
      factorsFiniteSums.{w} (StableHomotopy hD₁) (((map₂ hA hD₀ hD₁ E).obj N).obj X) ∧
        ∀ M, ℳ N M → ∀ G, Function.Bijective (sumMap (map₂ hA hD₀ hD₁ E) (f N M) X G))
    (hq : ∀ N, 𝒩 N → ∀ X, factorsFiniteSums.{w} (StableHomotopy hC₀) X →
      factorsFiniteSums.{w} (StableHomotopy hC₁) (((map₂ hA hC₀ hC₁ Q).obj N).obj X) ∧
        ∀ M, ℳ N M → ∀ G, Function.Bijective (sumMap (map₂ hA hC₀ hC₁ Q) (f N M) X G))
    (hD : ∀ N, 𝒩 N → ∀ Y, (products (map₂ hA hD₀ hD₁ E) (ℳ N)).localizingClosure.{w} Y)
    (hC : ∀ X, (factorsFiniteSums.{w} (StableHomotopy hC₀)).localizingClosure.{w} X)
    (hC' : ∀ Y, (products (map₂ hA hC₀ hC₁ Q) 𝒩).localizingClosure.{w} Y)
    (hT : ∀ N, 𝒩.localizingClosure.{w} N) (X : StableHomotopy hC₀) (N : StableHomotopy hA) :
    (map hD₁ hC₁ c₁).IsUniversalArrowTo (arrow κ (adj₀.unit.app X) N) := by
  have := FurtherTheory.StableHomotopy.hasCoproducts (hC := hA) cA
  have := FurtherTheory.StableHomotopy.hasCoproducts (hC := hD₀) cD₀
  have := FurtherTheory.StableHomotopy.hasCoproducts (hC := hD₁) cD₁
  have := FurtherTheory.StableHomotopy.hasCoproducts (hC := hC₀) cC₀
  have := FurtherTheory.StableHomotopy.hasCoproducts (hC := hC₁) cC₁
  obtain ⟨_, _⟩ := exists_isTriangulated_map (hC := hD₀) (hD := hC₀) hc₀
  obtain ⟨_, _⟩ := exists_isTriangulated_map (hC := hD₁) (hD := hC₁) hc₁
  have := FurtherTheory.StableHomotopy.preservesCoproducts (hC := hD₀) (hD := hC₀) cD₀ hc₀
  have := FurtherTheory.StableHomotopy.preservesCoproducts (hC := hD₁) (hD := hC₁) cD₁ hc₁
  choose _ _ using exists_isTriangulated_map₂_obj (hA := hA) (hC := hD₀) (hD := hD₁) hE
  choose _ _ using exists_isTriangulated_map₂_obj (hA := hA) (hC := hC₀) (hD := hC₁) hQ
  choose _ _ using exists_isTriangulated_map₂_flip_obj (hA := hA) (hC := hD₀) (hD := hD₁) hE
  choose _ _ using exists_isTriangulated_map₂_flip_obj (hA := hA) (hC := hC₀) (hD := hC₁) hQ
  have := preservesCoproducts_map₂_flip_obj (hA := hA) (hC := hD₀) (hD := hD₁) hE cA
  have := preservesCoproducts_map₂_flip_obj (hA := hA) (hC := hC₀) (hD := hC₁) hQ cA
  have := preservesCoproducts_map₂_obj (hA := hA) (hD₀ := hD₀) (hD₁ := hD₁) hE cD₀
  have := preservesCoproducts_map₂_obj (hA := hA) (hD₀ := hC₀) (hD₁ := hC₁) hQ cC₀
  have := isRightAdjoint_of_products κ adj₀ f hp hq hD hC hC'
  let adj₁ := Adjunction.ofIsRightAdjoint (map hD₁ hC₁ c₁)
  have := isIso_comparison κ adj₀ f hp hq hD hC adj₁ hT
  exact (isIso_comparison_iff κ adj₀ adj₁ X N).1 inferInstance

end SatakeTheory.StableHomotopy

namespace MainEquivalence

section Products

attribute [local instance] preadditiveColours hasShiftColours

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {W V T Z Z' Y : Prestack k} {q : Y ⟶ T}
  (hq : IsPerfectCover q) (hT : IsUniversallyLeftAdjointable (toPoint T))
  {D₀ D₁ C₀ C₁ : SSet.{u + 1}} {hD₀ : IsStableCategory D₀} {hD₁ : IsStableCategory D₁}
  {hC₀ : IsStableCategory C₀} {hC₁ : IsStableCategory C₁} {w : Z ⟶ W} {p : Z ⟶ T}
  {ι₀ : D₀ ⟶ (QCoh W : SSet.{u + 1})} {ι₁ : D₁ ⟶ (QCoh Z : SSet.{u + 1})}
  {E : (QCoh T : SSet.{u + 1}) ⊗ D₀ ⟶ D₁} (hE : IsGeneratingProduct hm w p hD₀ hD₁ ι₀ ι₁ E)
  {v : Z' ⟶ V} {p' : Z' ⟶ T} {j₀ : C₀ ⟶ (QCoh V : SSet.{u + 1})}
  {j₁ : C₁ ⟶ (QCoh Z' : SSet.{u + 1})} {Q : (QCoh T : SSet.{u + 1}) ⊗ C₀ ⟶ C₁}
  (hQ : IsGeneratingProduct hm v p' hC₀ hC₁ j₀ j₁ Q) {c₀ : D₀ ⟶ C₀}
  (hc₀ : SSet.PreservesSmallColimits.{u} c₀) {c₁ : D₁ ⟶ C₁}
  (hc₁ : SSet.PreservesSmallColimits.{u} c₁)
  (κ : StableHomotopy.map₂ (isStableCategory_qcoh T) hD₀ hD₁ E ⋙
      (Functor.whiskeringRight _ _ _).obj (StableHomotopy.map hD₁ hC₁ c₁) ≅
    StableHomotopy.map₂ (isStableCategory_qcoh T) hC₀ hC₁ Q ⋙
      (Functor.whiskeringLeft _ _ _).obj (StableHomotopy.map hD₀ hC₀ c₀))

include hq hT hE hQ hc₀ hc₁ in
/-- **Exterior products of units** are universal arrows, if exterior products generate. -/
theorem isUniversalArrowTo_exterior (hT' : HasCompactGenerators.{u} (ColoursQCoh hm T))
    (hS : ∀ N, (degreeZeroSources.{u}
      (StableHomotopy (isStableCategory_qcoh T))).localizingClosure.{u} N)
    {e₀ : StableHomotopy hC₀ ⥤ StableHomotopy hD₀} (adj₀ : e₀ ⊣ StableHomotopy.map hD₀ hC₀ c₀)
    (X : StableHomotopy hC₀) (N : StableHomotopy (isStableCategory_qcoh T)) :
    (StableHomotopy.map hD₁ hC₁ c₁).IsUniversalArrowTo (arrow κ (adj₀.unit.app X) N) := by
  have := hE.locallySmall_sheaves
  have := hQ.locallySmall_sheaves
  have := hE.locallySmall
  have := hQ.locallySmall
  have := hT'.1
  have := hE.additive
  have := hQ.additive
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (hC := isStableCategory_qcoh T)
    (isCocomplete_qcoh T)
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (hC := hC₀) hQ.left.isCocomplete
  obtain ⟨I, f, hf⟩ := exists_kunnethFamilies hm hq hT
  refine StableHomotopy.isUniversalArrowTo_of_products (isCocomplete_qcoh T) hE.left.isCocomplete
    hE.right.isCocomplete hQ.left.isCocomplete hQ.right.isCocomplete hE.preservesColimits
    hQ.preservesColimits hc₀ hc₁ κ adj₀ (𝒩 := degreeZeroSources.{u} _) (ℳ := MapsInDegreeZero) f
    (fun N hN X hX => ⟨hE.factorsFiniteSums_map₂ hq hN.1 hX,
      fun M hM => hf N M hN.1 hM hE.toIsExteriorProduct hX⟩)
    (fun N hN X hX => ⟨hQ.factorsFiniteSums_map₂ hq hN.1 hX,
      fun M hM => hf N M hN.1 hM hQ.toIsExteriorProduct hX⟩)
    (fun N hN => hE.localizingClosure_products hE.isZero hN.2 hq hT' hE.hasCompactGenerators)
    (fun X => ?_)
    (hQ.localizingClosure_products hQ.isZero hS hq hT' hQ.hasCompactGenerators) hS X N
  obtain ⟨_, G, hG, h⟩ := exists_localizingClosure hQ.hasCompactGenerators
  exact fun P _ hP => h X P ‹_› fun _ ⟨i, hi⟩ => hi ▸ hP _ (hG i)

end Products

section Tuples

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {L : StackLine (bunStack X (hopfGroup k H))} {BG : Prestack k} {ι : Type u} [Finite ι]
  [Nonempty ι]

/-- **Exterior products of units with crystals** on the tuples of points are universal arrows. -/
theorem isUniversalArrowTo_tuples (hG : HopfAlgebra.IsReductive k (A := H)) (hL : IsDetLine L)
    (hS : IsPerfectArtinStack (localSystems X BG)) {m}
    (hm' : (qcohMonoidal hm ((squareRootGerbe L).prod (pointsStack X ι)).deRham).IsTensorProduct m)
    {E : (QCoh (tuplesDeRham X ι) : SSet.{u + 1}) ⊗ (halfTwisted L : SSet.{u + 1}) ⟶
      halfTwistedProd L (pointsStack X ι)}
    (hE : E ≫ (halfTwistedProd L _).ι = lift
      (fst _ _ ≫ underlyingPullback (Tori.tuplePart (squareRootGerbe L) ι))
      (snd _ _ ≫ halfTwistedFst L (pointsStack X ι) ≫ (halfTwistedProd L _).ι) ≫ m) {m'}
    (hm'' : (qcohMonoidal hm (localSystemsWithTuples X BG ι)).IsTensorProduct m')
    {c₀ : (halfTwisted L : SSet.{u + 1}) ⟶ (QCoh (localSystems X BG) : SSet.{u + 1})}
    (hc₀ : SSet.PreservesSmallColimits.{u} c₀)
    {c₁ : (halfTwistedProd L (pointsStack X ι) : SSet.{u + 1}) ⟶
      (QCoh (localSystemsWithTuples X BG ι) : SSet.{u + 1})}
    (hc₁ : SSet.PreservesSmallColimits.{u} c₁)
    (κ : StableHomotopy.map₂ (isStableCategory_qcoh (tuplesDeRham X ι))
        (isStableCategory_halfTwisted L) (isStableCategory_halfTwistedProd L (pointsStack X ι)) E ⋙
          (Functor.whiskeringRight _ _ _).obj (StableHomotopy.map _ (isStableCategory_qcoh _) c₁) ≅
      StableHomotopy.map₂ (isStableCategory_qcoh (tuplesDeRham X ι))
          (isStableCategory_qcoh (localSystems X BG))
          (isStableCategory_qcoh (localSystemsWithTuples X BG ι)) (exteriorSheaves m') ⋙
        (Functor.whiskeringLeft _ _ _).obj (StableHomotopy.map _ _ c₀))
    {e₀ : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
      StableHomotopy (isStableCategory_halfTwisted L)}
    (adj₀ : e₀ ⊣ StableHomotopy.map _ _ c₀)
    (D : StableHomotopy (isStableCategory_qcoh (localSystems X BG)))
    (N : StableHomotopy (isStableCategory_qcoh (tuplesDeRham X ι))) :
    (StableHomotopy.map _ _ c₁).IsUniversalArrowTo (arrow κ (adj₀.unit.app D) N) := by
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  obtain ⟨Y, q, hq⟩ := exists_isPerfectCover_tuplesDeRham X ι
  obtain ⟨_, hT⟩ := exists_isPresentable_qcoh_tuplesDeRham X ι
  have := Fintype.ofFinite ι
  exact isUniversalArrowTo_exterior hq (isUniversallyLeftAdjointable_toPoint_tuplesDeRham X
    isUniversallyLeftAdjointable_projectiveLine ι) (isGeneratingProduct_halfTwisted hG hm' hE hL)
    (isGeneratingProduct_sheaves hm'' hq hS hT) hc₀ hc₁ κ (hasCompactGenerators_tuplesDeRham hm ι)
    (localizingClosure_degreeZeroSources_tuplesDeRham X ι) adj₀ D N

end Tuples

end MainEquivalence
