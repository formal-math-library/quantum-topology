import Canon.Lemmas.MainEquivalence.Kunneth.BijectiveProducts
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.TupleProducts

/-!
# Left adjoints and the maps from exterior products

Let a functor with tuples of points agree with one without them on exterior products.  If the left
adjoint of the latter is bijective on the maps from a compact object, then the left adjoint of the
former is bijective on the maps from its exterior products.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `MainEquivalence.nonempty_exterior_comp_iso`: the composites with the left adjoints.
* `MainEquivalence.homBijective_exterior`: the maps from exterior products.
* `MainEquivalence.homBijective_tuples`: exterior products with crystals on tuples of points.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory SSet InfinityCat InfinityCat.Operators
  DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory
  SatakeTheory.CoarseFunctor CategoryTheory.Triangulated CategoryTheory.Triangulated.CompactThick
  AlgebraicGeometry LanglandsStatement ClassicalLanglands SatakeTheory.Tori SatakeTheory.ModuleFibre
open CartesianMonoidalCategory (fst snd lift comp_lift whiskerLeft_fst_assoc whiskerLeft_snd_assoc)

noncomputable section

namespace MainEquivalence

section Products

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {W V T Z Z' Y : Prestack k}

attribute [local instance] preadditiveColours hasShiftColours

variable {q : Y ⟶ T} (hq : IsPerfectCover q) (hT : IsUniversallyLeftAdjointable (toPoint T))

variable {D₀ D₁ C₀ C₁ : SSet.{u + 1}} {hD₀ : IsStableCategory D₀} {hD₁ : IsStableCategory D₁}
  {hC₀ : IsStableCategory C₀} {hC₁ : IsStableCategory C₁} {w : Z ⟶ W} {p : Z ⟶ T}
  {ι₀ : D₀ ⟶ (QCoh W : SSet.{u + 1})} {ι₁ : D₁ ⟶ (QCoh Z : SSet.{u + 1})}
  {E : (QCoh T : SSet.{u + 1}) ⊗ D₀ ⟶ D₁} (hE : IsGeneratingProduct hm w p hD₀ hD₁ ι₀ ι₁ E)
  {v : Z' ⟶ V} {p' : Z' ⟶ T} {j₀ : C₀ ⟶ (QCoh V : SSet.{u + 1})}
  {j₁ : C₁ ⟶ (QCoh Z' : SSet.{u + 1})} {Q : (QCoh T : SSet.{u + 1}) ⊗ C₀ ⟶ C₁}
  (hQ : IsGeneratingProduct hm v p' hC₀ hC₁ j₀ j₁ Q) {c₀ : D₀ ⟶ C₀}
  (hc₀ : SSet.PreservesSmallColimits.{u} c₀) {c₁ : D₁ ⟶ C₁}
  (hc₁ : SSet.PreservesSmallColimits.{u} c₁)

omit [Quasicategory (DGAlgebra k)] in
/-- The composite of a functor with its left adjoint keeps exterior products. -/
theorem nonempty_exterior_comp_iso
    (h : AreNaturallyEquivalent (E ≫ c₁) ((QCoh T : SSet.{u + 1}) ◁ c₀ ≫ Q))
    {e₀ : StableHomotopy hC₀ ⥤ StableHomotopy hD₀} {e₁ : StableHomotopy hC₁ ⥤ StableHomotopy hD₁}
    (κ : StableHomotopy.map₂ (isStableCategory_qcoh T) hC₀ hC₁ Q ⋙
        (Functor.whiskeringRight _ _ _).obj e₁ ≅
      StableHomotopy.map₂ (isStableCategory_qcoh T) hD₀ hD₁ E ⋙
        (Functor.whiskeringLeft _ _ _).obj e₀) (N : StableHomotopy (isStableCategory_qcoh T)) :
    Nonempty ((StableHomotopy.map₂ (isStableCategory_qcoh T) hC₀ hC₁ Q).obj N ⋙
        e₁ ⋙ StableHomotopy.map hD₁ hC₁ c₁ ≅ (e₀ ⋙ StableHomotopy.map hD₀ hC₀ c₀) ⋙
          (StableHomotopy.map₂ (isStableCategory_qcoh T) hC₀ hC₁ Q).obj N) := by
  obtain ⟨i⟩ := StableHomotopy.nonempty_map₂_iso (hA := isStableCategory_qcoh T) (hC := hD₀)
    (hD := hC₁) h
  rw [StableHomotopy.map₂_comp (hD := hD₁), StableHomotopy.map₂_whiskerLeft (hC := hC₀)] at i
  exact ⟨Functor.isoWhiskerRight (κ.app N) (StableHomotopy.map hD₁ hC₁ c₁) ≪≫
    Functor.isoWhiskerLeft e₀ (i.app N)⟩

include hq hT hE hQ hc₀ hc₁

/-- **The maps from exterior products**: a left adjoint is bijective on them, if the left adjoint
without `T` is bijective on the maps from the first factor. -/
theorem homBijective_exterior (hT' : HasCompactGenerators.{u} (ColoursQCoh hm T))
    (hS : ∀ N, (degreeZeroSources.{u}
      (StableHomotopy (isStableCategory_qcoh T))).localizingClosure.{u} N)
    {e₀ : StableHomotopy hC₀ ⥤ StableHomotopy hD₀} (adj₀ : e₀ ⊣ StableHomotopy.map hD₀ hC₀ c₀)
    {e₁ : StableHomotopy hC₁ ⥤ StableHomotopy hD₁} (adj₁ : e₁ ⊣ StableHomotopy.map hD₁ hC₁ c₁)
    (κ : StableHomotopy.map₂ (isStableCategory_qcoh T) hC₀ hC₁ Q ⋙
        (Functor.whiskeringRight _ _ _).obj e₁ ≅
      StableHomotopy.map₂ (isStableCategory_qcoh T) hD₀ hD₁ E ⋙
        (Functor.whiskeringLeft _ _ _).obj e₀)
    {A : StableHomotopy hC₀} (hA : factorsFiniteSums.{u} _ A) (hA' : e₀.homBijective A) (N) :
    e₁.homBijective (((StableHomotopy.map₂ (isStableCategory_qcoh T) hC₀ hC₁ Q).obj N).obj A) := by
  have := hE.locallySmall_sheaves
  have := hQ.locallySmall_sheaves
  have := hE.locallySmall
  have := hQ.locallySmall
  have := hT'.1
  have := hE.additive
  have := hQ.additive
  have cT := isCocomplete_qcoh T
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (hC := isStableCategory_qcoh T) cT
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (hC := hD₀) hE.left.isCocomplete
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (hC := hD₁) hE.right.isCocomplete
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (hC := hC₀) hQ.left.isCocomplete
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (hC := hC₁) hQ.right.isCocomplete
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := hD₀) (hD := hC₀) hc₀
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := hD₁) (hD := hC₁) hc₁
  have := FurtherTheory.StableHomotopy.preservesCoproducts.{u, u + 1} (hC := hD₀) (hD := hC₀)
    hE.left.isCocomplete hc₀
  choose _ _ using StableHomotopy.exists_isTriangulated_map₂_obj (hA := isStableCategory_qcoh T)
    (hC := hC₀) (hD := hC₁) hQ.preservesColimits
  choose _ _ using StableHomotopy.exists_isTriangulated_map₂_flip_obj
    (hA := isStableCategory_qcoh T) (hC := hC₀) (hD := hC₁) hQ.preservesColimits
  have := StableHomotopy.preservesCoproducts_map₂_flip_obj (hA := isStableCategory_qcoh T)
    (hC := hC₀) (hD := hC₁) hQ.preservesColimits cT
  have := adj₀.left_adjoint_additive
  let := adj₁.leftAdjointCommShift ℤ
  have := adj₁.commShift_of_rightAdjoint ℤ
  have := adj₁.isTriangulated_leftAdjoint
  have := adj₁.leftAdjoint_preservesColimits
  obtain ⟨I, f, hf⟩ := exists_kunnethFamilies hm hq hT
  have hl : e₁.homBijective.IsLocalizing.{u} :=
    { isClosedUnderCoproducts := fun J =>
        e₁.isClosedUnderColimitsOfShape_homBijective (Discrete J) }
  refine hS N _ (e₁.homBijective.isLocalizing_inverseImage
    ((StableHomotopy.map₂ (isStableCategory_qcoh T) hC₀ hC₁ Q).flip.obj A)) fun N hN => ?_
  have hA₁ := factorsFiniteSums_obj adj₀ hA
  exact homBijective_product κ hA' (hQ.factorsFiniteSums_map₂ hq hN.1 hA)
    (hE.factorsFiniteSums_map₂ hq hN.1 hA₁)
    (hQ.localizingClosure_products hQ.isZero hN.2 hq hT' hQ.hasCompactGenerators)
    (f N) (fun M hM G => hf N M hN.1 hM hQ.toIsExteriorProduct hA G)
    fun M hM G => hf N M hN.1 hM hE.toIsExteriorProduct hA₁ G

end Products

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {L : StackLine (bunStack X (hopfGroup k H))} {BG : Prestack k} {ι : Type u} [Finite ι]
  [Nonempty ι]

omit [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] [Algebra.FiniteType k H]
  [IsSmoothProjectiveCurve X.hom] [Quasicategory (DGAlgebra k)] [Finite ι] [Nonempty ι] in
/-- The composite of a functor with its left adjoint keeps exterior products with crystals on tuples
of points. -/
theorem nonempty_tuples_comp_iso
    {E : (QCoh (tuplesDeRham X ι) : SSet.{u + 1}) ⊗ (halfTwisted L : SSet.{u + 1}) ⟶
      halfTwistedProd L (pointsStack X ι)} {m'}
    {c₀ : (halfTwisted L : SSet.{u + 1}) ⟶ (QCoh (localSystems X BG) : SSet.{u + 1})}
    {c₁ : (halfTwistedProd L (pointsStack X ι) : SSet.{u + 1}) ⟶
      (QCoh (localSystemsWithTuples X BG ι) : SSet.{u + 1})}
    (h : AreNaturallyEquivalent (E ≫ c₁) (lift
      (fst _ _ ≫ underlyingPullback (prod.snd (localSystems X BG) (tuplesDeRham X ι)))
        (snd _ _ ≫ c₀ ≫ underlyingPullback (forgetTuple X BG ι)) ≫ m'))
    {e₀ : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
      StableHomotopy (isStableCategory_halfTwisted L)}
    {e₁ : StableHomotopy (isStableCategory_qcoh (localSystemsWithTuples X BG ι)) ⥤
      StableHomotopy (isStableCategory_halfTwistedProd L (pointsStack X ι))}
    (κ : StableHomotopy.map₂ (isStableCategory_qcoh (tuplesDeRham X ι))
          (isStableCategory_qcoh (localSystems X BG))
          (isStableCategory_qcoh (localSystemsWithTuples X BG ι)) (exteriorSheaves m') ⋙
          (Functor.whiskeringRight _ _ _).obj e₁ ≅
        StableHomotopy.map₂ (isStableCategory_qcoh (tuplesDeRham X ι))
            (isStableCategory_halfTwisted L)
            (isStableCategory_halfTwistedProd L (pointsStack X ι)) E ⋙
          (Functor.whiskeringLeft _ _ _).obj e₀)
    (N : StableHomotopy (isStableCategory_qcoh (tuplesDeRham X ι))) :
    Nonempty ((StableHomotopy.map₂ (isStableCategory_qcoh (tuplesDeRham X ι))
        (isStableCategory_qcoh (localSystems X BG))
        (isStableCategory_qcoh (localSystemsWithTuples X BG ι)) (exteriorSheaves m')).obj N ⋙
          e₁ ⋙ StableHomotopy.map _ (isStableCategory_qcoh _) c₁ ≅
      (e₀ ⋙ StableHomotopy.map _ (isStableCategory_qcoh _) c₀) ⋙
        (StableHomotopy.map₂ (isStableCategory_qcoh (tuplesDeRham X ι))
          (isStableCategory_qcoh (localSystems X BG))
          (isStableCategory_qcoh (localSystemsWithTuples X BG ι)) (exteriorSheaves m')).obj N) := by
  have e : (QCoh (tuplesDeRham X ι) : SSet.{u + 1}) ◁ c₀ ≫ lift
      (fst _ _ ≫ underlyingPullback (prod.snd (localSystems X BG) (tuplesDeRham X ι)))
      (snd _ _ ≫ underlyingPullback (prod.fst (localSystems X BG) (tuplesDeRham X ι))) = lift
      (fst _ _ ≫ underlyingPullback (prod.snd (localSystems X BG) (tuplesDeRham X ι)))
      (snd _ _ ≫ c₀ ≫ underlyingPullback (forgetTuple X BG ι)) := by
    rw [comp_lift, whiskerLeft_fst_assoc, whiskerLeft_snd_assoc]
    rfl
  exact nonempty_exterior_comp_iso ((congrArg (AreNaturallyEquivalent _)
    ((congrArg (· ≫ m') e.symm).trans (Category.assoc _ _ _))).mp h) κ N

/-- **The maps from exterior products with crystals on tuples of points.** -/
theorem homBijective_tuples (hG : HopfAlgebra.IsReductive k (A := H)) (hL : IsDetLine L)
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
    {e₀ : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
      StableHomotopy (isStableCategory_halfTwisted L)}
    (adj₀ : e₀ ⊣ StableHomotopy.map _ _ c₀)
    {e₁ : StableHomotopy (isStableCategory_qcoh (localSystemsWithTuples X BG ι)) ⥤
      StableHomotopy (isStableCategory_halfTwistedProd L (pointsStack X ι))}
    (adj₁ : e₁ ⊣ StableHomotopy.map _ _ c₁)
    (κ : StableHomotopy.map₂ (isStableCategory_qcoh (tuplesDeRham X ι))
          (isStableCategory_qcoh (localSystems X BG))
          (isStableCategory_qcoh (localSystemsWithTuples X BG ι)) (exteriorSheaves m') ⋙
          (Functor.whiskeringRight _ _ _).obj e₁ ≅
        StableHomotopy.map₂ (isStableCategory_qcoh (tuplesDeRham X ι))
            (isStableCategory_halfTwisted L)
            (isStableCategory_halfTwistedProd L (pointsStack X ι)) E ⋙
          (Functor.whiskeringLeft _ _ _).obj e₀)
    {A : StableHomotopy (isStableCategory_qcoh (localSystems X BG))}
    (hA : factorsFiniteSums.{u} _ A) (hA' : e₀.homBijective A)
    (N : StableHomotopy (isStableCategory_qcoh (tuplesDeRham X ι))) :
    e₁.homBijective (((StableHomotopy.map₂ (isStableCategory_qcoh (tuplesDeRham X ι))
      (isStableCategory_qcoh (localSystems X BG))
      (isStableCategory_qcoh (localSystemsWithTuples X BG ι)) (exteriorSheaves m')).obj N).obj
        A) := by
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  obtain ⟨Y, q, hq⟩ := exists_isPerfectCover_tuplesDeRham X ι
  obtain ⟨_, hT⟩ := exists_isPresentable_qcoh_tuplesDeRham X ι
  have := Fintype.ofFinite ι
  exact homBijective_exterior hq (isUniversallyLeftAdjointable_toPoint_tuplesDeRham X
    isUniversallyLeftAdjointable_projectiveLine ι) (isGeneratingProduct_halfTwisted hG hm' hE hL)
    (isGeneratingProduct_sheaves hm'' hq hS hT) hc₀ hc₁ (hasCompactGenerators_tuplesDeRham hm ι)
    (localizingClosure_degreeZeroSources_tuplesDeRham X ι) adj₀ adj₁ κ hA hA' N

end MainEquivalence
