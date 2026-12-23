import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.StratumPush
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.TupleProducts

/-!
# Direct images of exterior products along affine maps

Let `s` be an affine map of perfect Artin stacks.  Then direct images along the product of `s` with
the tuples of points take the exterior product of two sheaves to that of the direct image along `s`
and the second sheaf.

See more: Ben-Zvi, Francis and Nadler (J. Amer. Math. Soc. 23, 2010), Proposition 3.10.

## Main results

* `MainEquivalence.areNaturallyEquivalent_exteriorSheaves`: inverse images of exterior products.
* `MainEquivalence.preservesCoproducts_of_hasPerfectFibres`: direct images preserve coproducts.
* `MainEquivalence.nonempty_pushforward_iso_tuples`: direct images of exterior products.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory SSet InfinityCat InfinityCat.Operators
  DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory
  SatakeTheory.CoarseFunctor SatakeTheory.Tori AlgebraicGeometry LanglandsStatement
open CartesianMonoidalCategory (fst snd comp_lift_assoc whiskerLeft_fst_assoc whiskerLeft_snd_assoc)
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {S W T : Prestack k}

section Pullback

variable [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)} {m}
  (hm' : (qcohMonoidal hm (prod W T)).IsTensorProduct m) {m'}
  (hm'' : (qcohMonoidal hm (prod S T)).IsTensorProduct m')

include hm' hm''

/-- **Inverse images of exterior products** along the product of a map with the identity. -/
theorem areNaturallyEquivalent_exteriorSheaves (s : S ⟶ W) :
    AreNaturallyEquivalent (exteriorSheaves m ≫ underlyingPullback (prod.map s (𝟙 T)))
      ((QCoh T : SSet.{u + 1}) ◁ underlyingPullback s ≫ exteriorSheaves m') := by
  have : Quasicategory (QCoh (prod S T) : SSet.{u + 1}) :=
    (underlyingQCat (qcohMonoidal hm (prod S T))).property
  have h := areNaturallyEquivalent_lift_comp_tensor (C := qcohMonoidal hm (prod W T))
    (D := qcohMonoidal hm (prod S T)) (f := Prestack.pullback (prod.map s (𝟙 T)))
    (isSymMonFunctor_pullback hm _) hm' hm''
    (fst (QCoh T : SSet.{u + 1}) (QCoh W : SSet.{u + 1}) ≫ underlyingPullback (prod.snd W T))
    (snd _ _ ≫ underlyingPullback (prod.fst W T))
  refine h.symm.trans ((congrArg (AreNaturallyEquivalent _) ?_).mp (areNaturallyEquivalent_refl _))
  have e₁ : underlyingPullback (prod.snd W T) ≫ underlyingPullback (prod.map s (𝟙 T)) =
      underlyingPullback (prod.snd S T) := by
    rw [← Prestack.underlyingPullback_comp, prod.map_snd, Category.comp_id]
  have e₂ : underlyingPullback (prod.fst W T) ≫ underlyingPullback (prod.map s (𝟙 T)) =
      underlyingPullback s ≫ underlyingPullback (prod.fst S T) := by
    rw [← Prestack.underlyingPullback_comp, ← Prestack.underlyingPullback_comp, prod.map_fst]
  rw [exteriorSheaves, comp_lift_assoc, whiskerLeft_fst_assoc, whiskerLeft_snd_assoc, ← e₂, ← e₁]
  rfl

end Pullback

/-- **Direct images along maps with perfect fibres** preserve coproducts. -/
theorem preservesCoproducts_of_hasPerfectFibres {s : S ⟶ W} (hs : HasPerfectFibres s)
    {r : StableHomotopy (isStableCategory_qcoh S) ⥤ StableHomotopy (isStableCategory_qcoh W)}
    (adj : StableHomotopy.map _ _ (underlyingPullback s) ⊣ r) (J : Type u) :
    Limits.PreservesColimitsOfShape (Discrete J) r := by
  have := quasicategory_dgAlgebra k
  obtain ⟨G, ⟨a⟩, hG⟩ := exists_cocontinuous_pushforward_of_perfect_fibres s hs
    (isStableCategory_qcoh S).quasicategory (isStableCategory_qcoh W).quasicategory
  have := FurtherTheory.StableHomotopy.preservesCoproducts (hC := isStableCategory_qcoh S)
    (hD := isStableCategory_qcoh W) (isCocomplete_qcoh S) hG J
  exact Limits.preservesColimitsOfShape_of_natIso
    (Adjunction.rightAdjointUniq a.homotopyCategoryAdjunction adj :
      StableHomotopy.map (isStableCategory_qcoh S) (isStableCategory_qcoh W) G.hom ≅ r)

omit [CharZero k] in
/-- Products of affine morphisms with the identity are affine. -/
theorem isAffineMorphism_prodMap {s : S ⟶ W} (hs : IsAffineMorphism (Hom.points s)) :
    IsAffineMorphism (Hom.points (prod.map s (𝟙 T))) := by
  have := animatedAlgebras.quasicategory k
  have := pointSlice.quasicategory_base W
  have := pointSlice.quasicategory_base (prod W T)
  exact hs.of_isPullback (isPullback_prodMap_fst s T).flip
    (MorphismProperty.pullback_fst (P := SSet.leftHornInclusions.rlp) _ _ T.property)

variable (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom] (ι : Type u)
  [Finite ι] [Nonempty ι] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)}

/-- **Direct images of exterior products** with crystals on the tuples of points. -/
theorem nonempty_pushforward_iso_tuples (hS : IsPerfectArtinStack S) (hW : IsPerfectArtinStack W)
    {s : S ⟶ W} (hs : IsAffineMorphism (Hom.points s)) {m}
    (hm' : (qcohMonoidal hm (prod W (tuplesDeRham X ι))).IsTensorProduct m) {m'}
    (hm'' : (qcohMonoidal hm (prod S (tuplesDeRham X ι))).IsTensorProduct m')
    {r₀ : StableHomotopy (isStableCategory_qcoh S) ⥤ StableHomotopy (isStableCategory_qcoh W)}
    (adj₀ : StableHomotopy.map _ _ (underlyingPullback s) ⊣ r₀)
    {r₁ : StableHomotopy (isStableCategory_qcoh (prod S (tuplesDeRham X ι))) ⥤
      StableHomotopy (isStableCategory_qcoh (prod W (tuplesDeRham X ι)))}
    (adj₁ : StableHomotopy.map _ _ (underlyingPullback (prod.map s (𝟙 _))) ⊣ r₁) :
    Nonempty (StableHomotopy.map₂ (isStableCategory_qcoh (tuplesDeRham X ι))
          (isStableCategory_qcoh W) (isStableCategory_qcoh _) (exteriorSheaves m) ⋙
        (Functor.whiskeringLeft _ _ _).obj r₀ ≅
      StableHomotopy.map₂ (isStableCategory_qcoh (tuplesDeRham X ι)) (isStableCategory_qcoh S)
          (isStableCategory_qcoh _) (exteriorSheaves m') ⋙
        (Functor.whiskeringRight _ _ _).obj r₁) := by
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  obtain ⟨Y, q, hq⟩ := exists_isPerfectCover_tuplesDeRham X ι
  obtain ⟨_, hT⟩ := exists_isPresentable_qcoh_tuplesDeRham X ι
  have := Fintype.ofFinite ι
  have := preservesCoproducts_of_hasPerfectFibres (hasPerfectFibres_of_isAffineMorphism hs) adj₀
  have := preservesCoproducts_of_hasPerfectFibres
    (hasPerfectFibres_of_isAffineMorphism (isAffineMorphism_prodMap hs)) adj₁
  exact nonempty_rightAdjoint_iso hq (isUniversallyLeftAdjointable_toPoint_tuplesDeRham X
    isUniversallyLeftAdjointable_projectiveLine ι) (isGeneratingProduct_sheaves hm' hq hW hT)
    (isGeneratingProduct_sheaves hm'' hq hS hT) (preservesSmallColimits_underlyingPullback_field _)
    (preservesSmallColimits_underlyingPullback_field _)
    (areNaturallyEquivalent_exteriorSheaves hm' hm'' s)
    (localizingClosure_degreeZeroTargets_tuplesDeRham X ι) adj₀ adj₁

end MainEquivalence
