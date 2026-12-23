import Canon.Lemmas.MainEquivalence.FacedProducts.Functors
import Canon.Lemmas.MainEquivalence.FacedProducts.Proofs.LoopProducts
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.Proofs.MonoidalSatake

/-!
# Products of the crystals of the Satake category

The crystals of the Satake category on pairs of bundles on a disc have natural and associative
universal products on chains of three bundles.

## Main result

* `SatakeTheory.exists_product_satake`
-/

universe v w u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands HopfAlgebra
  LanglandsStatement LanglandsSpectral DerivedGeometry InfinityCat MainEquivalence LanglandsTheory
open LanglandsTheory.CrystalPoint (smooth_of_fullSubcategory isSeparated_of_fullSubcategory)
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (pullbackClass sheafClass sheafPullback)
open DerivedGeometry.SmoothCrystals (fromKFlat qcQuasiIso)
open SatakeTheory.OneLabel

namespace SatakeTheory

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory additiveColours
  additiveCrystals

/-- A functor is full if it is full on endomorphisms. -/
theorem full_of_surjective_end {C D : Type*} [Category* C] [Category* D]
    [Limits.HasZeroMorphisms C] [Limits.HasBinaryBiproducts C] {F : C ⥤ D}
    (h : ∀ A, Function.Surjective (F.map : (A ⟶ A) → _)) : F.Full where
  map_surjective {A B} f := by
    obtain ⟨g, hg⟩ := h (A ⊞ B)
      (F.map Limits.biprod.fst ≫ f ≫ F.map Limits.biprod.inr)
    exact ⟨Limits.biprod.inl ≫ g ≫ Limits.biprod.snd, by
      simp only [F.map_comp, hg, Category.assoc]
      rw [← F.map_comp_assoc, ← F.map_comp]
      simp⟩

/-- A universal arrow of crystals gives a universal product. -/
theorem exists_isUniversalArrowTo_of_crystals {k H : Type u} [Field k] [CharZero k] [CommRing H]
    [HopfAlgebra k H] {A B N : Crystals (loopPrestack k H (Fin 2))}
    (h : ∀ K : Crystals (loopPrestack k H (Fin 3)), sheafClass K.as.as =
        pullbackClass (deRhamMap (bundlePair k H (0 : Fin 3) 1)) (sheafClass A.as.as) *
          pullbackClass (deRhamMap (bundlePair k H (1 : Fin 3) 2)) (sheafClass B.as.as) →
      ∃ η : K ⟶ (sheafPullback (deRhamMap (bundlePair k H (0 : Fin 3) 2))).obj N,
        (sheafPullback (deRhamMap (bundlePair k H (0 : Fin 3) 2))).IsUniversalArrowTo η) :
    ∃ m : (loopSpaces k H).Mul (𝒞 := fun Y => sheafColours Y) (fun f => colourPullback f)
        ((toSheafColours _).obj A) ((toSheafColours _).obj B) ((toSheafColours _).obj N),
      (colourPullback ((loopSpaces k H).pair 0 2)).IsUniversalArrowTo m := by
  have : (toSheafColours (loopPrestack k H (Fin 2)).deRham).IsEquivalence :=
    Operators.isEquivalence_underlyingToColours _
  have : (toSheafColours (loopPrestack k H (Fin 3)).deRham).IsEquivalence :=
    Operators.isEquivalence_underlyingToColours _
  let i := (toSheafColours (loopPrestack k H (Fin 3)).deRham).objObjPreimageIso
    ((colourPullback (deRhamMap (bundlePair k H (0 : Fin 3) 1))).obj ((toSheafColours _).obj A) ⊗
      (colourPullback (deRhamMap (bundlePair k H (1 : Fin 3) 2))).obj ((toSheafColours _).obj B))
  obtain ⟨η, hη⟩ := h _ (sheafClass_eq_of_iso i)
  exact ⟨_, (Functor.IsUniversalArrowTo.precomp_iff i.inv _).2
    ((isUniversalArrowTo_colourPullback_iff _ η).2 hη)⟩

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : IsReductive k H) {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (𝒜 : HalfFormAtlas X) (F : AdjointForm k H) {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  (hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  [SSet.InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]

omit [Algebra.FinitePresentation k H] in
/-- The colours of a functor over one label that comes from crystals on pairs of bundles. -/
theorem nonempty_colours_iso_of_eq [SSet.Quasicategory (DGAlgebra k)]
    [SSet.Quasicategory (correspondenceFamily (UnitAssociative.spaceOperations k H X)
      (UnitAssociative.spaceAlgebras k H X) (moduleFamilyProj k))]
    {hq : IsCoCartesianFamily (moduleFamilyProj k)}
    (T : ∀ n, (testChainPoints hH 𝒜 F n).Evaluation hq) {C : Type v} [Category.{w} C]
    [MonoidalCategory C] {U : C ⥤ Crystals (loopPrestack k H (Fin 2))}
    {R : OneLabelFunctor C (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)))}
    (hR : R.toFunctor = U ⋙ stepSheaf hH 𝒜 F hL) :
    Nonempty ((testValues hH 𝒜 F T).colours (G := R.toFunctor) (fun f => R.isHomLift_map f)
      (OrderIso.refl (Fin 2)).toOrderEmbedding ≅
        loopColours U ⋙ colourPullback (deRhamMap (testLoops hH 𝒜 F 0))) := by
  cases R
  cases hR
  exact nonempty_colours_iso hH 𝒜 F T hL U

variable {ρ : MatrixRealisation k H} (hρ : IsSelfDual ρ)
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    SSet.hoFunctor.obj (Prestack.QCoh (CrystalPoint.schemePrestack Y.obj).deRham : SSet.{u + 1})}
  (hE : ∀ Y, IsCrystalComparison Y (E Y))
  (hloc : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    (fromKFlat Y.obj ⋙ DerivedCategory.Q).IsLocalization
      ((qcQuasiIso Y.obj).inverseImage (fromKFlat Y.obj)))
  (hpull : ∀ {Y Z : (smoothSeparatedFiniteType k).FullSubcategory} (f : Z ⟶ Y),
    Nonempty (transferKFlat f.hom ⋙ (fromKFlat Z.obj ⋙ DerivedCategory.Q) ⋙ E Z ≅
      ((fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y) ⋙
        (SSet.hoFunctor.map (Prestack.underlyingPullback
          ((Prestack.schemeDeRham k).map f.hom))).toFunctor))
  (hET : TakesExternalProducts E)
  {hP : ∀ N M, ρ.IsSatakeModule P N M →
    ρ.IsSatakeModule P (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
  {L : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
    (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP}
  (hLE : L.crystal = levelCrystal ρ P E) [MonoidalCategory (ρ.SatakeCategory P)]
  [MonoidalPreadditive (ρ.SatakeCategory P)] [MonoidalLinear k (ρ.SatakeCategory P)]
  (hM : ρ.HasConvolutionMembers P) (hss : ∀ A, ρ.IsSumOfIntersectionCohomology P A)
  {A : Type u} [CommRing A] [HopfAlgebra k A] [TensorCat.IsSemisimple (FDComod.{u, u} k A)]
  (S : FDComod.{u, u} k A ⥤ ρ.SatakeCategory P) [S.Monoidal] [S.IsEquivalence] [S.Additive]
  [S.Linear k]

include hH 𝒜 F hL hρ hE hloc hpull hET hLE hM hss

/-- **The crystals of the Satake category** have natural and associative universal products. -/
theorem exists_product_satake
    (M : LoopMultiplication (PullbackComp.sheaves k) (satakeCrystal L ⋙ toSheafColours _)) :
    ∃ μ : (loopSpaces k H).Product (PullbackComp.sheaves k) (loopColours (S ⋙ satakeCrystal L)),
      μ.IsUniversal := by
  have : TensorCat.IsLocallyFinite k (FDComod.{u, u} k A) :=
    { abelian := ⟨inferInstance, rfl⟩
      finite_hom := fun M N => inferInstanceAs (Module.Finite k (FDComod.homSubmodule M N))
      hasFiniteLength := FDComod.hasFiniteLength }
  have : S.asEquivalence.functor.Additive := ‹S.Additive›
  have : S.asEquivalence.functor.Linear k := ‹S.Linear k›
  have := TensorCat.IsLocallyFinite.of_equivalence k S.asEquivalence
  have := TensorCat.IsSemisimple.of_isEquivalence S
  have := simple_obj S (𝟙_ (FDComod.{u, u} k A))
  have : Simple (𝟙_ (ρ.SatakeCategory P)) := Simple.of_iso (Functor.Monoidal.εIso S)
  have : (satakeCrystal L).Additive := L.additive_toCrystals
    (fun n => hLE ▸ additive_levelCrystal ρ P (fun Z => (hE Z).isEquivalence) n) _ _ _ _
  have : (toSheafColours (loopPrestack k H (Fin 2)).deRham).IsEquivalence :=
    Operators.isEquivalence_underlyingToColours _
  have : Limits.HasBinaryBiproducts (ρ.SatakeCategory P) := by
    obtain ⟨ab, -⟩ := TensorCat.IsLocallyFinite.abelian (k := k) (C := ρ.SatakeCategory P)
    have : Limits.HasBinaryProducts (ρ.SatakeCategory P) := inferInstance
    exact Limits.HasBinaryBiproducts.of_hasBinaryProducts
  have : (satakeCrystal L).Full := full_of_surjective_end fun _ =>
    surjective_satakeCrystal_map hH hE hLE _
  have huniv (V W : ρ.SatakeCategory P) := exists_isUniversalArrowTo_of_crystals fun _ =>
    exists_universalArrow_of_hasUniversalProduct hH hE hLE
      (hasUniversalProduct hH hE hloc hpull hET hρ hLE hM hss V W)
  obtain ⟨G, hG⟩ := exists_oneLabelFunctor_stepSheaf hH 𝒜 F hL M
    (existsUnique_stepSheaf_map hH 𝒜 F P hL hρ hE hloc hpull L hLE) fun V W =>
      hasUniversalTest_satakeCrystal hH 𝒜 F hE hLE
        (hasUniversalProduct hH hE hloc hpull hET hρ hLE hM hss V W)
  have := quasicategory_dgAlgebra k
  have hq : IsCoCartesianFamily (moduleFamilyProj k) := isCoCartesianFamily_moduleFamilyProj k
  have : SSet.Quasicategory (correspondenceFamily (UnitAssociative.spaceOperations k H X)
    (UnitAssociative.spaceAlgebras k H X) (moduleFamilyProj k)) :=
    quasicategory_localHeckeSheaves hH
  have T n : (testChainPoints hH 𝒜 F n).Evaluation hq :=
    (PlacedPoints.nonempty_evaluation _ hq).some
  obtain ⟨κ₀⟩ := nonempty_colours_iso_of_eq hH 𝒜 F hL T (R := G) hG
  obtain ⟨μ, -, h, -⟩ := exists_loopProduct hH 𝒜 F T G κ₀ (fun V => by
      rw [hG]
      exact halfTwisted_stepSheaf hH 𝒜 F hL ((satakeCrystal L).obj V)) (by
        unfold OneLabelFunctor.IsFullyFaithful
        rw [hG]
        intro V W
        exact existsUnique_stepSheaf_map hH 𝒜 F P hL hρ hE hloc hpull L hLE) huniv
      fun V W Z => hasAssociativeProducts_of_levels M (huniv W Z).choose_spec
        (huniv V (W ⊗ Z)).choose_spec
  exact ⟨μ.precomp S, fun V W => (Functor.IsUniversalArrowTo.postcomp_iff _ _).2 (h _ _)⟩

end SatakeTheory
