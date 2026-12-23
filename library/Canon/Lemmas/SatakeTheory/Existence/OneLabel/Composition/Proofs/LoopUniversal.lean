import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Composition.FramedSquares
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Composition.Proofs.AddedAdjoints
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Composition.Proofs.DetectedCrystals

/-!
# Universal products on chains of three bundles

The product of the crystals of two objects of the Satake category on chains of three bundles has a
universal arrow to the crystal of their product on the outer bundles.

## Main result

* `SatakeTheory.OneLabel.exists_universalArrow_of_hasUniversalProduct`
-/

noncomputable section

universe w u

open CategoryTheory Limits Opposite AlgebraicGeometry DerivedGeometry LanglandsStatement
  LanglandsSatake HopfAlgebra MonoidalCategory
open ClassicalLanglands (pushforwardDModule)
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open LanglandsSpectral (deRhamMap_comp')
open DerivedGeometry.Prestack (QCoh pullbackClass sheafClass)
open LanglandsTheory.CrystalPoint (isSeparated_of_fullSubcategory schemePrestack
  smooth_of_fullSubcategory)

namespace SatakeTheory.OneLabel

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

/-- The class of a pullback of a product. -/
theorem sheafClass_crystalPullback_eq_mul {k : Type u} [Field k] [CharZero k]
    {T' T T₁ T₂ : ClassicalPrestack k} (F : T'.toBasedCategory ⥤ᵇ T.toBasedCategory)
    {G₁ : T.toBasedCategory ⥤ᵇ T₁.toBasedCategory} {G₂ : T.toBasedCategory ⥤ᵇ T₂.toBasedCategory}
    {K : Crystals T} {c₁ c₂} (hK : sheafClass K.as.as =
      pullbackClass (deRhamMap G₁) c₁ * pullbackClass (deRhamMap G₂) c₂) :
    sheafClass ((crystalPullback F).obj K).as.as =
      pullbackClass (deRhamMap (F.comp G₁)) c₁ * pullbackClass (deRhamMap (F.comp G₂)) c₂ := by
  refine (Prestack.pullbackClass_sheafClass _ _).symm.trans ((congrArg _ hK).trans ?_)
  rw [map_mul, deRhamMap_comp', deRhamMap_comp']
  exact congrArg₂ (· * ·) (Prestack.pullbackClass_pullbackClass _ _ _)
    (Prestack.pullbackClass_pullbackClass _ _ _)

/-- **Universal arrows after base change.**  If a crystal is seen after base change and has a
universal arrow there, then it has one before. -/
theorem exists_isUniversalArrowTo_of_baseChange {k : Type u} [Field k] [CharZero k]
    {X V T U : ClassicalPrestack k} {f : X.toBasedCategory ⥤ᵇ V.toBasedCategory}
    {g : U.toBasedCategory ⥤ᵇ V.toBasedCategory} {a : T.toBasedCategory ⥤ᵇ X.toBasedCategory}
    {b : T.toBasedCategory ⥤ᵇ U.toBasedCategory}
    (w : deRhamMap a ≫ deRhamMap f = deRhamMap b ≫ deRhamMap g)
    (hf : Prestack.IsUniversallyLeftAdjointable (deRhamMap f))
    (hk : ∀ {M : Crystals X} {N : Crystals V} {η : M ⟶ (crystalPullback f).obj N},
        (crystalPullback f).IsUniversalArrowTo η → Prestack.IsKeptUniversal w η)
    {M : Crystals X} {N : Crystals V}
    (hN : ∀ N', Nonempty ((crystalPullback g).obj N' ≅ (crystalPullback g).obj N) →
      Nonempty (N' ≅ N))
    (h : ∃ η : (crystalPullback a).obj M ⟶ (crystalPullback b).obj ((crystalPullback g).obj N),
      (crystalPullback b).IsUniversalArrowTo η) :
    ∃ η : M ⟶ (crystalPullback f).obj N, (crystalPullback f).IsUniversalArrowTo η := by
  obtain ⟨η₀, hη₀⟩ := h
  obtain ⟨N', η, hη, -⟩ := hf.exists_isKeptUniversal (isEquivalence_toAnimated k) M
  have hη₁ := hk hη
  obtain ⟨d, hd⟩ := (hη₁ _).2 η₀
  subst hd
  have : IsIso d := hη₁.isIso_of_comp hη₀
  obtain ⟨e⟩ := hN N' ⟨asIso d⟩
  exact ⟨η ≫ (crystalPullback f).map e.hom,
    (Functor.IsUniversalArrowTo.postcomp_iff e.hom η).2 hη⟩

section Framed

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

variable (k H) in
/-- The outer bundles of framed chains, on de Rham prestacks. -/
theorem deRhamMap_framedToLoops :
    deRhamMap (framedToLoops k H 2) ≫ deRhamMap (bundlePair k H (0 : Fin 3) 2) =
      deRhamMap (framedRestrict k H ![1]) ≫ deRhamMap (framedToLoops k H 1) :=
  (deRhamMap_comp' _ _).symm.trans ((congrArg deRhamMap framedToLoops_bundlePair).trans
    (deRhamMap_comp' _ _))

variable [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : IsReductive k H)

include hH

/-- Pullback of crystals from the outer bundles has left adjoints, kept by base change. -/
theorem isUniversallyLeftAdjointable_bundlePair : Prestack.IsUniversallyLeftAdjointable
    (deRhamMap (bundlePair k H (0 : Fin 3) 2)) :=
  isUniversallyLeftAdjointable_restrict hH threePlaces
    (congrArg LoopChain.restrict threePlaces_comp_some) 0

/-- Universal arrows to the outer bundles stay universal on framed chains. -/
theorem isKeptUniversal_framedToLoops {M : Crystals (loopPrestack k H (Fin 3))}
    {N : Crystals (loopPrestack k H (Fin 2))}
    {η : M ⟶ (crystalPullback (bundlePair k H (0 : Fin 3) 2)).obj N}
    (hη : (crystalPullback (bundlePair k H (0 : Fin 3) 2)).IsUniversalArrowTo η) :
    Prestack.IsKeptUniversal (deRhamMap_framedToLoops k H) η := by
  have := quasicategory_dgAlgebra k
  have : SSet.InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have h₁ := ClassicalPrestack.leftFibrations_points_deRhamMap (bundlePair k H (0 : Fin 3) 2)
    (leftFibrations_restrict k H threePlaces threePlaces_comp_some)
  have h₂ := ClassicalPrestack.isPullback_points_deRhamMap isPullback_framedToLoops
    (deRhamMap_framedToLoops k H)
  exact ((isUniversallyLeftAdjointable_bundlePair hH).isLeftAdjointableAt_field
    (𝟙 _)).isKeptUniversal_of_isPullback h₁ h₂ _ hη

/-- **Universal arrows on chains of three bundles** are those on framed chains. -/
theorem exists_isUniversalArrowTo_bundlePair {M : Crystals (loopPrestack k H (Fin 3))}
    {N : Crystals (loopPrestack k H (Fin 2))}
    (hN : ∀ N', Nonempty ((crystalPullback (framedToLoops k H 1)).obj N' ≅
      (crystalPullback (framedToLoops k H 1)).obj N) → Nonempty (N' ≅ N))
    (h : ∃ η : (crystalPullback (framedToLoops k H 2)).obj M ⟶
        (crystalPullback (framedRestrict k H ![1])).obj
          ((crystalPullback (framedToLoops k H 1)).obj N),
      (crystalPullback (framedRestrict k H ![1])).IsUniversalArrowTo η) :
    ∃ η : M ⟶ (crystalPullback (bundlePair k H (0 : Fin 3) 2)).obj N,
      (crystalPullback (bundlePair k H (0 : Fin 3) 2)).IsUniversalArrowTo η :=
  exists_isUniversalArrowTo_of_baseChange (deRhamMap_framedToLoops k H)
    (isUniversallyLeftAdjointable_bundlePair hH) (isKeptUniversal_framedToLoops hH) hN h

end Framed

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {ρ : MatrixRealisation k H} {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hH : IsReductive k H) {P : BorelTorus k H X}
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    SSet.hoFunctor.obj (QCoh (schemePrestack Y.obj).deRham : SSet.{u + 1})}
  (hE : ∀ Y, IsCrystalComparison Y (E Y))
  {hP : ∀ N M, ρ.IsSatakeModule P N M →
      ρ.IsSatakeModule P (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
  {L : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
    (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP}
  (hLE : L.crystal = levelCrystal ρ P E) [MonoidalCategory (ρ.SatakeCategory P)]

include hH hE hLE in
/-- **Universal products on chains of three bundles.** -/
theorem exists_universalArrow_of_hasUniversalProduct [Algebra.FiniteType k H]
    {A B : ρ.SatakeCategory P} (hAB : HasUniversalProduct L A B)
    {K : Crystals (loopPrestack k H (Fin 3))} (hK : sheafClass K.as.as =
      pullbackClass (deRhamMap (bundlePair k H (0 : Fin 3) 1))
          (sheafClass ((satakeCrystal L).obj A).as.as) *
        pullbackClass (deRhamMap (bundlePair k H (1 : Fin 3) 2))
          (sheafClass ((satakeCrystal L).obj B).as.as)) :
    ∃ η : K ⟶ (crystalPullback (bundlePair k H (0 : Fin 3) 2)).obj ((satakeCrystal L).obj (A ⊗ B)),
      (crystalPullback (bundlePair k H (0 : Fin 3) 2)).IsUniversalArrowTo η :=
  exists_isUniversalArrowTo_bundlePair hH
    (fun _ => nonempty_iso_satakeCrystal hH hE hLE)
    (hAB _ (sheafClass_crystalPullback_eq_mul (framedToLoops k H 2) hK))

end SatakeTheory.OneLabel

end
