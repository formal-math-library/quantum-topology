import Canon.Lemmas.CategoryTheory.UniversalArrowSquare
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.ApartClasses
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.ApartCover
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.ApartLabels
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.ApartPerverse
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.RationalJoins
import Canon.Lemmas.SatakeTheory.Existence.Values.Joins.Proofs.JoinConnectivity
import Canon.Lemmas.SatakeTheory.Existence.Values.Joins.Proofs.TwistedFunctors

/-!
# Joins of values are perverse where the labels are disjoint

At disjoint labels a join of several values is the product of the values at their labels.  Values
that come from perverse modules on the windows are perverse up to shift, so is their product, and
so is the restriction of the join to the Grassmannian with disjoint labels.

## Main results

* `SatakeTheory.hasChartBound_of_isUniversalArrowTo`: degrees are seen on covers.
* `SatakeTheory.LocalHecke.exists_isPerverse_disjoint`: joins of values at disjoint labels.
-/

noncomputable section

universe u v₁ u₁ w

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack InfinityCat
  ClassicalLanglands LanglandsStatement SSet LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke
  Simplicial
open LanglandsTheory.UnitAssociative (steps)
open SSet.Truncated (HomotopyCategory)
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open LanglandsStatement.FactorisationOperad (single)
open DerivedGeometry.SmoothCrystals (fromKFlat qcQuasiIso)

namespace SatakeTheory

/-- **Degrees are seen on covers** along which maps out of the crystal are those of its pullback. -/
theorem hasChartBound_of_isUniversalArrowTo {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {E P : ClassicalPrestack k} {Φ : E.toBasedCategory ⥤ᵇ P.toBasedCategory}
    (hΦ : CoversLocus Φ Set.univ)
    (hΦ' : ∀ b b' : E.obj, Nonempty (E.p.obj b ≅ CommAlgCat.of k k) →
      Nonempty (Φ.obj b ≅ Φ.obj b') → Nonempty (b ≅ b')) {s : ℤ}
    {K : (QCoh E.deRham : SSet.{u + 1}) _⦋0⦌} {J : (QCoh P.deRham : SSet.{u + 1}) _⦋0⦌}
    (η : hoObj K ≅ (hoPullback Φ).obj (hoObj J)) (hη : (hoPullback Φ).IsUniversalArrowTo η.hom)
    (h : HasChartBound E s K ∧
      ∀ N, HasChartBound E (s - 1) N → Subsingleton (hoObj K ⟶ hoObj N)) :
    HasChartBound P s J ∧ ∀ N, HasChartBound P (s - 1) N → Subsingleton (hoObj J ⟶ hoObj N) :=
  ⟨hasChartBound_of_coversLocus_univ J hΦ (h.1.of_retract ⟨η.inv, η.hom, η.inv_hom_id⟩),
    fun N hN => by
      have : Subsingleton (hoObj K ⟶ (hoPullback Φ).obj (hoObj N)) := h.2 _ (hN.pullback Φ hΦ')
      exact (hη (hoObj N)).1.subsingleton⟩

attribute [local instance] CrystalPoint.smooth_of_fullSubcategory
  CrystalPoint.isSeparated_of_fullSubcategory

namespace LocalHecke

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H)
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {F : OneLabelFunctor C (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)))} (hF : ∀ V, halfTwisted k H X (F.toFunctor.obj V))
  [Algebra.FinitePresentation k H] (𝒜 : HalfFormAtlas X) (F₀ : AdjointForm k H) {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (P : HopfAlgebra.BorelTorus k H Λ)
  {ρ : MatrixRealisation k H} (hρ : IsSelfDual ρ)
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    DerivedCategory (DModule Y.obj) ⥤ HoCrystals (CrystalPoint.schemePrestack Y.obj)}
  (hwin : ∀ V {M : (localHeckeSheaves k H X) _⦋0⦌} (_ : F.toFunctor.obj V = HomotopyCategory.mk M)
    (hM : M.1 = ComposableArrows.mk₀ (single (heckeColour.{u} 0))),
      IsModuleInWindows hH 𝒜 F₀ P hρ E (hoObj (grassmannianRestriction M hM)))
  (hE : ∀ Y, IsCrystalComparison Y (E Y))
  (hloc : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    (fromKFlat Y.obj ⋙ DerivedCategory.Q).IsLocalization
      ((qcQuasiIso Y.obj).inverseImage (fromKFlat Y.obj)))
  (hp : ∀ {Y Z : (smoothSeparatedFiniteType k).FullSubcategory} (f : Z ⟶ Y),
    Nonempty (transferKFlat f.hom ⋙ (fromKFlat Z.obj ⋙ DerivedCategory.Q) ⋙ E Z ≅
      ((fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y) ⋙
        (hoFunctor.map (underlyingPullback ((schemeDeRham k).map f.hom))).toFunctor))
  (hprod : TakesExternalProducts E)

include hL hF hwin hE hloc hp hprod in
/-- **Some join of any values is perverse** where its labels are disjoint, when the values come from
perverse modules on the windows. -/
theorem exists_isPerverse_disjoint {l : ℕ} (W : Fin (l + 1) → C) :
    ∃ (o : Equiv.Perm (Fin (l + 1))) (N : (localHeckeSheaves k H X) _⦋0⦌)
      (hN : N.1 = ComposableArrows.mk₀ (single (heckeColour.{u} l))),
      F.IsValueJoin W (joinSteps l o) (HomotopyCategory.mk N) ∧
        ∃ T, IsShift _ (perverseShift l) ((ClassicalPrestack.dmodPullback
          (disjointGrassmannianι k H X l)).app _ (grassmannianRestriction N hN)) T ∧
            IsPerverse (disjointGrassmannian k H X l) T := by
  have hA : IsCoCartesianFibration (automorphicFamily.proj k H X) :=
    isCoCartesianFibration_fullSubfamily (isCoCartesianFibration_localHeckeSheaves hH)
      (isPushforwardClosed_isHalfTwisted hH)
  have := hA.1
  have := quasicategory_localHeckeSheaves (X := X) hH
  have hP := hasTuples_localHeckeSheaves (X := X) hH
  have h𝒬 := isTupleClass_halfTwisted (X := X) hH
  obtain ⟨hι, hι'⟩ := OneLabel.full_faithful_fullSubcomplex_ι (halfTwistedObjects k H X)
  let I := SegalFibration.mapHo (automorphicFamily k H X).ι
  have e : I ⋙ indexFunctor (sheafFamily.proj _ _) = twistedIndex k H X :=
    mapHomotopyCategory_comp_indexFunctor _ _
  have : I.Full := hι
  have : I.Faithful := hι'
  have lift (y) (hy : halfTwisted k H X y) : ∃ M : (automorphicFamily k H X : SSet.{u + 1}) _⦋0⦌,
      y = HomotopyCategory.mk M.1 :=
    ⟨⟨y.as.as, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 hy⟩, rfl⟩
  have key {x y : (automorphicFamily k H X : SSet.{u + 1}) _⦋0⦌} {R S : FactorisationOperad.{u + 1}}
      {f : R ⟶ S} (φ : HomotopyCategory.mk (V := (truncation 2).obj (localHeckeSheaves k H X)) x.1 ⟶
        HomotopyCategory.mk y.1) (hφ : (indexFunctor (sheafFamily.proj _ _)).IsStronglyCocartesian
          f φ) : ∃ ψ : (HomotopyCategory.mk x : TwistedHo k H X) ⟶ HomotopyCategory.mk y,
            (twistedIndex k H X).IsStronglyCocartesian f ψ := by
    let φ' : I.obj (HomotopyCategory.mk x) ⟶ I.obj (HomotopyCategory.mk y) := φ
    rw [← e]
    exact ⟨I.preimage φ', isStronglyCocartesian_of_map (by rwa [I.map_preimage])⟩
  obtain ⟨U, hU⟩ := OneLabelFunctor.exists_isValueTuple (F := F) hP W
  obtain ⟨N, a, ha⟩ := hP.hasImages (joinSteps l (Equiv.refl _)) U hU.1
  have hJ : F.IsValueJoin W (joinSteps l (Equiv.refl _)) N := ⟨U, a, hU, ha⟩
  choose χ hχ using hU.2
  obtain ⟨N, rfl⟩ := lift N (hJ.mem h𝒬 hF)
  obtain ⟨x, rfl⟩ := lift U (hU.mem h𝒬 hF)
  choose M hM using fun a => lift (F.toFunctor.obj (W a)) (hF _)
  have hN : N.1.1 = ComposableArrows.mk₀ (single (heckeColour.{u} l)) :=
    ComposableArrows.ext₀ hJ.obj_eq
  have hM₁ (a) := (congrArg (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))).obj (hM a)).symm.trans (F.obj_toFunctor (W a))
  have hM' (a) : (M a).1.1 = ComposableArrows.mk₀ (single (heckeColour.{u} 0)) :=
    ComposableArrows.ext₀ (hM₁ a)
  obtain ⟨θ, hθ⟩ := key a ha
  choose χ' hχ' using fun a => key (χ a ≫ eqToHom (hM a)) (by
    have := IsHomLift.eqToHom_codomain_lift_id (hM a) (hM₁ a)
    exact isStronglyCocartesian_comp (hχ a) (.of_isIso _ (𝟙 (steps 1)) (eqToHom (hM a)))
      (Category.comp_id _).symm)
  obtain ⟨K, η, hη, hK⟩ := exists_isUniversalArrowTo_apartJoin hL hH hA l hθ hN hM' hχ'
  have h := hasChartBound_of_isUniversalArrowTo (coversLocus_apartJoin hL hH l)
    (fun b b' => nonempty_iso_of_apartJoin hL hH l) η hη
      ((isApart_apartPoint hL hH l).hasChartBound hH 𝒜 F₀ P hρ hE hloc hp hprod
        (fun a => hwin (W a) (hM a) (hM' a)) hK)
  rw [Fintype.card_fin] at h
  obtain ⟨T, hT, hT'⟩ := exists_isShift_isPerverse_iff.2 h
  exact ⟨_, N.1, hN, hJ, T, by simpa [perverseShift] using hT, hT'⟩

end LocalHecke

end SatakeTheory

end
