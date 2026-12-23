import Canon.Lemmas.MainEquivalence.Commutators.Proofs.CarriedSteps
import Canon.Lemmas.MainEquivalence.Commutators.Proofs.PointUnits
import Canon.Lemmas.MainEquivalence.StandardChains.Proofs.StepValues
import Canon.Lemmas.MainEquivalence.StandardChains.Proofs.WindowPoles

/-!
# Half-twisted sheaves with the windows of a weight

The crystal of a half-twisted sheaf for one label may have the windows of the intersection
cohomology of a dominant cocharacter, up to a line.  Then it vanishes at the chains over fields with
large poles.  Joined with another sheaf for one label, it is invertible at the chains of two steps
that the cocharacter glues.

## Main definitions

* `SatakeTheory.MainEquivalence.HasUnitsOn`: sheaves that are invertible at two standard steps.

## Main results

* `SatakeTheory.MainEquivalence.hasSmallPolesOn_of_hasWeightWindows`: they vanish at large poles.
* `SatakeTheory.MainEquivalence.hasUnitsOn_of_hasWeightWindows`: they are units at standard steps.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement SSet DerivedGeometry
  DerivedGeometry.Prestack InfinityCat LanglandsSpectral SatakeTheory.LocalHecke Simplicial
  FactorisationOperad LanglandsTheory.Hecke SatakeTheory.OpenWindow
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open LanglandsTheory.CrystalPoint (smooth_of_fullSubcategory isSeparated_of_fullSubcategory)
open LanglandsTheory.RanTuples (wholeObj)
open LanglandsStatement.FactorisationOperation (identity)
open _root_.MainEquivalence (IsCocharacterStep VanishesAt)

namespace SatakeTheory.MainEquivalence

attribute [local instance] quasicategory_dgAlgebra smooth_of_fullSubcategory
  isSeparated_of_fullSubcategory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H) [InnerFibration (automorphicFamily.proj k H X)]
  (T : HopfAlgebra.BorelTorus k H Λ)

section

variable [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]

/-- A half-twisted sheaf for one label, joined with another one, is **invertible at standard
steps**: at the chains over smooth domains of two steps that `l` glues, in both orders. -/
def HasUnitsOn (l : Λ →+ ℤ) (J : (twistedIndex k H X).Fiber (wholeObj.{u} 0)) : Prop :=
  ∀ ⦃x : (twistedIndex k H X).Fiber (pairColours.{u + 1} 0 0)⦄ ⦃a : Fin 2⦄ ⦃m : x.1 ⟶ J.1⦄,
    (twistedIndex k H X).IsStronglyCocartesian (positionMap (pairColours 0 0) a) m →
      ∀ ⦃o : Equiv.Perm (Fin 2)⦄ ⦃Z : ClassicalPrestack k⦄
        (F : Z.toBasedCategory ⥤ᵇ (localFibre hL (labelledJoin.{u + 1} o)).toBasedCategory),
        (∀ z : Z.obj, ∃ (K R : CommAlgCat.{u} k) (_ : IsDomain R) (_ : Algebra.Smooth k R)
          (p : ChartedPoint K X) (τ : Fin 2 → (K ⟶ R)) (hτ : SpacedSteps.IsPair p.value τ)
          (y : Z.obj) (_ : y ⟶ z), Nonempty
            (forgetObj (F.obj y) ≅ ⟨(labelledJoinAt hτ o).chain p T l, rfl⟩)) →
          IsUnit (toSkeleton ((colourPullback (deRhamMap F)).obj ((joinMember hL hH o a).obj x)))

end

variable {T} [Algebra.FinitePresentation k H] (𝒜 : HalfFormAtlas X) (F : AdjointForm k H)
  {σ : MatrixRealisation k H} (hσ : IsSelfDual σ)
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    HoCrystals (LanglandsTheory.CrystalPoint.schemePrestack Y.obj)}
  (hE : ∀ Y, IsCrystalComparison Y (E Y))
  {M : HoCrystals (localFibre hL (identity (heckeColour.{u} 0)))} {κ : Λ →+ ℤ}
  {J : (twistedIndex k H X).Fiber (wholeObj.{u} 0)}
  {c : SheafClasses (localFibre hL (identity (heckeColour.{u} 0))).deRham}
  (h : toSkeleton ((colourCrystals hL hH (wholeObj.{u} 0) (0 : Fin 1)).obj J) =
    c * sheafClass M.as.as)
  (hκ : T.IsDominant κ) (hM : ∀ {V : X.left.Opens} {s : Γ(X.left, V)} (hV : IsAffineOpen V)
    (hs : IsCoordinate X.hom s), HasWeightWindows hV hs hH 𝒜 F hL T hσ E M κ)

include hE h hκ hM

/-- **Sheaves with the windows of a weight** vanish at large poles. -/
theorem hasSmallPolesOn_of_hasWeightWindows : HasSmallPolesOn hL hH T κ J :=
  fun {K} _ _ _ {z} e hz => _root_.MainEquivalence.hasSmallPoles_of_hasWeightWindows hH 𝒜 F T hσ hE
    hκ hM e fun h' => hz <| by
      have hM' : VanishesAt (sheafClass M.as.as) z :=
        ⟨z, (CommAlgCat.algEquivOfIso e).toMulEquiv.isField (Field.toIsField K), ⟨𝟙 z⟩,
          fun N hN => (_root_.MainEquivalence.vanishesAt_iff_zeroOver.1 h').of_iso
            (sheafClass_eq_iff.1 hN.symm).some⟩
      rw [h]
      exact Fin.prod_univ_two ![c, _] ▸ VanishesAt.prod (i := 1) hM'

/-- **Sheaves with the windows of a weight** are invertible at two standard steps of the weight. -/
theorem hasUnitsOn_of_hasWeightWindows [Flat (hopfGroup k H).hom]
    [LocallyOfFinitePresentation (hopfGroup k H).hom] (hc : IsUnit c)
    (hloc : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
      (SmoothCrystals.fromKFlat Y.obj ⋙ DerivedCategory.Q).IsLocalization
        ((SmoothCrystals.qcQuasiIso Y.obj).inverseImage (SmoothCrystals.fromKFlat Y.obj)))
    (hpull : ∀ {Y Z : (smoothSeparatedFiniteType k).FullSubcategory} (f : Z ⟶ Y),
      Nonempty (transferKFlat f.hom ⋙ (SmoothCrystals.fromKFlat Z.obj ⋙ DerivedCategory.Q) ⋙ E Z ≅
        ((SmoothCrystals.fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y) ⋙
          (SSet.hoFunctor.map (underlyingPullback ((schemeDeRham k).map f.hom))).toFunctor))
    (hE₀ : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, Nonempty
      ((E Y).obj ((DerivedCategory.singleFunctor _ 0).obj (DModule.structureSheaf Y.obj)) ≅
        hoObj (structureSheaf (LanglandsTheory.CrystalPoint.schemePrestack Y.obj).deRham))) :
    HasUnitsOn hL hH T κ J := by
  intro x a m hm o Z G hG
  have e : toSkeleton ((joinMember hL hH o a).obj x) =
      pullbackClass (deRhamMap (localTransport hL (joinInput o a)))
        (toSkeleton ((colourCrystals hL hH (pairColours 0 0) a).obj x)) :=
    Tori.toSkeleton_colourPullback _ _
  rw [Tori.toSkeleton_colourPullback, e, toSkeleton_colourCrystals]
  refine isUnit_of_isUnitAt fun z => ?_
  obtain ⟨K, R, _, hR, p, τ, hτ, y, n, ⟨i⟩⟩ := hG z
  refine ⟨y, n, (isUnitAt_pullbackClass_iff _).2 ((isUnitAt_pullbackClass_iff _).2 ?_)⟩
  have hw := _root_.MainEquivalence.isCocharacterStep_joinInput hL hτ i a
  have hw' : Algebra.Smooth k
      ((localTransport hL (joinInput o a)).obj (G.obj y)).1.chain.algebra := by
    let j : (G.obj y).1.chain.algebra ≅ R :=
      (Functor.Fiber.fiberInclusion ⋙ ChainPoint.toAlgebra).mapIso i
    exact (congrArg (fun R : CommAlgCat.{u} k => Algebra.Smooth k R)
      ((localTransport hL (joinInput o a)).w_obj (G.obj y))).mpr
        (.of_equiv (CommAlgCat.algEquivOfIso j).symm)
  have hJ {b : (localFibre hL (colourIdentity (wholeObj.{u} 0) (0 : Fin 1))).obj}
      (hb : IsCocharacterStep T κ p.opens b.1.chain) (hb' : Algebra.Smooth k b.1.chain.algebra) :
      IsUnitAt (toSkeleton ((colourCrystals hL hH (wholeObj.{u} 0) (0 : Fin 1)).obj J)) b := by
    rw [h]
    refine (congrArg IsUnit (map_mul _ _ _)).mpr ((hc.map _).mul (isUnitAt_of_smooth fun q => ?_))
    have : Algebra.Smooth k ((localFibre hL (identity (heckeColour.{u} 0))).p.obj b) := hb'
    obtain ⟨v, m, hm, hq, e⟩ :=
      _root_.MainEquivalence.exists_class_eq_shift_of_isCocharacterStep hH 𝒜 F hσ hE hloc hpull
        hE₀ hκ p.isAffineOpen p.isCoordinate (hM _ _) hb q
    exact ⟨v, m, hm, hq, (congrArg IsUnit e).mpr (isUnit_toSkeleton_of_iso_shift ⟨Iso.refl _⟩)⟩
  have hV {b : (localFibre hL (colourIdentity (wholeObj.{u} 0) (0 : Fin 1))).obj}
      (hb : IsCocharacterStep T κ p.opens b.1.chain) (hb' : Algebra.Smooth k b.1.chain.algebra) :
      IsUnitAt (pullbackClass (chainsIso hL _).hom (crystalClass hL J.2 (0 : Fin 1))) b :=
    toSkeleton_colourCrystals hL hH (0 : Fin 1) J ▸ hJ hb hb'
  have hA := isCoCartesianFibration_automorphicFamily X hH
  obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
  · exact isUnitAt_of_member hL hH hA (S := pairColours 0 0) (r := (0 : Fin 2)) rfl hm x.2 J.2 hV hw
      hw'
  · exact isUnitAt_of_member hL hH hA (S := pairColours 0 0) (r := (1 : Fin 2)) rfl hm x.2 J.2 hV hw
      hw'

end SatakeTheory.MainEquivalence

end
