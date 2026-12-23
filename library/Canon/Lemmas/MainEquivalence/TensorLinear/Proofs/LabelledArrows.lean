import Canon.Lemmas.LanglandsSpectral.RK1.Laumon.Proofs.LaumonTransform
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.ProductOperators
import Canon.Lemmas.MainEquivalence.Deformations.ValuedIntegrals
import Canon.Lemmas.MainEquivalence.TensorLinear.Proofs.LabelledIntegrals

/-!
# Functors with labels keep integrals over the labels

A functor with labels keeps the couniversal arrows of the functor without labels.  This functor has
a right adjoint.  So universal arrows from half-twisted crystals with labels are kept, too: the
value at an integral over the labels is the integral of the value.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `SatakeTheory.CoarseFunctor.KeepsCouniversal.isUniversalArrowTo`: **squares of functors.**
* `SatakeTheory.CoarseFunctor.IsLabelledFunctor.isUniversalArrowTo`: functors with labels.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat LanglandsStatement SSet ClassicalLanglands LanglandsTheory
  DerivedGeometry.Prestack SatakeTheory.ModuleFibre LanglandsSpectral LanglandsSpectral.RankOne
  SatakeTheory.MainEquivalence
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- **Squares that keep couniversal arrows keep universal arrows**, if the side has a right
adjoint. -/
theorem KeepsCouniversal.isUniversalArrowTo {B C D E : Type*} [Category* B] [Category* C]
    [Category* D] [Category* E] {p : B ⥤ C} {A : C ⥤ E} {b : B ⥤ D} {G : D ⥤ E} [b.IsLeftAdjoint]
    (h : KeepsCouniversal p A b G) (α : p ⋙ A ≅ b ⋙ G) {N : C} {M : B} {η : N ⟶ p.obj M}
    (hη : p.IsUniversalArrowTo η) : G.IsUniversalArrowTo (A.map η ≫ α.hom.app M) := by
  intro Y
  let adj := Adjunction.ofIsLeftAdjoint b
  have hκ (M) : Function.Bijective
      fun g : M ⟶ b.rightAdjoint.obj Y => b.map g ≫ adj.counit.app Y :=
    (congrArg Function.Bijective (funext fun g => adj.homEquiv_counit _ _ _)).mp
      (adj.homEquiv M Y).symm.bijective
  refine (Function.Bijective.of_comp_iff _ (hκ M)).1 ?_
  refine (congrArg Function.Bijective (funext fun g => ?_)).mp ((h α _ hκ N).comp (hη _))
  have h₂ := α.hom.naturality g
  dsimp at h₂
  simp [reassoc_of% h₂]

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))} {m : ℕ}
  {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
  {c₁ : (halfTwistedProd L (pointsStack X (Labels.{u} m)) : SSet.{u + 1}) ⟶
    QCoh (localSystemsWithTuples X BG (Labels.{u} m))} (hc : IsLabelledFunctor hS hG c c₁)

include hc

/-- The functor without labels preserves colimits. -/
theorem IsLabelledFunctor.preservesSmallColimits_base : SSet.PreservesSmallColimits.{u} c := by
  -- a point of the curve gives a section of the projection
  obtain ⟨x⟩ := LanglandsTheory.nonempty_rationalPoint X
  obtain ⟨z, -⟩ := exists_point_withConstant fun _ : Labels.{u} m => x
  let s : localSystems X BG ⟶ localSystemsWithTuples X BG (Labels.{u} m) :=
    Prestack.prod.lift (𝟙 _) (toPoint _ ≫ z)
  have hs : underlyingPullback (forgetTuple X BG (Labels.{u} m)) ≫ underlyingPullback s = 𝟙 _ :=
    (Prestack.underlyingPullback_comp _ _).symm.trans ((congrArg underlyingPullback
      (Prestack.prod.lift_fst _ _)).trans (Prestack.underlyingPullback_id _))
  have := (isStableCategory_halfTwisted L).quasicategory
  have := quasicategory_qcoh (localSystemsWithTuples X BG (Labels.{u} m))
  have := quasicategory_qcoh (localSystems X BG)
  have h := hc.halfTwistedFst_comp.comp_right (underlyingPullback s)
  rw [Category.assoc c, hs, Category.comp_id] at h
  exact preservesSmallColimits_of_areNaturallyEquivalent
    (fun _ => hasColimitsOfShape_of_isCocomplete (isCocomplete_qcoh _))
    (PresentableObj.preservesSmallColimits_comp (PresentableObj.preservesSmallColimits_comp
      (preservesSmallColimits_halfTwistedFst L _) hc.preservesSmallColimits)
        (preservesSmallColimits_underlyingPullback_field s)) h

omit [IsAlgClosed k] in
/-- The values at pullbacks are pullbacks of values. -/
theorem IsLabelledFunctor.nonempty_iso : Nonempty
    (hoHalfTwistedFst L (pointsStack X (Labels.{u} m)) ⋙
        StableHomotopy.map (isStableCategory_halfTwistedProd L _) (isStableCategory_qcoh _) c₁ ≅
      StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_qcoh _) c ⋙
        StableHomotopy.map (isStableCategory_qcoh _) (isStableCategory_qcoh _)
          (underlyingPullback (forgetTuple X BG (Labels.{u} m)))) := by
  obtain ⟨α⟩ := StableHomotopy.nonempty_iso (hC := isStableCategory_halfTwisted L)
    (hD := isStableCategory_qcoh (localSystemsWithTuples X BG (Labels.{u} m)))
      hc.halfTwistedFst_comp
  exact ⟨eqToIso (StableHomotopy.map_comp _ _).symm ≪≫ α ≪≫ eqToIso (StableHomotopy.map_comp _ _)⟩

/-- **Functors with labels keep universal arrows** from half-twisted crystals with labels. -/
theorem IsLabelledFunctor.isUniversalArrowTo [ConnectedSpace (PrimeSpectrum H)]
    (hI : IsIdentityOnTuples S) {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
    {η : classifyingPoints k Hd ⟶ BG.obj} (hU : IsUnitalAt (satakeFamily.proj hχ S)
      (pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S) (IsTrivialColour X η))
    (hH : HopfAlgebra.IsReductive k H) (hLS : IsPerfectArtinStack (localSystems X BG))
    (α : hoHalfTwistedFst L (pointsStack X (Labels.{u} m)) ⋙
        StableHomotopy.map (isStableCategory_halfTwistedProd L _) (isStableCategory_qcoh _) c₁ ≅
      StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_qcoh _) c ⋙
        StableHomotopy.map (isStableCategory_qcoh _) (isStableCategory_qcoh _)
          (underlyingPullback (forgetTuple X BG (Labels.{u} m)))) {N M}
    {ζ : N ⟶ (hoHalfTwistedFst L (pointsStack X (Labels.{u} m))).obj M}
    (hζ : (hoHalfTwistedFst L _).IsUniversalArrowTo ζ) :
    (StableHomotopy.map (isStableCategory_qcoh _) (isStableCategory_qcoh _)
      (underlyingPullback (forgetTuple X BG (Labels.{u} m)))).IsUniversalArrowTo
        ((StableHomotopy.map _ _ c₁).map ζ ≫ α.hom.app M) := by
  have := quasicategory_dgAlgebra k
  have : (StableHomotopy.map (isStableCategory_halfTwisted L)
      (isStableCategory_qcoh (localSystems X BG)) c).IsLeftAdjoint := by
    obtain ⟨hP₀, hP⟩ := exists_isPresentable_halfTwisted L
      (isPresentablySymmetricMonoidal_qcoh_gerbeBun hH X L).1
    obtain ⟨hQ₀, hQ⟩ := exists_isPresentable_qcoh_of_isPerfectArtinStack hLS
    obtain ⟨G, ⟨adj⟩⟩ := exists_adjunction_of_overObjects
      (C := ⟨halfTwisted L, hP₀⟩) (D := ⟨QCoh (localSystems X BG), hQ₀⟩) (ObjectProperty.homMk c)
      (exists_isStronglyFinal_overObjects hP (hasSmallFillers_of_locallySmall hQ.2.1) c
        ((preservesSmallColimits_iff _).1 hc.preservesSmallColimits_base))
    exact ⟨_, ⟨adj.homotopyCategoryAdjunction⟩⟩
  exact (hc.keepsCouniversal hI hU hH hLS).isUniversalArrowTo α hζ

/-- **The value at an integral over the labels is the integral of the value.** -/
theorem IsLabelledFunctor.exists_universal_value [ConnectedSpace (PrimeSpectrum H)]
    (hI : IsIdentityOnTuples S) {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
    {η : classifyingPoints k Hd ⟶ BG.obj} (hU : IsUnitalAt (satakeFamily.proj hχ S)
      (pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S) (IsTrivialColour X η))
    (hH : HopfAlgebra.IsReductive k H) (hLS : IsPerfectArtinStack (localSystems X BG))
    {J : HoHalfTwistedProd L (pointsStack X (Labels.{u} m)) ⥤ HoHalfTwisted L}
    (adj : J ⊣ hoHalfTwistedFst L (pointsStack X (Labels.{u} m))) {G G'} (w : G ⟶ G') :
    ∃ (ζ : (MainEquivalence.toColours _).obj ((StableHomotopy.map _ _ c₁).obj G) ⟶
        (colourPullback (forgetTuple X BG (Labels.{u} m))).obj ((MainEquivalence.toColours _).obj
          ((StableHomotopy.map _ (isStableCategory_qcoh _) c).obj (J.obj G))))
      (ζ' : (MainEquivalence.toColours _).obj ((StableHomotopy.map _ _ c₁).obj G') ⟶
        (colourPullback (forgetTuple X BG (Labels.{u} m))).obj ((MainEquivalence.toColours _).obj
          ((StableHomotopy.map _ (isStableCategory_qcoh _) c).obj (J.obj G')))),
      (colourPullback (forgetTuple X BG (Labels.{u} m))).IsUniversalArrowTo ζ' ∧
        ζ ≫ (colourPullback (forgetTuple X BG (Labels.{u} m))).map
            ((MainEquivalence.toColours _).map ((StableHomotopy.map _ _ c).map (J.map w))) =
          (MainEquivalence.toColours _).map ((StableHomotopy.map _ _ c₁).map w) ≫ ζ' := by
  obtain ⟨α⟩ := hc.nonempty_iso
  have hL (Y : Prestack k) : (MainEquivalence.toColours Y).IsEquivalence :=
    Operators.isEquivalence_underlyingToColours (LanglandsSpectral.sheafTensor _)
  have ν : MainEquivalence.toColours _ ⋙ colourPullback (forgetTuple X BG (Labels.{u} m)) ≅
      StableHomotopy.map (isStableCategory_qcoh _) (isStableCategory_qcoh _) (underlyingPullback
        (forgetTuple X BG (Labels.{u} m))) ⋙ MainEquivalence.toColours _ :=
    Operators.underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback _)
  exact MainEquivalence.exists_universal_value adj α (hc.isUniversalArrowTo hI hU hH hLS α) ν w

end SatakeTheory.CoarseFunctor

end
