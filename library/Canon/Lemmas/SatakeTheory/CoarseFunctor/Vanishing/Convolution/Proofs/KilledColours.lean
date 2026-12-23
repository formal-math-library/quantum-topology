import Canon.Lemmas.SatakeTheory.CoarseFunctor.Cover.LiftedZero
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.FramedCompact
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.FramedLifts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.TuplePushes
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Proofs.SectionsOverFrames
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ColourIntegral
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.TrivialIntegral

/-!
# Colours that kill half-twisted crystals

A crystal on the tuples of points without maps to constant ones acts on half-twisted crystals, as a
colour, by functors with zero integral.  So there are no internal homomorphisms from the framed
sheaf of this colour to the sheaves of half-twisted crystals on framed bundles.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.4.

## Main results

* `SatakeTheory.CoarseFunctor.exists_framedColoursLift`: internal homomorphisms from framed sheaves
  of colours lift.
* `SatakeTheory.CoarseFunctor.eq_zero_of_crystal`: integrals of the values of such a colour.
* `SatakeTheory.CoarseFunctor.isZero_ihom_of_crystal`: internal homomorphisms.
-/

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Simplicial SSet
  DerivedGeometry DerivedGeometry.Prestack InfinityCat LanglandsStatement Limits
  ClassicalLanglands LanglandsTheory LanglandsSpectral LanglandsSpectral.RankOne
  SatakeTheory.ModuleFibre SatakeTheory.Tori TensorPullback
open LanglandsTheory.RanTuples (Labels)
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)

noncomputable section

namespace SatakeTheory.CoarseFunctor

open FramedFamily

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours commShiftPullback isTriangulated_pullbackColourMap
  commShiftToColours isTriangulated_toColours Hom.monoid Hom.commMonoid

section

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k)) {Y Y' Z : Prestack k}

/-- Pullback of sheaves and of colours along a composite. -/
def toColoursPullComp (f : Y ⟶ Y') (g : Y' ⟶ Z) : hoPull (f ≫ g) ⋙ toColours hm Y ≅
    (toColours hm Z ⋙ (colourPullbacks hm).map g) ⋙ (colourPullbacks hm).map f :=
  toColoursPull hm (f ≫ g) ≪≫
    Functor.isoWhiskerLeft (toColours hm Z) ((colourPullbacks hm).comp rfl).symm

variable {hm} {f : Y ⟶ Z} (hf : HasCocontinuousPush hm f)
  {M : StableHomotopy (isStableCategory_qcoh Z)} (hM : factorsFiniteSums.{u} _ M)

include hf hM

/-- Pullbacks of compact sheaves are compact if pushforward preserves coproducts. -/
theorem HasCocontinuousPush.factorsFiniteSums_hoPull :
    factorsFiniteSums.{u} _ ((hoPull f).obj M) := by
  obtain ⟨S, ⟨a⟩, hS⟩ : ∃ S, Nonempty (hoPull f ⊣ S) ∧
      ∀ J : Type u, PreservesColimitsOfShape (Discrete J) S := hf.exists_rightAdjoint
  have (Y : Prestack k) := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1}
    (hC := isStableCategory_qcoh Y) (isCocomplete_qcoh _)
  have hP (J : Type u) : PreservesColimitsOfShape (Discrete J) (hoPull f) :=
    FurtherTheory.StableHomotopy.preservesCoproducts (isCocomplete_qcoh _)
      (preservesSmallColimits_underlyingPullback_field _) J
  have : S.Additive := a.right_adjoint_additive
  exact Triangulated.factorsFiniteSums_obj a hM

/-- Such pullbacks are compact colours. -/
theorem HasCocontinuousPush.factorsFiniteSums_toColours :
    factorsFiniteSums.{u} _ ((toColours hm Y).obj ((hoPull f).obj M)) := by
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1}
    (hC := isStableCategory_qcoh Y) (isCocomplete_qcoh _)
  let b : toColours hm Y ⊣ (toColours hm Y).inv := (toColours hm Y).asEquivalence.toAdjunction
  have := b.right_adjoint_additive
  exact Triangulated.factorsFiniteSums_obj b (hf.factorsFiniteSums_hoPull hM)

end

section

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {x : (algebraPoints X).sections}
  {W E : Prestack k} {e : E ⟶ W} {he : SSet.leftFibrations (Prestack.Hom.points e)}
  [MonoidalClosed (StableHomotopy (isStableCategory_qcoh ((framedSpreads x e he).obj (all x))))]

/-- Internal homomorphisms that lift for the maps from all pushforwards from tuples vanish if there
are no maps from the values of the left adjoint. -/
theorem HomLift.isZero_ihom_of_tuplePushes {𝒞 : Type*} [Category* 𝒞] [HasZeroMorphisms 𝒞]
    {N : 𝒞 ⥤ StableHomotopy (isStableCategory_qcoh ((framedSpreads x e he).obj (all x)))}
    [N.PreservesZeroMorphisms] {K}
    (H : HomLift (fun i : Σ n : ℕ, ColoursQCoh (isCoCartesianFamily_moduleFamilyProj k)
      ((framedSpreads x e he).obj (tuples x (ULift.{u} (Fin (n + 1))))) =>
        FramedConvolution.tuplePush i.2) N K)
    {F : 𝒞} (h : ∀ F', ∀ f : H.left.obj F' ⟶ F, f = 0) : IsZero ((ihom K).obj (N.obj F)) := by
  refine H.isZero_ihom (E := fun i : Σ n : ℕ, ColoursQCoh (isCoCartesianFamily_moduleFamilyProj k)
      ((framedSpreads x e he).obj (tuples x (ULift.{u} (Fin (n + 1))))) =>
        FramedConvolution.tuplePush i.2)
    (fun Y hY => FramedConvolution.isZero_of_tuplePushes ?_) (fun i n => ⟨⟨i.1, i.2⟦n⟧⟩, ?_⟩) h
  · rintro Z ⟨n, a, ⟨i⟩⟩ f
    have h := hY ⟨n, a⟩ 0 ((shiftFunctorZero _ ℤ).hom.app _ ≫ i.inv ≫ f)
    exact (cancel_epi i.inv).1 (((cancel_epi ((shiftFunctorZero _ ℤ).hom.app _)).1
      (h.trans comp_zero.symm)).trans comp_zero.symm)
  · obtain ⟨j⟩ := FramedConvolution.nonempty_shift_tuplePush_iso i.2 n
    exact ⟨j.symm⟩

end

section

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] [SSet.Quasicategory (DGAlgebra k)]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom]
  {x : (algebraPoints X).sections} {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  {B : Prestack k} {η : classifyingPoints k H ⟶ B.obj} (hη : IsClassifyingStack k H η)
  (hL : IsPerfectArtinStack (localSystems X B))
  {𝒞 : Type*} [Category* 𝒞] {N : 𝒞 ⥤ StableHomotopy (isStableCategory_qcoh (ranSpread X B))}
  {Q : Type u} [Finite Q] [Nonempty Q]
  {C : StableHomotopy (isStableCategory_qcoh (spreadPrestack X B Q))} {L R : 𝒞 ⥤ 𝒞} (adj : L ⊣ R)
  (θ : TupleArrows (isCoCartesianFamily_moduleFamilyProj k) B
    (fun n : ℕ => Option (ULift.{u} (Fin (n + 1))))
      (N ⋙ toColours _ _ ⋙ (colourPullbacks _).map (allSpreadIso X B).hom)
        (((colourPullbacks _).map (tuplesSpreadIso X B Q).hom).obj ((toColours _ _).obj C)) R)

include hH hη hL adj θ

/-- Internal homomorphisms from the framed sheaf of a colour lift. -/
theorem exists_framedColoursLift (hC : factorsFiniteSums.{u} _ C) : ∃ A : HomLift
    (fun i : Σ n : ℕ, ColoursQCoh (isCoCartesianFamily_moduleFamilyProj k)
      ((framedBundles x η).obj (tuples x (ULift.{u} (Fin (n + 1))))) =>
        FramedConvolution.tuplePush i.2) (N ⋙ hoPull (framedToRan x η))
    ((framedColours _ (pointSlice.leftFibrations_points B
      (η.left.app _ (trivialTorsor k H))) Q).obj C), A.left = L := by
  let hm := isCoCartesianFamily_moduleFamilyProj k
  let hB := pointSlice.leftFibrations_points B (η.left.app _ (trivialTorsor k H))
  let i := Functor.isoWhiskerLeft N
    (toColoursPullComp hm (forgetAll x _ hB) (allSpreadIso X B).hom)
  let j := (toColoursPullComp hm (forgetPoint x _ hB (.tuples X Q))
    (tuplesSpreadIso X B Q).hom).app C
  have hC' := HasCocontinuousPush.factorsFiniteSums_toColours (hm := hm)
    ((hasCocontinuousPush_forgetPoint_tuples x Q hη hH hL _ hB
      (isAffineMorphism_trivialTorsor hη).1).comp (.of_iso (tuplesSpreadIso X B Q))) hC
  have := j.isIso_hom
  exact ⟨colourLift hH hη hL θ hC' j.hom adj i, rfl⟩

end

attribute [local instance] quasicategory_dgAlgebra

variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing G] [HopfAlgebra k G]
  [Algebra.FiniteType k G] [ConnectedSpace (PrimeSpectrum G)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k G))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {B : Prestack k} {S : representationFamily X B ⟶ (automorphicFamily k G X : SSet.{u + 1})}
  {hS : PreservesValuesAndColimits (representationFamily.proj X B)
    (automorphicFamily.proj k G X) S}
  {hG' : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))} {m : ℕ}
  (hG : HopfAlgebra.IsReductive k G) (hI : IsIdentityOnTuples S)
  (hone : ∀ {s : ℕ} (e : Fin (0 + 1) → Fin s)
    {O : (QCoh (spreadPrestack X B (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}, sheafClass O = 1 →
      ∀ N : Δ[0] ⟶ (fibre (globalAutomorphicFamily.proj χ hχ)
        (nerveEquiv.symm (HeckeActionOperad.moduleObject s)) : SSet.{u + 1}), IsAction χ hχ e
          (SSet.const O ≫ fromSpreadSheaves X B 0 ≫ fibreMap S hS.choose _) N N)
  {b : (QCoh (spreadPrestack X B (Labels.{u} m)) : SSet.{u + 1}) ⊗
    (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} m))}
  (hb : IsColourValue hS hG' b)
  {T : (QCoh (spreadPrestack X B (Labels.{u} m)) : SSet.{u + 1}) ⊗
    (halfTwisted L : SSet.{u + 1}) ⟶ halfTwisted L}
  {τ : StableHomotopy.map₂ (isStableCategory_qcoh _) (isStableCategory_halfTwisted L)
      (isStableCategory_halfTwistedProd L _) b ⟶
    StableHomotopy.map₂ (isStableCategory_qcoh _) (isStableCategory_halfTwisted L)
        (isStableCategory_halfTwisted L) T ⋙
      (Functor.whiskeringRight _ _ _).obj (hoHalfTwistedFst L _)}
  (hτ : ∀ A F, (hoHalfTwistedFst L _).IsUniversalArrowTo ((τ.app A).app F))
  {K : StableHomotopy (isStableCategory_qcoh (tuplesDeRham X (Labels.{u} m)))}
  (hK : ∀ V, Subsingleton (K ⟶ (hoPull (toPoint (tuplesDeRham X _))).obj V))

include hG hI hone hb hτ hK

/-- **Crystals without integral kill half-twisted crystals**: there are no maps from the integrals
of the values of such a colour. -/
theorem eq_zero_of_crystal {F F' : HoHalfTwisted L}
    (f : ((StableHomotopy.map₂ (isStableCategory_qcoh _) (isStableCategory_halfTwisted L)
      (isStableCategory_halfTwisted L) T).obj
        ((hoPull (spreadProj X B (Labels.{u} m))).obj K)).obj F ⟶ F') : f = 0 :=
  (hτ _ _ _).injective ((subsingleton_hom_value_crystal hG hI hone hb (K := K.as.as)
    (fun V => hK (hoObj V)) _ _).elim _ _)

variable {x : (algebraPoints X).sections} {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  {η : classifyingPoints k H ⟶ B.obj} (hη : IsClassifyingStack k H η)
  (hL : IsPerfectArtinStack (localSystems X B))
  {μ : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (ranSpread X B)}
  (hμ : SSet.PreservesSmallColimits.{u} μ) {R : HoHalfTwisted L ⥤ HoHalfTwisted L}
  (adj : (StableHomotopy.map₂ (isStableCategory_qcoh _) (isStableCategory_halfTwisted L)
    (isStableCategory_halfTwisted L) T).obj ((hoPull (spreadProj X B (Labels.{u} m))).obj K) ⊣ R)
  (θ : TupleArrows (isCoCartesianFamily_moduleFamilyProj k) B
    (fun n : ℕ => Option (ULift.{u} (Fin (n + 1))))
      (StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_qcoh _) μ ⋙
        toColours _ _ ⋙ (colourPullbacks _).map (allSpreadIso X B).hom)
      (((colourPullbacks _).map (tuplesSpreadIso X B (Labels.{u} m)).hom).obj
        ((toColours _ _).obj ((hoPull (spreadProj X B (Labels.{u} m))).obj K))) R)
  [MonoidalClosed (StableHomotopy (isStableCategory_qcoh ((framedBundles x η).obj (all x))))]

include hH hη hL hμ adj θ

/-- **Crystals without integral have no internal homomorphisms** to the sheaves of half-twisted
crystals on framed bundles. -/
theorem isZero_ihom_of_crystal (hK' : factorsFiniteSums.{u} _ K) (F : HoHalfTwisted L) :
    IsZero ((ihom ((framedColours _ (pointSlice.leftFibrations_points B
      (η.left.app _ (trivialTorsor k H))) (Labels.{u} m)).obj
        ((hoPull (spreadProj X B (Labels.{u} m))).obj K))).obj
      ((StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_qcoh _) μ ⋙
        hoPull (framedToRan x η)).obj F)) := by
  obtain ⟨_, _⟩ := FurtherTheory.StableHomotopy.exists_isTriangulated_map.{u, u + 1}
    (hC := isStableCategory_halfTwisted L) (hD := isStableCategory_qcoh (ranSpread X B)) hμ
  obtain ⟨_, _⟩ := FurtherTheory.StableHomotopy.exists_isTriangulated_map.{u, u + 1}
    (hC := isStableCategory_qcoh (ranSpread X B))
    (hD := isStableCategory_qcoh ((framedBundles x η).obj (.all x)))
    (preservesSmallColimits_underlyingPullback_field (framedToRan x η))
  have hC := HasCocontinuousPush.factorsFiniteSums_hoPull
    (hm := isCoCartesianFamily_moduleFamilyProj k)
    (exists_pushforward_spread (X := X) (J := Labels.{u} m) hη hH hL) hK'
  obtain ⟨A, hA⟩ := exists_framedColoursLift hH hη hL adj θ hC
  refine A.isZero_ihom_of_tuplePushes ?_
  rw [hA]
  exact fun F' f => eq_zero_of_crystal hG hI hone hb hτ hK f

end SatakeTheory.CoarseFunctor

end
