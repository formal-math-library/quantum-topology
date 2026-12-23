import Canon.Lemmas.LanglandsSpectral.RK1.Laumon.Proofs.LaumonTransform
import Canon.Lemmas.MainEquivalence.Action.Proofs.LinearFunctors
import Canon.Lemmas.MainEquivalence.TensorLinear.CouniversalArrows
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.CouniversalLabels

/-!
# Functors with labels commute with integrals over the labels

A functor with labels keeps exterior products of half-twisted crystals and crystals on the tuples of
points.  At a point of the curve this says that it is linear over the complexes of vector spaces.
So it commutes with integrals over the labels: couniversal arrows of the functor without labels stay
couniversal after pullback.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `SatakeTheory.CoarseFunctor.IsLabelledFunctor.areNaturallyEquivalent_constant`: linearity.
* `SatakeTheory.CoarseFunctor.IsLabelledFunctor.keepsCouniversal`: integrals.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat LanglandsStatement SSet ClassicalLanglands LanglandsTheory
  DerivedGeometry.Prestack SatakeTheory.ModuleFibre LanglandsSpectral LanglandsSpectral.RankOne
  SatakeTheory.MainEquivalence
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.CoarseFunctor

section Constant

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
  (hI : IsIdentityOnTuples S) {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {η : classifyingPoints k Hd ⟶ BG.obj} (hU : IsUnitalAt (satakeFamily.proj hχ S)
    (pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S) (IsTrivialColour X η))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  [Quasicategory (DGAlgebra k)] {hq : IsCoCartesianFamily (moduleFamilyProj k)}

include hc hI hU hL hA

omit [IsAlgClosed k] in
/-- Functors with labels keep exterior products, in families. -/
theorem IsLabelledFunctor.areNaturallyEquivalent_exteriorFamily {K : SSet.{u + 1}} {T}
    (hT : (qcohMonoidal hq (rootedTuples L (m + 1)).deRham).IsTensorProduct T) {T'}
    (hT' : (qcohMonoidal hq (localSystemsWithTuples X BG (Labels.{u} m))).IsTensorProduct T')
    {V : K ⟶ (QCoh (tuplesDeRham X (Labels.{u} m)) : SSet.{u + 1})}
    {y : K ⟶ (halfTwisted L : SSet.{u + 1})}
    {z : K ⟶ (halfTwistedProd L (pointsStack X (Labels.{u} m)) : SSet.{u + 1})}
    (hz : z ≫ (halfTwistedProd L _).ι =
      lift (V ≫ underlyingPullback (Tori.tuplePart (squareRootGerbe L) (Labels.{u} m)))
        ((y ≫ halfTwistedFst L _) ≫ (halfTwistedProd L _).ι) ≫ T) :
    AreNaturallyEquivalent (z ≫ c₁)
      (lift (V ≫ underlyingPullback (Prestack.prod.snd (localSystems X BG) _))
        ((y ≫ c) ≫ underlyingPullback (forgetTuple X BG (Labels.{u} m))) ≫ T') := by
  obtain ⟨E, hE⟩ := exists_exteriorFamily hT (fst (QCoh (tuplesDeRham X (Labels.{u} m)) :
    SSet.{u + 1}) (halfTwisted L : SSet.{u + 1})) (snd _ _ ≫ halfTwistedFst L _)
  replace hE := hE.trans (congrArg (fun w => lift _ w ≫ T) (Category.assoc _ _ _))
  obtain rfl : lift V y ≫ E = z := by
    refine (cancel_mono (halfTwistedProd L _).ι).1 ((Category.assoc _ _ _).trans
      ((congrArg (lift V y ≫ ·) hE).trans (Eq.trans ?_ hz.symm)))
    rw [comp_lift_assoc, lift_fst_assoc, lift_snd_assoc]
    exact congrArg (fun w => lift _ w ≫ T) (Category.assoc _ _ _).symm
  refine (congrArg₂ AreNaturallyEquivalent (Category.assoc _ _ _).symm ?_).mp
    ((hc.areNaturallyEquivalent_exterior hI hU hL hA hT hE hT').comp_left (lift V y))
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ T') ((comp_lift _ _ _).trans
    (congrArg₂ lift (lift_fst_assoc _ _ _) ((lift_snd_assoc _ _ _).trans
      (Category.assoc _ _ _).symm))))

/-- **Functors with labels are linear over the complexes of vector spaces.** -/
theorem IsLabelledFunctor.areNaturallyEquivalent_constant {K : SSet.{u + 1}}
    {V : K ⟶ (QCoh (point k) : SSet.{u + 1})} {y y' : K ⟶ (halfTwisted L : SSet.{u + 1})} {T₀}
    (hT₀ : (qcohMonoidal hq (squareRootGerbe L).deRham).IsTensorProduct T₀)
    (hy : y' ≫ (halfTwisted L).ι =
      lift (V ≫ underlyingPullback (toPoint _)) (y ≫ (halfTwisted L).ι) ≫ T₀) {T₂}
    (hT₂ : (qcohMonoidal hq (localSystems X BG)).IsTensorProduct T₂) :
    AreNaturallyEquivalent (y' ≫ c) (lift (V ≫ underlyingPullback (toPoint _)) (y ≫ c) ≫ T₂) := by
  obtain ⟨T, hT⟩ := Operators.exists_tensorProduct
    (qcohMonoidal hq (rootedTuples L (m + 1)).deRham)
  obtain ⟨T', hT'⟩ := Operators.exists_tensorProduct
    (qcohMonoidal hq (localSystemsWithTuples X BG (Labels.{u} m)))
  -- a point of the curve gives a section of the projection
  obtain ⟨x⟩ := LanglandsTheory.nonempty_rationalPoint X
  obtain ⟨z, -⟩ := exists_point_withConstant fun _ : Labels.{u} m => x
  let s : localSystems X BG ⟶ localSystemsWithTuples X BG (Labels.{u} m) :=
    Prestack.prod.lift (𝟙 _) (toPoint _ ≫ z)
  have hs : underlyingPullback (forgetTuple X BG (Labels.{u} m)) ≫ underlyingPullback s = 𝟙 _ :=
    (Prestack.underlyingPullback_comp _ _).symm.trans ((congrArg underlyingPullback
      (Prestack.prod.lift_fst _ _)).trans (Prestack.underlyingPullback_id _))
  let V' := V ≫ underlyingPullback (toPoint (tuplesDeRham X (Labels.{u} m)))
  obtain ⟨w, hw⟩ := exists_exteriorFamily hT V' (y ≫ halfTwistedFst L _)
  have h₁ : AreNaturallyEquivalent (y' ≫ halfTwistedFst L _) w := by
    refine areNaturallyEquivalent_comp_of_tensor (halfTwistedFst_ι L _) hT₀ hT hy (hw.trans ?_)
    refine congrArg₂ (fun v w => lift v w ≫ T) ?_ ?_
    · rw [Category.assoc, Category.assoc, ← Prestack.underlyingPullback_comp,
        ← Prestack.underlyingPullback_comp]
      exact congrArg (V ≫ underlyingPullback ·) (toPoint_ext _ _)
    · exact (Category.assoc _ _ _).trans ((congrArg (y ≫ ·) (halfTwistedFst_ι L _)).trans
        (Category.assoc _ _ _).symm)
  have := quasicategory_qcoh (localSystemsWithTuples X BG (Labels.{u} m))
  have := quasicategory_qcoh (localSystems X BG)
  have h₂ := (((hc.halfTwistedFst_comp.comp_left y').symm.trans ((congrArg
    (AreNaturallyEquivalent · _) (Category.assoc _ _ _)).mp (h₁.comp_right c₁))).trans
      (hc.areNaturallyEquivalent_exteriorFamily hI hU hL hA hT hT' hw)).comp_right
        (underlyingPullback s)
  refine (congrArg₂ AreNaturallyEquivalent ?_ ?_).mp (h₂.trans
    (Operators.areNaturallyEquivalent_lift_comp_tensor
      (C := qcohMonoidal hq (localSystemsWithTuples X BG (Labels.{u} m)))
      (D := qcohMonoidal hq (localSystems X BG)) (isSymMonFunctor_pullback hq s) hT' hT₂ _ _).symm)
  · rw [Category.assoc, Category.assoc, hs, Category.comp_id]
  · refine congrArg₂ (fun v w => lift v w ≫ T₂) ?_ ?_
    · have e : ((V ≫ underlyingPullback (toPoint (tuplesDeRham X (Labels.{u} m)))) ≫
          underlyingPullback (Prestack.prod.snd (localSystems X BG) _)) ≫ underlyingPullback s =
            V ≫ underlyingPullback (toPoint _) := by
        rw [Category.assoc, Category.assoc, ← Prestack.underlyingPullback_comp,
          ← Prestack.underlyingPullback_comp]
        exact congrArg (V ≫ underlyingPullback ·) (toPoint_ext _ _)
      exact e
    · exact (Category.assoc _ _ _).trans ((congrArg ((y ≫ c) ≫ ·) hs).trans (Category.comp_id _))

end Constant

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))} {m : ℕ}
  {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
  {c₁ : (halfTwistedProd L (pointsStack X (Labels.{u} m)) : SSet.{u + 1}) ⟶
    QCoh (localSystemsWithTuples X BG (Labels.{u} m))} (hc : IsLabelledFunctor hS hG c c₁)
  (hI : IsIdentityOnTuples S) {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {η : classifyingPoints k Hd ⟶ BG.obj} (hU : IsUnitalAt (satakeFamily.proj hχ S)
    (pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S) (IsTrivialColour X η))
  (hH : HopfAlgebra.IsReductive k H) (hLS : IsPerfectArtinStack (localSystems X BG))

include hc hI hU hH

/-- Values at exterior products with one half-twisted crystal. -/
theorem IsLabelledFunctor.areNaturallyEquivalent_exteriorCrystals [Quasicategory (DGAlgebra k)]
    {hq : IsCoCartesianFamily (moduleFamilyProj k)} {T}
    (hT : (qcohMonoidal hq (rootedTuples L (m + 1)).deRham).IsTensorProduct T) {T'}
    (hT' : (qcohMonoidal hq (localSystemsWithTuples X BG (Labels.{u} m))).IsTensorProduct T')
    {F : (halfTwisted L : SSet.{u + 1}) _⦋0⦌}
    {E : (QCoh (tuplesDeRham X (Labels.{u} m)) : SSet.{u + 1}) ⟶
      halfTwistedProd L (pointsStack X (Labels.{u} m))}
    (hE : E ≫ (halfTwistedProd L _).ι = lift
      (underlyingPullback (Tori.tuplePart (squareRootGerbe L) (Labels.{u} m)))
        (SSet.const ((halfTwistedFst L _).app _ F).1) ≫ T) :
    AreNaturallyEquivalent (E ≫ c₁) (lift (underlyingPullback (Prestack.prod.snd _ _))
      (SSet.const ((underlyingPullback (forgetTuple X BG (Labels.{u} m))).app _ (c.app _ F))) ≫
        T') := by
  have hL := (leftFibrations_chains (X := X) hH).1
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  refine (congrArg (AreNaturallyEquivalent _) ?_).mp (hc.areNaturallyEquivalent_exteriorFamily hI hU
    hL hA hT hT' (V := 𝟙 _) (y := SSet.const F) (hE.trans
      (congrArg₂ (fun v w => lift v w ≫ T) (Category.id_comp _).symm ?_)))
  · exact congrArg₂ (fun v w => lift v w ≫ T') (Category.id_comp _)
      ((congrArg (· ≫ underlyingPullback _) (SSet.const_comp F c)).trans (SSet.const_comp _ _))
  · exact (congrArg (· ≫ (halfTwistedProd L _).ι) (SSet.const_comp F _)).symm

/-- The constant functor at a half-twisted crystal, tensored with complexes of vector spaces. -/
theorem IsLabelledFunctor.areNaturallyEquivalent_constantCrystals [Quasicategory (DGAlgebra k)]
    {hq : IsCoCartesianFamily (moduleFamilyProj k)} {T}
    (hT : (qcohMonoidal hq (squareRootGerbe L).deRham).IsTensorProduct T) {T'}
    (hT' : (qcohMonoidal hq (localSystems X BG)).IsTensorProduct T')
    {F : (halfTwisted L : SSet.{u + 1}) _⦋0⦌}
    {y : (QCoh (point k) : SSet.{u + 1}) ⟶ halfTwisted L} (hy : y ≫ (halfTwisted L).ι =
      lift (underlyingPullback (toPoint _)) (SSet.const F.1) ≫ T) :
    AreNaturallyEquivalent (y ≫ c)
      (lift (underlyingPullback (toPoint _)) (SSet.const (c.app _ F)) ≫ T') := by
  have hL := (leftFibrations_chains (X := X) hH).1
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  refine (congrArg (AreNaturallyEquivalent _) (congrArg₂ (fun v w => lift v w ≫ T')
    (Category.id_comp _) (SSet.const_comp F c))).mp (hc.areNaturallyEquivalent_constant hI hU hL hA
      hT (V := 𝟙 _) (y := SSet.const F) (hy.trans (congrArg₂ (fun v w => lift v w ≫ T)
        (Category.id_comp _).symm (SSet.const_comp F (halfTwisted L).ι).symm)) hT')

variable (hLS : IsPerfectArtinStack (localSystems X BG))

include hLS

/-- Universal arrows from exterior products are kept by functors with labels. -/
theorem IsLabelledFunctor.exists_isUniversalArrowTo
    {R₂ : (QCoh (localSystems X BG) : SSet.{u + 1}).Subcomplex}
    {R₃ : (QCoh (localSystemsWithTuples X BG (Labels.{u} m)) : SSet.{u + 1}).Subcomplex}
    (hR₂ : R₂ = ⊤) (hR₃ : R₃ = ⊤) (h₂ : IsStableCategory (R₂ : SSet.{u + 1}))
    (h₃ : IsStableCategory (R₃ : SSet.{u + 1})) {Q : (R₂ : SSet.{u + 1}) ⟶ R₃}
    (hQ : Q ≫ R₃.ι = R₂.ι ≫ underlyingPullback (forgetTuple X BG (Labels.{u} m)))
    {a : (halfTwistedProd L (pointsStack X (Labels.{u} m)) : SSet.{u + 1}) ⟶ R₃}
    (ha : a ≫ R₃.ι = c₁) {b : (halfTwisted L : SSet.{u + 1}) ⟶ R₂} (hb : b ≫ R₂.ι = c)
    (α : hoHalfTwistedFst L (pointsStack X (Labels.{u} m)) ⋙
        StableHomotopy.map (isStableCategory_halfTwistedProd L _) h₃ a ≅
      StableHomotopy.map (isStableCategory_halfTwisted L) h₂ b ⋙ StableHomotopy.map h₂ h₃ Q)
    (W : exteriorProducts L (Labels.{u} m)) :
    ∃ (M : HoHalfTwisted L) (η : W.1 ⟶ (hoHalfTwistedFst L _).obj M),
      (hoHalfTwistedFst L _).IsUniversalArrowTo η ∧ (StableHomotopy.map h₂ h₃ Q).IsUniversalArrowTo
        ((StableHomotopy.map _ h₃ a).map η ≫ α.hom.app M) := by
  subst ha hb
  obtain ⟨W, F, V, hW⟩ := W
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  obtain ⟨T₀, hT₀⟩ := Operators.exists_tensorProduct (qcohMonoidal hm (squareRootGerbe L).deRham)
  obtain ⟨T₁, hT₁⟩ := Operators.exists_tensorProduct
    (qcohMonoidal hm (rootedTuples L (m + 1)).deRham)
  obtain ⟨T₂, hT₂⟩ := Operators.exists_tensorProduct (qcohMonoidal hm (localSystems X BG))
  obtain ⟨T₃, hT₃⟩ := Operators.exists_tensorProduct
    (qcohMonoidal hm (localSystemsWithTuples X BG (Labels.{u} m)))
  obtain ⟨E, hE⟩ := exists_exteriorCrystals hT₁ ((halfTwistedFst L _).app _ F) (𝟙 _)
  rw [Category.comp_id] at hE
  obtain ⟨y, hy⟩ := exists_constantCrystals hT₀ F
  have hι {Y : SSet.{u + 1}} {R : Y.Subcomplex} (h : R = ⊤) : IsIso R.ι := by
    subst h
    exact (Subcomplex.topIso Y).isIso_hom
  let E' : (QCoh (tuplesDeRham X (Labels.{u} m)) : SSet.{u + 1}) ⟶ R₃ := Subcomplex.lift
    (lift (underlyingPullback (Prestack.prod.snd (localSystems X BG) _))
      (SSet.const (Q.app _ (b.app _ F)).1) ≫ T₃) (le_top.trans hR₃.ge)
  let y' : (QCoh (point k) : SSet.{u + 1}) ⟶ R₂ := Subcomplex.lift
    (lift (underlyingPullback (toPoint _)) (SSet.const (b.app _ F).1) ≫ T₂) (le_top.trans hR₂.ge)
  have hF : (underlyingPullback (forgetTuple X BG (Labels.{u} m))).app _ (b.app _ F).1 =
      (Q.app _ (b.app _ F)).1 := congrArg (fun f : (R₂ : SSet.{u + 1}) ⟶
        QCoh (localSystemsWithTuples X BG (Labels.{u} m)) => f.app _ (b.app _ F)) hQ.symm
  have e : AreNaturallyEquivalent (E ≫ a) E' := by
    refine areNaturallyEquivalent_of_comp_isIso (hι hR₃) ((congrArg₂ AreNaturallyEquivalent
      (Category.assoc _ _ _).symm (Eq.trans ?_ (Subcomplex.lift_ι _ _).symm)).mp
        (hc.areNaturallyEquivalent_exteriorCrystals hI hU hH hT₁ hT₃ hE))
    exact congrArg (fun z => lift _ (SSet.const z) ≫ T₃) hF
  have e' : AreNaturallyEquivalent (y ≫ b) y' := by
    refine areNaturallyEquivalent_of_comp_isIso (hι hR₂) ((congrArg₂ AreNaturallyEquivalent
      (Category.assoc _ _ _).symm (Subcomplex.lift_ι _ _).symm).mp
        (hc.areNaturallyEquivalent_constantCrystals hI hU hH hT₀ hT₂ hy))
  have hu (Y : SSet.{u + 1}) : (⊤ : Y.Subcomplex) = InfinityCat.fullSubcomplex Y Set.univ :=
    Subfunctor.ext (funext fun _ => (Set.eq_univ_of_forall fun _ _ => trivial).symm)
  have hP₀ := full_faithful_partColours (hS := isStableCategory_halfTwisted L) rfl
  have hP₁ := full_faithful_partColours
    (hS := isStableCategory_halfTwistedProd L (pointsStack X (Labels.{u} m))) rfl
  have hP₂ := full_faithful_partColours (hS := h₂) (hR₂.trans (hu _))
  have hP₃ := full_faithful_partColours (hS := h₃) (hR₃.trans (hu _))
  have := hP₀.1
  have := hP₀.2
  have := hP₁.1
  have := hP₁.2
  have := hP₂.1
  have := hP₂.2
  have := hP₃.1
  have := hP₃.2
  obtain ⟨_, hL'⟩ := (isPresentablySymmetricMonoidal_qcoh_gerbeBun hH X L).1
  obtain ⟨_, hR'⟩ := exists_isPresentable_qcoh_of_isPerfectArtinStack hLS
  have : LocallySmall.{u} (sheafColours (squareRootGerbe L).deRham) :=
    locallySmallColours_of_isPresentable (hm := hm) hL'
  have : LocallySmall.{u} (sheafColours (localSystems X BG)) :=
    locallySmallColours_of_isPresentable (hm := hm) hR'
  exact exists_isUniversalArrowTo_exteriorProduct
    (Y₃ := localSystemsWithTuples X BG (Labels.{u} m))
    (isPullback_bundlePart (X := X) (squareRootGerbe L)).flip
    (isPullback_points_prodSnd (localSystems X BG) _) (halfTwistedFst_ι L _) hQ α (M := F)
    hT₀ hT₁ hT₂ hT₃ hE hy (Subcomplex.lift_ι _ _) (Subcomplex.lift_ι _ _) e e' V
    (nonempty_iso_exteriorCrystals hT₁ hE V hW).some

/-- **Functors with labels commute with integrals over the labels**: couniversal arrows of the
functor without labels stay couniversal after pullback. -/
theorem IsLabelledFunctor.keepsCouniversal :
    KeepsCouniversal (hoHalfTwistedFst L (pointsStack X (Labels.{u} m)))
      (StableHomotopy.map (isStableCategory_halfTwistedProd L _) (isStableCategory_qcoh _) c₁)
      (StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_qcoh _) c)
      (StableHomotopy.map (isStableCategory_qcoh _) (isStableCategory_qcoh _)
        (underlyingPullback (forgetTuple X BG (Labels.{u} m)))) := by
  intro α R Y κ hκ N
  let D₂ := isStableCategory_qcoh (localSystems X BG)
  let D₃ := isStableCategory_qcoh (localSystemsWithTuples X BG (Labels.{u} m))
  let e₂ := Subcomplex.topIso (QCoh (localSystems X BG) : SSet.{u + 1})
  let e₃ := Subcomplex.topIso (QCoh (localSystemsWithTuples X BG (Labels.{u} m)) : SSet.{u + 1})
  have h₂ := isStableCategory_of_iso e₂.symm D₂
  have h₃ := isStableCategory_of_iso e₃.symm D₃
  have := h₂.quasicategory
  have := h₃.quasicategory
  have := D₂.quasicategory
  have := D₃.quasicategory
  let b := c ≫ e₂.inv
  let a := c₁ ≫ e₃.inv
  let Q := e₂.hom ≫ underlyingPullback (forgetTuple X BG (Labels.{u} m)) ≫ e₃.inv
  have : (StableHomotopy.map (isStableCategory_halfTwistedProd L
      (pointsStack X (Labels.{u} m))) h₃ a).IsLeftAdjoint := by
    obtain ⟨hP₀, hP⟩ := exists_isPresentable_halfTwistedProd hH L (Labels.{u} m)
    obtain ⟨_, hT⟩ := exists_isPresentable_qcoh_tuplesDeRham X (Labels.{u} m)
    obtain ⟨hQ₀, hQ⟩ := exists_isPresentable_qcoh_prod hLS hT
    obtain ⟨G, ⟨adj⟩⟩ := exists_adjunction_of_overObjects
      (C := ⟨halfTwistedProd L (pointsStack X (Labels.{u} m)), hP₀⟩)
      (D := ⟨QCoh (localSystemsWithTuples X BG (Labels.{u} m)), hQ₀⟩) (ObjectProperty.homMk c₁)
      (exists_isStronglyFinal_overObjects hP (hasSmallFillers_of_locallySmall hQ.2.1) c₁
        ((preservesSmallColimits_iff _).1 hc.preservesSmallColimits))
    have : (StableHomotopy.map (isStableCategory_halfTwistedProd L _) D₃ c₁).IsLeftAdjoint :=
      ⟨_, ⟨adj.homotopyCategoryAdjunction⟩⟩
    have : (StableHomotopy.map D₃ h₃ e₃.inv).IsEquivalence :=
      StableHomotopy.isEquivalence_map (isEquivalence_of_isIso _)
    rw [StableHomotopy.map_comp (hD := D₃)]
    infer_instance
  have : (StableHomotopy.map h₂ D₂ e₂.hom).IsEquivalence :=
    StableHomotopy.isEquivalence_map (isEquivalence_of_isIso _)
  have : (StableHomotopy.map h₃ D₃ e₃.hom).IsEquivalence :=
    StableHomotopy.isEquivalence_map (isEquivalence_of_isIso _)
  have sκ : StableHomotopy.map (isStableCategory_halfTwistedProd L _) h₃ a ⋙
      StableHomotopy.map h₃ D₃ e₃.hom ≅ 𝟭 _ ⋙ StableHomotopy.map _ D₃ c₁ :=
    eqToIso ((StableHomotopy.map_comp a e₃.hom).symm.trans (congrArg (StableHomotopy.map _ D₃)
      (by simp [a])))
  have s : StableHomotopy.map (isStableCategory_halfTwisted L) h₂ b ⋙
      StableHomotopy.map h₂ D₂ e₂.hom ≅ 𝟭 _ ⋙ StableHomotopy.map _ D₂ c :=
    eqToIso ((StableHomotopy.map_comp b e₂.hom).symm.trans (congrArg (StableHomotopy.map _ D₂)
      (by simp [b])))
  have sa : StableHomotopy.map h₂ h₃ Q ⋙ StableHomotopy.map h₃ D₃ e₃.hom ≅
      StableHomotopy.map h₂ D₂ e₂.hom ⋙ StableHomotopy.map D₂ D₃
        (underlyingPullback (forgetTuple X BG (Labels.{u} m))) :=
    eqToIso ((StableHomotopy.map_comp Q e₃.hom).symm.trans ((congrArg (StableHomotopy.map h₂ D₃)
      (by simp [Q])).trans (StableHomotopy.map_comp _ _)))
  exact bijective_of_couniversalSquares (J := 𝟭 _) (L := 𝟭 _)
    (P := hoHalfTwistedFst L (pointsStack X (Labels.{u} m)))
    (Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm) sκ s sa
    (fun i _ _ _ hθ => bijective_map_comp_of_detects i
      (isIso_of_bijective_exteriorProducts hH L _)
      (hc.exists_isUniversalArrowTo hI hU hH hLS rfl rfl h₂ h₃ rfl rfl rfl i)
        hθ) α hκ N

end SatakeTheory.CoarseFunctor
