import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coefficient.Proofs.BundleCrystals
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.BundleModules
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.BundleProducts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.Proofs.CrystalValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.Proofs.SheafValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.ValueFunctors
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ColourActions

/-!
# Colours with one value

A colour `O` acts on a half-twisted crystal `F`.  If the value is the exterior product of a crystal
`N` on tuples of points and a half-twisted crystal `F'`, then `O` acts on `F` with the value with
which the colour `N` acts on `F'`.  For local systems, colours that act with one value have one
tensor product with the sheaves on which they act.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3–4.4.

## Main results

* `SatakeTheory.CoarseFunctor.exists_common_value`: half-twisted crystals.
* `SatakeTheory.CoarseFunctor.pullbackClass_mul_eq_of_actsWithValues`: sheaves on local systems.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry DerivedGeometry.Prestack InfinityCat LanglandsStatement
  SSet ClassicalLanglands LanglandsTheory LanglandsSpectral LanglandsSpectral.RankOne
  SatakeTheory.ModuleFibre SatakeTheory.Tori InfinityCat.Operators
  InfinityCat.SymmetricMonoidalInfinityCategory
open LanglandsTheory.ModuleLabels (fromTupleSheaves isEquivalence_fromTupleSheaves)
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.CoarseFunctor

open LabelledOperator

/-- Objects are equivalent if their images in a fibre under an equivalence are so over the base. -/
theorem nonempty_hoObj_iso_of_fibre {C D S : SSet.{u}} [Quasicategory C] {q : D ⟶ S} {s : S _⦋0⦌}
    {M : C ⟶ (fibre q s : SSet.{u})} (hM : IsEquivalence M) {x y : C _⦋0⦌}
    (h : AreNaturallyEquivalentOver q ((SSet.const x : Δ[0] ⟶ C) ≫ M ≫ (fibre q s).ι)
      (SSet.const y ≫ M ≫ (fibre q s).ι)) : Nonempty (hoObj x ≅ hoObj y) := by
  have h := nonempty_hoObj_iso_of_areNaturallyEquivalent
    (hM.cancel_right (areNaturallyEquivalent_of_fibre h)) (stdSimplex.objEquiv.symm (𝟙 _))
  rwa [SSet.const_app_vertex, SSet.const_app_vertex] at h

/-- A map of two variables at constant maps. -/
theorem lift_const_const_comp {A B D K : SSet.{u}} (T : A ⊗ B ⟶ D) (a : A _⦋0⦌) (b : B _⦋0⦌) :
    lift (SSet.const a) (SSet.const b) ≫ T = (SSet.const (T.app (op ⦋0⦌) (a, b)) : K ⟶ D) :=
  SSet.const_comp (Y := A ⊗ B) (a, b) T

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {BG : Prestack k}
  {s m : ℕ} {l : Fin s → Fin (m + 1)}
  {J : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) ⟶
    fibre (pullback.snd (representationFamily.proj X BG) (nerveMap colours))
      (nerveEquiv.symm ⟨PlainOperator.moduleObject s, m, l⟩)}
  (hJ : J ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X BG m ≫ (fibre _ _).ι)

section Bundles

variable {H : Type u} [CommRing H] [HopfAlgebra k H]
  {L : StackLine (bunStack X (hopfGroup k H))}

/-- A half-twisted crystal is an exterior product if its class is. -/
theorem areNaturallyEquivalent_const_exteriorPair [Quasicategory (DGAlgebra k)]
    {hq : IsCoCartesianFamily (moduleFamilyProj k)} {ι : Type u} {T}
    (hT : (qcohMonoidal hq ((squareRootGerbe L).prod (pointsStack X ι)).deRham).IsTensorProduct T)
    {b : (QCoh (tuplesDeRham X ι) : SSet.{u + 1}) ⊗ (halfTwisted L : SSet.{u + 1}) ⟶
      halfTwistedProd L (pointsStack X ι)}
    (hb : b ≫ (halfTwistedProd L _).ι = lift
      (fst _ _ ≫ underlyingPullback (Tori.tuplePart (squareRootGerbe L) ι))
      (snd _ _ ≫ halfTwistedFst L (pointsStack X ι) ≫ (halfTwistedProd L _).ι) ≫ T)
    {K : SSet.{u + 1}} {N : (QCoh (tuplesDeRham X ι) : SSet.{u + 1}) _⦋0⦌}
    {F : (halfTwisted L : SSet.{u + 1}) _⦋0⦌}
    {V : (halfTwistedProd L (pointsStack X ι) : SSet.{u + 1}) _⦋0⦌}
    (hV : sheafClass V.1 = pullbackClass (Tori.tuplePart (squareRootGerbe L) _) (sheafClass N) *
      pullbackClass (bundlePart X (squareRootGerbe L) _) (sheafClass F.1)) :
    AreNaturallyEquivalent (SSet.const V : K ⟶ _) (SSet.const (b.app _ (N, F))) := by
  have := (isStableCategory_halfTwistedProd L (pointsStack X ι)).quasicategory
  have := quasicategory_qcoh ((squareRootGerbe L).prod (pointsStack X ι)).deRham
  obtain ⟨_, _⟩ : (hoFunctor.map (halfTwistedProd L (pointsStack X ι)).ι).toFunctor.Full ∧
      (hoFunctor.map (halfTwistedProd L (pointsStack X ι)).ι).toFunctor.Faithful :=
    OneLabel.full_faithful_fullSubcomplex_ι _
  have h : sheafClass (b.app _ (N, F)).1 =
      pullbackClass (ClassicalPrestack.deRhamMap (ClassicalPrestack.fiberProductFst _ _))
        (sheafClass F.1) *
      pullbackClass (ClassicalPrestack.deRhamMap (ClassicalPrestack.fiberProductSnd _ _))
        (sheafClass ((underlyingPullback (stackTuples X _)).app _ N)) :=
    (congrArg (fun f => sheafClass (f.app (op ⦋0⦌) (N, F))) hb).trans
      (sheafClass_exteriorPair hT N F)
  rw [← pullbackClass_sheafClass, pullbackClass_pullbackClass, mul_comm] at h
  have h' : sheafClass V.1 = sheafClass (b.app _ (N, F)).1 := hV.trans h.symm
  obtain ⟨a⟩ := sheafClass_eq_iff.1 h'
  obtain ⟨e, he⟩ := exists_isInvertibleEdge_of_iso
    ((hoFunctor.map (halfTwistedProd L (pointsStack X ι)).ι).toFunctor.preimageIso
      (X := hoObj V) (Y := hoObj (b.app _ (N, F))) a)
  exact areNaturallyEquivalent_const_of_edge e he

variable [Algebra.FiniteType k H] [IsProper X.hom] {χ : RatioFamily.{u, u + 1} L}
  {hχ : IsDetRatio χ} {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {η : classifyingPoints k Hd ⟶ BG.obj}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S) (hI : IsIdentityOnTuples S)
  (hU : IsUnitalAt (satakeFamily.proj hχ S)
    (pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S) (IsTrivialColour X η))
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  {i : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ S))
    (nerveEquiv.symm (PlainOperator.moduleObject 0))}
  (hi : i ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ S =
    globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι)

include hS hI hU hL hA hi hJ in
/-- **A colour and a crystal on tuples of points with one value.** -/
theorem exists_common_value {O : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌}
    {N : (QCoh (tuplesDeRham X (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌}
    {F F' : (halfTwisted L : SSet.{u + 1}) _⦋0⦌}
    {V : (halfTwistedProd L (pointsStack X (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌}
    (hact : IsAction χ hχ id (SSet.const O ≫ fromSpreadSheaves X BG m ≫ fibreMap S hS.choose _)
      (SSet.const F ≫ halfTwistedFst L _ ≫ crystalsToFibre hG (m + 1))
        ((SSet.const V : Δ[0] ⟶ _) ≫ crystalsToFibre hG (m + 1)))
    (hV : sheafClass V.1 = pullbackClass (Tori.tuplePart (squareRootGerbe L) _) (sheafClass N) *
      pullbackClass (bundlePart X (squareRootGerbe L) _) (sheafClass F'.1)) :
    ∃ z : Δ[0] ⟶ relabelled (plainProj (satakeFamily.proj hχ S)),
      ActsWithValues (plainProj (satakeFamily.proj hχ S)) (representationFamily.proj X BG)
        (pullback.fst _ _ ≫ pullback.snd _ S) (SSet.const O ≫ J ≫ (fibre _ _).ι)
        (SSet.const F ≫ i ≫ (fibre _ _).ι) z ∧
      ActsWithValues (plainProj (satakeFamily.proj hχ S)) (representationFamily.proj X BG)
        (pullback.fst _ _ ≫ pullback.snd _ S)
        (SSet.const N ≫ underlyingPullback (spreadProj X BG (Labels.{u} m)) ≫ J ≫ (fibre _ _).ι)
        (SSet.const F' ≫ i ≫ (fibre _ _).ι) z := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have hQ : IsCoCartesianFibration (plainProj (satakeFamily.proj hχ S)) :=
    .of_isPullback (IsPullback.of_hasPullback _ _)
      (isCoCartesianFibration_satakeFamily hχ hS hG hL hA)
  have := hQ.1
  obtain ⟨D, hD, hD'⟩ := exists_isEquivalence_comp_eq
    (isIso_fibreMap_of_card_eq_zero (hχ := hχ) hS.choose
      (Y := HeckeActionOperad.moduleObject.{u + 1} (m + 1)) rfl)
    (isEquivalence_crystalsToFibre hG (m + 1))
  obtain ⟨M, -, hMD⟩ := exists_relabelled (⟨PlainOperator.moduleObject s, m, l⟩ :
    LabelledOperator.{u + 1}) hD
  have hM : M ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫ pullback.fst _ S =
      crystalsToFibre hG (m + 1) ≫ (fibre _ _).ι :=
    (congrArg (· ≫ pullback.fst _ S) hMD).trans ((Category.assoc _ _ _).trans
      (((congrArg (D ≫ ·) (forgetSource_ι _)).symm.trans (Category.assoc _ _ _).symm).trans
        (congrArg (· ≫ _) hD')))
  obtain ⟨T, hT⟩ := Operators.exists_tensorProduct
    (qcohMonoidal hq ((squareRootGerbe L).prod (pointsStack X (Labels.{u} m))).deRham)
  obtain ⟨b, hb, -⟩ := exists_exteriorPairs (L := L) hT
  have hb' : (SSet.const (b.app (op ⦋0⦌) (N, F')) : Δ[0] ⟶
      (halfTwistedProd L (pointsStack X (Labels.{u} m)) : SSet.{u + 1})) ≫
        (halfTwistedProd L _).ι = lift
        (SSet.const N ≫ underlyingPullback (Tori.tuplePart (squareRootGerbe L) (Labels.{u} m)))
        (SSet.const F' ≫ halfTwistedFst L _ ≫ (halfTwistedProd L _).ι) ≫ T := by
    rw [← lift_const_const_comp, Category.assoc, hb, comp_lift_assoc, lift_fst_assoc,
      lift_snd_assoc]
  have := (hQ.of_isPullback (IsPullback.of_hasPullback _ (nerveMap relabel.{u + 1}))).1
  refine ⟨_, actsWithValues_of_isAction hS hG hL hA hi hJ hM hact,
    (actsWithValues_crystals hS hI hU hG hL hA hi hJ hM hT hb').of_equivalent hQ ?_⟩
  have := (isStableCategory_halfTwistedProd L (pointsStack X (Labels.{u} m))).quasicategory
  rw [← Category.assoc, ← Category.assoc]
  exact ((areNaturallyEquivalent_const_exteriorPair hT hb hV).symm.comp_right M).comp_fibre_ι

end Bundles

section LocalSystems

variable {j : (QCoh (localSystems X BG) : SSet.{u + 1}) ⟶
    fibre (plainProj (spectralFamily.proj X BG)) (nerveEquiv.symm (PlainOperator.moduleObject 0))}
  (hj : j ≫ (fibre _ _).ι ≫ pullback.fst _ _ = spectralFamily.fromSheaves X BG ≫ (fibre _ _).ι)

include hJ hj

/-- The values of a sheaf that acts on an object equivalent to a sheaf on local systems. -/
theorem ActsWithValues.equivalent_const_sheaf [Quasicategory (DGAlgebra k)]
    {hq : IsCoCartesianFamily (moduleFamilyProj k)} {T}
    (hT : (qcohMonoidal hq (localSystemsWithTuples X BG (Labels.{u} m))).IsTensorProduct T)
    {M : (QCoh (localSystemsWithTuples X BG (Labels.{u} m)) : SSet.{u + 1}) ⟶
      fibre (pullback.snd (plainProj (spectralFamily.proj X BG)) (nerveMap relabel))
        (nerveEquiv.symm ⟨PlainOperator.moduleObject s, m, l⟩)}
    (hM : M ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _ =
      fromTupleSheaves X BG (m + 1) ≫ (fibre _ _).ι)
    {O : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌}
    {F : (QCoh (localSystems X BG) : SSet.{u + 1}) _⦋0⦌}
    {K : SSet.{u + 1}} {a : K ⟶ plainPart (spectralFamily.proj X BG)} {z}
    (h : ActsWithValues (plainProj (spectralFamily.proj X BG)) (representationFamily.proj X BG)
      (pullback.fst _ _ ≫ spectralFamily.keepColours X BG) (SSet.const O ≫ J ≫ (fibre _ _).ι) a z)
    (e : AreNaturallyEquivalentOver (plainProj (spectralFamily.proj X BG)) a
      (SSet.const F ≫ j ≫ (fibre _ _).ι)) :
    AreNaturallyEquivalentOver (pullback.snd _ _) z (SSet.const (T.app (op ⦋0⦌)
      ((underlyingPullback (restrictToTuple X BG (Labels.{u} m))).app _ O,
        (underlyingPullback (forgetTuple X BG (Labels.{u} m))).app _ F)) ≫ M ≫ (fibre _ _).ι) := by
  have hR := LanglandsSpectral.isCoCartesianFibration_representationFamily X BG
  have hQ := SpectralFibration.isCoCartesianFibration_spectralFamily X BG
  exact h.equivalent (.of_isPullback (IsPullback.of_hasPullback _ _) hQ) hR
    (plainPart_colours (spectralFamily.keepColours_proj X BG))
    (isCoCartesianEdge_plainPart_colours hQ (isCoCartesianEdge_spectralFamily_keepColours X BG))
    (fun P => exists_value_spectralFamily X BG (PlainOperator.forgetColours.app P) (fun _ => rfl)
      Function.bijective_id _)
    (actsWithValues_sheaves hj hJ hM hT ((congrArg₂ (fun f g => lift f g ≫ T)
      (SSet.const_comp O _) (SSet.const_comp F _)).trans (lift_const_const_comp T _ _)).symm) e

/-- **Colours with one value** on sheaves on local systems. -/
theorem pullbackClass_mul_eq_of_actsWithValues
    {O O' : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌}
    {F F' : (QCoh (localSystems X BG) : SSet.{u + 1}) _⦋0⦌}
    {a a' : (Δ[0] : SSet.{u + 1}) ⟶ plainPart (spectralFamily.proj X BG)} {z}
    (h : ActsWithValues (plainProj (spectralFamily.proj X BG)) (representationFamily.proj X BG)
      (pullback.fst _ _ ≫ spectralFamily.keepColours X BG) (SSet.const O ≫ J ≫ (fibre _ _).ι) a z)
    (h' : ActsWithValues (plainProj (spectralFamily.proj X BG)) (representationFamily.proj X BG)
      (pullback.fst _ _ ≫ spectralFamily.keepColours X BG) (SSet.const O' ≫ J ≫ (fibre _ _).ι) a' z)
    (e : AreNaturallyEquivalentOver (plainProj (spectralFamily.proj X BG)) a
      (SSet.const F ≫ j ≫ (fibre _ _).ι))
    (e' : AreNaturallyEquivalentOver (plainProj (spectralFamily.proj X BG)) a'
      (SSet.const F' ≫ j ≫ (fibre _ _).ι)) :
    pullbackClass (restrictToTuple X BG _) (sheafClass O) *
        pullbackClass (forgetTuple X BG _) (sheafClass F) =
      pullbackClass (restrictToTuple X BG _) (sheafClass O') *
        pullbackClass (forgetTuple X BG _) (sheafClass F') := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have hp : IsCoCartesianFibration (pullback.snd (plainProj (spectralFamily.proj X BG))
      (nerveMap relabel.{u + 1})) := .of_isPullback (IsPullback.of_hasPullback _ _)
        (.of_isPullback (IsPullback.of_hasPullback _ _)
          (SpectralFibration.isCoCartesianFibration_spectralFamily X BG))
  have := quasicategory_qcoh (localSystemsWithTuples X BG (Labels.{u} m))
  obtain ⟨M, hME, hM⟩ := exists_relabelled (⟨PlainOperator.moduleObject s, m, l⟩ :
    LabelledOperator.{u + 1}) (isEquivalence_fromTupleSheaves X BG (m + 1))
  obtain ⟨T, hT⟩ := Operators.exists_tensorProduct
    (qcohMonoidal hq (localSystemsWithTuples X BG (Labels.{u} m)))
  have ht (O : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌)
      (F : (QCoh (localSystems X BG) : SSet.{u + 1}) _⦋0⦌) := (sheafClass_tensorProduct hq hT
    ((underlyingPullback (restrictToTuple X BG (Labels.{u} m))).app _ O)
    ((underlyingPullback (forgetTuple X BG (Labels.{u} m))).app _ F)).trans (congrArg₂ (· * ·)
      (pullbackClass_sheafClass _ _).symm (pullbackClass_sheafClass _ _).symm)
  have k := CatTransfer.areNaturallyEquivalentOver_trans hp
    (CatTransfer.areNaturallyEquivalentOver_symm hp (h.equivalent_const_sheaf hJ hj hT hM e))
      (h'.equivalent_const_sheaf hJ hj hT hM e')
  exact (ht O F).symm.trans ((sheafClass_eq_iff.2 (nonempty_hoObj_iso_of_fibre hME k)).trans
    (ht O' F'))

end LocalSystems

end SatakeTheory.CoarseFunctor

end
