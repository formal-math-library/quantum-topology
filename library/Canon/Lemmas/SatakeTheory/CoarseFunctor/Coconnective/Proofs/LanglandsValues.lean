import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.PointEvaluation
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.CommonValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.PointValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Gluing.Proofs.EvaluationAtPoint
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.Proofs.LanglandsFunctors
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.EntryRestriction

/-!
# Langlands functors and colours at a point

A colour acts on half-twisted crystals on the stack of bundles, and its values have restrictions to
a point of the curve.  A Langlands functor takes this restriction to the tensor product of the image
of the crystal with the value of the colour at local systems at this point.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `SatakeTheory.CoarseFunctor.atPoint_restrictToTuple_entryValue`: the value at a point.
* `SatakeTheory.CoarseFunctor.exists_sheafClass_map_value`: Langlands functors and colours.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry DerivedGeometry.Prestack InfinityCat LanglandsStatement
  SSet ClassicalLanglands LanglandsTheory LanglandsSpectral SatakeTheory.ModuleFibre SatakeTheory.Tori
open LanglandsTheory.ModuleLabels (isEquivalence_fromTupleSheaves)
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.CoarseFunctor

section Evaluation

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} (W : Prestack k) {J : Type u}
  (x : point k ⟶ tuplesDeRham X J) (j : J)

set_option maxHeartbeats 8000000 in
/-- **The value of a local system at a point** is that of its restriction to a tuple. -/
theorem atPoint_restrictToTuple_entryValue :
    atPoint (localSystems X W) x ≫ restrictToTuple X W J ≫ entryValue X W j =
      evaluationAt (x ≫ entryPoint X j) W := by
  have h : atPoint (localSystems X W) x ≫ Prestack.prod.map (𝟙 _) (entryPoint X j) =
      atPoint (localSystems X W) (x ≫ entryPoint X j) :=
    Prestack.prod.hom_ext ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (Prestack.prod.map_fst _ _)).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (Prestack.prod.lift_fst _ _)).trans ((Category.id_comp _).trans
          (Prestack.prod.lift_fst _ _).symm)))))
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Prestack.prod.map_snd _ _)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (Prestack.prod.lift_snd _ _)).trans
          ((Category.assoc _ _ _).trans (Prestack.prod.lift_snd _ _).symm)))))
  refine (congrArg (atPoint (localSystems X W) x ≫ ·) (restrictToTuple_entryValue X W j)).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_))
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
  exact congrArg (fun f => f ≫ (universalLocalSystem X W).left) rfl

/-- The class of the value at a point. -/
theorem pullbackClass_atPoint_entryValue [CharZero k] (w : SheafClasses W) :
    pullbackClass (atPoint (localSystems X W) x ≫ restrictToTuple X W J)
        (pullbackClass (entryValue X W j) w) =
      pullbackClass (evaluationAt (x ≫ entryPoint X j) W) w := by
  rw [pullbackClass_pullbackClass]
  exact congrArg (fun f => pullbackClass f w) ((Category.assoc _ _ _).trans
    (atPoint_restrictToTuple_entryValue W x j))

end Evaluation

/-- An equation of classes on a prestack over `D`, at a section over a point of `D`. -/
theorem eq_pullbackClass_mul_of_section {k : Type u} [Field k] [CharZero k] {Y T R D : Prestack k}
    {f : T ⟶ Y} {r : T ⟶ R} {π : R ⟶ D} {t : Y ⟶ T} {x : point k ⟶ D} (hf : t ≫ f = 𝟙 Y)
    (hr : t ≫ r ≫ π = toPoint Y ≫ x) {d : SheafClasses D} (hd : pullbackClass x d = 1)
    {a b : SheafClasses Y} {o : SheafClasses R}
    (h : pullbackClass r (pullbackClass π d * o) * pullbackClass f a =
      pullbackClass r (pullbackClass π d) * pullbackClass f b) :
    b = pullbackClass (t ≫ r) o * a := by
  have h₁ : pullbackClass t (pullbackClass r (pullbackClass π d)) = 1 := by
    rw [pullbackClass_pullbackClass, pullbackClass_pullbackClass, Category.assoc, hr,
      ← pullbackClass_pullbackClass, hd, map_one]
  have h₂ (c : SheafClasses Y) : pullbackClass t (pullbackClass f c) = c := by
    obtain ⟨C, rfl⟩ := exists_sheafClass_eq c
    rw [pullbackClass_pullbackClass, hf, pullbackClass_sheafClass, Prestack.underlyingPullback_id]
    rfl
  have h' := congrArg (pullbackClass t) h
  rw [map_mul, map_mul, map_mul, map_mul, h₁, h₂, h₂, one_mul, one_mul,
    pullbackClass_pullbackClass] at h'
  exact h'.symm

/-- The value of a colour on one half-twisted crystal. -/
theorem IsColourValue.isAction_const {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))}
    [IsProper X.hom] {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L}
    {hχ : IsDetRatio χ} {BG : Prestack k}
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    {hS : PreservesValuesAndColimits (representationFamily.proj X BG)
      (automorphicFamily.proj k H X) S}
    {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))} {m : ℕ}
    {b : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) ⊗
      (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} m))}
    (hb : IsColourValue hS hG b) {K : SSet.{u + 1}}
    (O : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌)
    (F : (halfTwisted L : SSet.{u + 1}) _⦋0⦌) :
    IsAction χ hχ id (SSet.const O ≫ fromSpreadSheaves X BG m ≫ fibreMap S hS.choose _)
      (SSet.const F ≫ halfTwistedFst L _ ≫ crystalsToFibre hG (m + 1))
        ((SSet.const (b.app _ (O, F)) : K ⟶ _) ≫ crystalsToFibre hG (m + 1)) := by
  have h := hb.precomp (lift (SSet.const O) (SSet.const F) : K ⟶ _)
  rw [lift_fst_assoc, lift_snd_assoc] at h
  exact (congrArg (IsAction χ hχ _ _ _) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ crystalsToFibre hG (m + 1)) (lift_const_const_comp b O F)))).mp h

attribute [local instance] quasicategory_fibre

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hG : HopfAlgebra.IsReductive k H) (hGd : HopfAlgebra.IsReductive k Hd)
  (hη : IsClassifyingStack k Hd η) (hS : IsSatakeMap P Pd η S)
  {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
  {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}

omit [Algebra.FiniteType k Hd] in
include hG hGd hη in
/-- **Langlands functors and values of colours at a point.** -/
theorem exists_sheafClass_map_value (hc : HasLanglandsLaws η S coeff c) :
    ∃ (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ),
      ∀ {hG' : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))} {m : ℕ}
        {b : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) ⊗
          (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} m))},
        IsColourValue hS.1 hG' b → ∀ {x : point k ⟶ tuplesDeRham X (Labels.{u} m)}
        {s : (squareRootGerbe L).deRham ⟶
          ((squareRootGerbe L).prod (pointsStack X (Labels.{u} m))).deRham},
        s ≫ bundlePart X (squareRootGerbe L) (Labels.{u} m) = 𝟙 _ →
        s ≫ Tori.tuplePart (squareRootGerbe L) (Labels.{u} m) = toPoint _ ≫ x →
        ∀ {O : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌}
          {F F' : (halfTwisted L : SSet.{u + 1}) _⦋0⦌},
          sheafClass F'.1 = pullbackClass s (sheafClass (b.app _ (O, F)).1) →
          sheafClass (c.app _ F') = pullbackClass (atPoint _ x ≫ restrictToTuple X BG _)
            (sheafClass O) * sheafClass (c.app _ F) := by
  have : Algebra.Smooth k Hd := hGd.1
  obtain ⟨j, -, hj⟩ := exists_moduleSheaves (isEquivalence_fromTupleSheaves X BG)
  rw [← fromSheaves_eq] at hj
  obtain ⟨-, χ, hχ, i, hi, Φ, hΦ, hcc, -, hΦc, hF⟩ := exists_plainMap_of_hasLanglandsLaws hG hS
    (LanglandsSpectral.isPerfectArtinStack_localSystems hGd hη) hc hj
  refine ⟨χ, hχ, fun {hG' m b} hb {x s} hs hs' {O F F'} hF' => ?_⟩
  have hL := (leftFibrations_chains (X := X) hG).1
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ
  have hU := isUnitalAt_satakeFamily_of_actsAsProjection hχ hG' hL hA hS.1
    (fun n v hv => exists_equiv_unitColour_of_trivial hη n v hv)
    (actsAsProjection_satakeFamily_unitColour_of_isSatakeMap hG hS hχ hG' hL hA)
  have hR := isCoCartesianFibration_representationFamily X BG
  have hQ : IsCoCartesianFibration (plainProj (spectralFamily.proj X BG)) :=
    .of_isPullback (IsPullback.of_hasPullback _ _)
      (SpectralFibration.isCoCartesianFibration_spectralFamily X BG)
  have := hQ.1
  obtain ⟨J, -, hJ⟩ := exists_newColours_of_spreadSheaves (X := X) (W := BG) (m := m)
    (Fin.elim0 : Fin 0 → Fin (m + 1))
  -- the colour with the skyscraper sheaf at the point
  obtain ⟨d, hd, hd'⟩ := exists_pointClass X x
  obtain ⟨N, rfl⟩ := exists_sheafClass_eq d
  obtain ⟨O', hO'⟩ := exists_sheafClass_eq (pullbackClass (spreadProj X BG _) (sheafClass N) *
    sheafClass O)
  have hV := hb.sheafClass_skyscraper hS.2.1 hL hA hs hs' hd' hO' hF'
  obtain ⟨z, h₁, h₂⟩ := exists_common_value hJ hS.1 hS.2.1 hU hG' hL hA hi
    (hb.isAction_const O' F) hV
  have e (F : (halfTwisted L : SSet.{u + 1}) _⦋0⦌) :
      AreNaturallyEquivalentOver (plainProj (spectralFamily.proj X BG))
        (((SSet.const F : Δ[0] ⟶ _) ≫ i ≫ (fibre _ _).ι) ≫ Φ)
        (SSet.const (c.app _ F) ≫ j ≫ (fibre _ _).ι) := by
    have h := (hF.comp_left (SSet.const F : Δ[0] ⟶ _)).comp_fibre_ι
    have hf : InfinityCat.fibreMap Φ hΦ (nerveEquiv.symm (PlainOperator.moduleObject 0)) ≫
      (fibre _ _).ι = (fibre _ _).ι ≫ Φ := Subcomplex.lift_ι _ _
    simpa only [Category.assoc, hf, ← SSet.const_comp] using h
  refine eq_pullbackClass_mul_of_section (f := forgetTuple X BG (Labels.{u} m))
    (π := spreadProj X BG (Labels.{u} m)) (Prestack.prod.lift_fst _ _)
    ((congrArg (_ ≫ ·) (restrictToTuple_comp_spreadProj X BG _)).trans
      (Prestack.prod.lift_snd _ _)) hd ?_
  have h₃ := (congrArg (ActsWithValues _ _ _ · _ _) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ J ≫ (fibre _ _).ι) (SSet.const_comp N _)))).mp h₂
  have key := pullbackClass_mul_eq_of_actsWithValues hJ hj (h₁.comp_over hR hΦ hcc hΦc)
    (h₃.comp_over hR hΦ hcc hΦc) (e F) (e F')
  rwa [hO', ← pullbackClass_sheafClass] at key

end SatakeTheory.CoarseFunctor

end
