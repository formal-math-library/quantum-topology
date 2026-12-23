import Canon.Lemmas.SatakeTheory.HeckeUnit.Proofs.CurveConnective
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.SliceValueBounds
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.UnitFieldValues
import Canon.Lemmas.LanglandsTheory.UnitSection.LocusDimension
import Canon.Lemmas.LanglandsTheory.UnitSection.Proofs.Determined
import Canon.Lemmas.LanglandsTheory.UnitSupport.Proofs.ConnectiveSupport

/-!
# The pullback along the unit section is connective

A crystal on the Grassmannian of one point that vanishes off the unit locus, and whose pullback
along the unit section has coconnective values, is perverse coconnective: the models in the unit
locus have dimension at most one.  A perverse half-twisted sheaf that vanishes off the unit locus
has no maps to these, and by untwisting and Kashiwara's theorem every crystal on the curve is such a
pullback: so its pullback is connective.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.

## Main results

* `SatakeTheory.HeckeUnit.mem_perverseCoconnective_of_unitSection`: the coconnective extensions;
* `SatakeTheory.HeckeUnit.isConnectiveAt_unitCrystal`: connectivity of the pullback.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement LanglandsTheory AlgebraicGeometry
open DerivedGeometry.ClassicalPrestack (classicalPointAt)

namespace SatakeTheory.HeckeUnit

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Flat (hopfGroup k H).hom]
  [LocallyOfFinitePresentation (hopfGroup k H).hom] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H)

/-- The pullback of a crystal on the Grassmannian to the curve along the unit section. -/
abbrev curveRestriction
    (N : (Prestack.QCoh (grassmannianGerbe k H X 0).deRham : SSet.{u + 1}) _⦋0⦌) :
    (Prestack.QCoh (CrystalPoint.schemePrestack X).deRham : SSet.{u + 1}) _⦋0⦌ :=
  (underlyingPullback (ClassicalPrestack.deRhamMap
    (CrystalPoint.constantTuple X (ULift.{u} (Fin 1))))).app _
    ((underlyingPullback (ClassicalPrestack.deRhamMap (k := k)
      (UnitSection.unitSection hH (n := 0)))).app _ N)

omit [IsAlgClosed k] in
/-- A map of prestacks into a locus takes crystal points there. -/
theorem pt_mapPoints_mem {Y Z : ClassicalPrestack k} {Φ : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory}
    {S : Set Z.obj} (h : ∀ y, Φ.obj y ∈ S) (y : CrystalPoint Y) :
    ((CrystalPoint.mapPoints Φ).obj y).pt ∈ S :=
  h y.pt

omit [IsAlgClosed k] in
/-- The pullback of a crystal is connective where the crystal is connective at the image. -/
theorem isConnectiveAt_pullback_iff {Y Z : ClassicalPrestack k}
    {Φ : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory} {F : (Prestack.QCoh Z.deRham : SSet.{u + 1}) _⦋0⦌}
    {y : CrystalPoint Y} : CrystalPoint.IsConnectiveAt
      ((underlyingPullback (ClassicalPrestack.deRhamMap Φ)).app _ F) y ↔
        CrystalPoint.IsConnectiveAt F ((CrystalPoint.mapPoints Φ).obj y) := by
  unfold CrystalPoint.IsConnectiveAt
  rw [CrystalPoint.valueTuple_pullback_deRhamMap]

/-- **Crystals on the Grassmannian that vanish off the unit locus and have coconnective values
along the unit section are perverse coconnective.** -/
theorem mem_perverseCoconnective_of_unitSection
    (N : (Prestack.QCoh (grassmannianGerbe k H X 0).deRham : SSet.{u + 1}) _⦋0⦌)
    (hoff : ∀ y, classicalPointAt y ∈ Kashiwara.avoiding _ (UnitLocus.unitLocus k H X 0) →
      ∀ (d : ℤ) a, ((valueTuple _ N y).obj a).toDGModule.HomologyVanishes d)
    (hC : HasCoconnectiveValues (curveRestriction hH N)) :
    N ∈ perverseCoconnective (grassmannianGerbe k H X 0) := by
  let W := grassmannianGerbe k H X 0
  have hcut := UnitLocus.cutOut_unitLocus k H X 0
  have := IsSmoothProjectiveCurve.connectedSpace (f := X.hom)
  have := ClassicalLanglands.CurveBridge.isIntegral_of_connected X.hom
  intro d z hz n hn
  refine valueVanishes_of_models N 0 (fun a ha hft hfin e he R hR y hy φ hφ j hj => ?_) hz
    (by simp only [excludedDegrees, Set.mem_ofPred_eq] at hn; omega)
  let b := classicalPointAt y
  have hb : IsField (W.p.obj b) := isField_classicalPointAt hR hy
  rcases hcut.mem_or_mem_of_isField_obj hb with hbS | hbO
  swap
  · exact hoff y hbO j
  have haS : a ∈ UnitLocus.unitLocus k H X 0 := by
    let _ := hb.toField
    obtain ⟨t, ht⟩ := hcut a inferInstance
    refine (ht a (𝟙 a) inferInstance).1.2 fun x hx => ?_
    have h0 := (ht b φ inferInstance).1.1 hbS x hx
    have hx0 := hφ (h0.trans (map_zero (W.p.map φ).hom).symm)
    rw [hx0, map_zero]
  have he1 := UnitSection.ringKrullDim_le_one_of_mem_unitLocus hH haS hfin he
  have hsub : Subsingleton (FactorisationOperation.Label b.obj.point.chain.operation) := by
    rw [b.obj.operation_eq]
    exact inferInstanceAs (Subsingleton (Fin 1))
  obtain ⟨i⟩ : Nonempty (FactorisationOperation.Label b.obj.point.chain.operation) := by
    rw [b.obj.operation_eq]
    exact ⟨(0 : Fin 1)⟩
  have hA : IsField b.obj.point.chain.algebra := hb
  let _ : Field b.obj.point.chain.algebra := hA.toField
  let Ω := AlgebraicClosure b.obj.point.chain.algebra
  let L := CommAlgCat.of k Ω
  let P := (resolvedReduction k).obj L
  let ρ : L ≅ P :=
    (CommAlgCat.isoMk (((Ideal.quotientEquivAlgOfEq k (nilradical_eq_zero Ω)).trans
      (AlgEquiv.quotientBot k Ω)).symm) :
        _ ≅ (CommAlgCat.nilradicalReduction k).obj L) ≪≫ ((resolvedReductionIso k).app L).symm
  let g : b.obj.point.chain.algebra ⟶ P :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k b.obj.point.chain.algebra Ω) ≫ ρ.hom
  let q : testScheme P ⟶ X := testHom g ≫ b.obj.point.chain.points i
  let w : CrystalPoint (CrystalPoint.schemePrestack X) := ⟨L, ⟨P, q⟩, rfl⟩
  have hw : IsField w.alg := Field.toIsField Ω
  let Q := unitCrystalPoint (H := H) hH w
  have hQ : Q.pt ∈ UnitLocus.unitLocus k H X 0 :=
    pt_mapPoints_mem (UnitSection.unitSection_mem_unitLocus hH) _
  have : IsLocalRing Q.pt.obj.point.chain.algebra :=
    (CommAlgCat.algEquivOfIso ρ).toRingEquiv.isLocalRing
  have hsq : ∀ c : P, IsUnit c → IsSquare c := fun c _ => by
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_eq_mul_self
      ((CommAlgCat.algEquivOfIso ρ).symm c : Ω)
    exact ⟨CommAlgCat.algEquivOfIso ρ r, (CommAlgCat.algEquivOfIso ρ).symm.injective
      (by rw [map_mul, AlgEquiv.symm_apply_apply, hr])⟩
  obtain ⟨m, -⟩ := Grassmannian.exists_hom_of_isTrivialModification hH (A := b.obj)
    (B := Q.pt.obj) hbS hQ hsq g
    fun _ => congrArg (fun l => testHom g ≫ b.obj.point.chain.points l) (Subsingleton.elim i _)
  refine (forall_homologyVanishes_iff_of_classicalHom N hR
    (CrystalPoint.isFieldAlgebra_resolvedObj Q hw) hy (CrystalPoint.algebra_dgPoint Q)
    ((ObjectProperty.homMk m : b ⟶ Q.pt) ≫ eqToHom (CrystalPoint.classicalPointAt_dgPoint Q).symm)
    j).2 ?_
  suffices h : ∀ a, ((valueTuple (CrystalPoint.schemePrestack X).deRham (curveRestriction hH N)
      (CrystalPoint.dgPoint w)).obj a).toDGModule.HomologyVanishes j by
    rwa [show valueTuple _ (curveRestriction hH N) (CrystalPoint.dgPoint w) =
      valueTuple _ N (CrystalPoint.dgPoint Q) from
        (CrystalPoint.valueTuple_pullback_deRhamMap _ _ w).trans
          (CrystalPoint.valueTuple_pullback_deRhamMap _ _ _)] at h
  by_cases hj0 : 0 < j
  · exact hC w hw j (.inl hj0)
  refine hC w hw j (.inr ⟨by omega, fun x hx => ?_⟩)
  have hat : RootedGrassmannianPoint.IsAt x b := fun l => by
    rw [Subsingleton.elim l i]
    have : Nontrivial P := (CommAlgCat.algEquivOfIso ρ).symm.toEquiv.nontrivial
    refine eq_of_testHom_comp_eq hb g (hx.trans ?_)
    refine Eq.trans ?_ ((congrArg (· ≫ x) (PuncturedDiscData.testHom_comp
      (CommAlgCat.ofHom (Algebra.ofId k b.obj.point.chain.algebra)) g)).trans
        (Category.assoc _ _ _))
    exact congrArg (fun f : CommAlgCat.of k k ⟶ P => testHom f ≫ x)
      (CommAlgCat.hom_ext (Subsingleton.elim _ _))
  have h0 := he.symm.trans (UnitSection.ringKrullDim_eq_zero_of_mem_unitLocus hH haS hfin
    (UnitSection.isAt_of_injective φ hφ hat))
  have : e = 0 := by exact_mod_cast h0
  omega

variable (M : (localHeckeSheaves k H X) _⦋0⦌)
  (hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0)))

omit [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  [ConnectedSpace (PrimeSpectrum H)] in
/-- A perverse sheaf on the Grassmannian has no maps to a perverse coconnective crystal. -/
theorem subsingleton_hom_of_isShiftedPerverse (hperv : IsShiftedPerverse M hM)
    {N : (Prestack.QCoh (grassmannianGerbe k H X 0).deRham : SSet.{u + 1}) _⦋0⦌}
    (hN : N ∈ perverseCoconnective (grassmannianGerbe k H X 0)) :
    Subsingleton (hoObj (grassmannianRestriction M hM) ⟶ hoObj N) := by
  obtain ⟨M₁, ⟨c, hs, ⟨e⟩⟩, hM₁, -⟩ := hperv
  have hC := isStableCategory_qcoh (grassmannianGerbe k H X 0).deRham
  have := hC.quasicategory
  let := suspensionHasShift hC
  obtain ⟨N', hN'⟩ := exists_isSuspension_to hC N
  have := hM₁ N hN N' hN'
  obtain ⟨e₁⟩ := nonempty_shift_iso_of_isSuspension (suspensionShiftIso hC) hs
  obtain ⟨e₂⟩ := nonempty_shift_iso_of_isSuspension (suspensionShiftIso hC) hN'
  refine ⟨fun f g => (cancel_epi (e₁ ≪≫ e).hom).1 ((cancel_mono e₂.inv).1 ?_)⟩
  obtain ⟨f', hf'⟩ := (shiftFunctor _ (1 : ℤ)).map_surjective
    (((e₁ ≪≫ e).hom ≫ f) ≫ e₂.inv)
  obtain ⟨g', hg'⟩ := (shiftFunctor _ (1 : ℤ)).map_surjective
    (((e₁ ≪≫ e).hom ≫ g) ≫ e₂.inv)
  rw [← hf', ← hg', Subsingleton.elim f' g']

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- Pullbacks along the constant tuple and the point of a tuple are inverse. -/
theorem hoPullback_constantTuple_comp_tuplePoint :
    hoPullback (CrystalPoint.constantTuple X (ULift.{u} (Fin 1))) ⋙
        hoPullback (CrystalPoint.tuplePoint X (ULift.{u} (Fin 1))) = 𝟭 _ ∧
      hoPullback (CrystalPoint.tuplePoint X (ULift.{u} (Fin 1))) ⋙
        hoPullback (CrystalPoint.constantTuple X (ULift.{u} (Fin 1))) = 𝟭 _ := by
  refine ⟨(hoPullback_comp _ _).trans (hoPullback_eq_id ?_),
    (hoPullback_comp _ _).trans (hoPullback_eq_id ?_)⟩
  · exact congrArg (fun α => (ClassicalPrestack.ofFunctorMap α).toFunctor)
      (CrystalPoint.tuplePointHom_comp_constantTupleHom X (ULift.{u} (Fin 1)))
  · exact congrArg (fun α => (ClassicalPrestack.ofFunctorMap α).toFunctor)
      (show CrystalPoint.constantTupleHom X (ULift.{u} (Fin 1)) ≫
        CrystalPoint.tuplePointHom X (ULift.{u} (Fin 1)) = 𝟙 _ from rfl)

/-- Let `K ∘ T` be an equivalence on a class of objects, and let `P` reach all objects and be
bijective on maps out of `r`.  Then every object is an image under all three, with no more maps from
the image of `r`. -/
theorem exists_preimage_of_isEquivalence {M A B E D : Type*} [Category* A] [Category* B]
    [Category* E] [Category* D] {o : M → A} {P : A ⥤ B} {T : B ⥤ E} {U : A ⥤ E} (hU : U = P ⋙ T)
    {K : E ⥤ D} (hK : K.IsEquivalence) {Q : ObjectProperty B} (hT : (Q.ι ⋙ T).IsEquivalence)
    (hQ : ∀ {b b' : B}, (b' ≅ b) → Q b → Q b') {S : M → Prop}
    (hS : ∀ b, ∃ n, S n ∧ Nonempty (P.obj (o n) ≅ b)) {r : M} (hr : Q (P.obj (o r)))
    (hb : ∀ n, Function.Surjective (P.map : (o r ⟶ n) → _)) {R : M → D}
    (hR : ∀ n, R n = K.obj (U.obj (o n))) (c : D) :
    ∃ n, S n ∧ Nonempty (R n ≅ c) ∧ (Subsingleton (o r ⟶ o n) → Subsingleton (R r ⟶ c)) := by
  subst hU
  obtain rfl : R = fun n => K.obj (T.obj (P.obj (o n))) := funext hR
  let b := ((Q.ι ⋙ T) ⋙ K).objPreimage c
  obtain ⟨n, hn, ⟨e⟩⟩ := hS b.obj
  let α : K.obj (T.obj (P.obj (o n))) ≅ c :=
    K.mapIso (T.mapIso e) ≪≫ ((Q.ι ⋙ T) ⋙ K).objObjPreimageIso c
  refine ⟨n, hn, ⟨α⟩, fun h => ⟨fun f g => ?_⟩⟩
  have key : ∀ f : K.obj (T.obj (P.obj (o r))) ⟶ c,
      ∃ f' : o r ⟶ o n, K.map (T.map (P.map f')) = f ≫ α.inv := fun f => by
    obtain ⟨f₁, hf₁⟩ := ((Q.ι ⋙ T) ⋙ K).map_surjective (X := ⟨P.obj (o r), hr⟩)
      (Y := ⟨P.obj (o n), hQ e b.property⟩) (f ≫ α.inv)
    obtain ⟨f', hf'⟩ := hb _ f₁.hom
    exact ⟨f', (congrArg (fun v => K.map (T.map v)) hf').trans hf₁⟩
  obtain ⟨f', hf⟩ := key f
  obtain ⟨g', hg⟩ := key g
  exact (cancel_mono α.inv).1 (hf.symm.trans
    ((congrArg (fun v => K.map (T.map (P.map v))) (Subsingleton.elim f' g')).trans hg))

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- A crystal with zero values over a set is acyclic at the dg points over it. -/
theorem homologyVanishes_of_mem_zeroCrystals {W : ClassicalPrestack k} {O : Set W.obj}
    {N : (Prestack.QCoh W.deRham : SSet.{u + 1}) _⦋0⦌} (hN : N ∈ Kashiwara.zeroCrystals W O)
    (y) (hy : classicalPointAt y ∈ O) (d : ℤ) :
    ∀ a, ((valueTuple W.deRham N y).obj a).toDGModule.HomologyVanishes d := by
  simp only [Kashiwara.zeroCrystals, Set.mem_ofPred_eq] at hN
  have hy' : y ∈ dgPointsIn (Kashiwara.deRhamSet W O) := hy
  exact homologyVanishes_of_mem_zeroSections hN hy' d


omit [IsAlgClosed k] in
/-- **Kashiwara's theorem along a composite**: let `G` cut out a locus, let `s` be an equivalence on
the crystals in `Q`, and let `K` be invertible.  Then every crystal `C` is the pullback of a crystal
`N` that vanishes off the locus; and if another such crystal `R`, with `G`-pullback in `Q`, has at
most one map to `N`, then its pullback has at most one map to `C`. -/
theorem exists_extension_of_cutOut {A B D W : ClassicalPrestack k} {S O : Set W.obj}
    (hcut : Kashiwara.CutOut W S O) {K : A.toBasedCategory ⥤ᵇ B.toBasedCategory}
    {K' : B.toBasedCategory ⥤ᵇ A.toBasedCategory} (hK : hoPullback K ⋙ hoPullback K' = 𝟭 _)
    (hK' : hoPullback K' ⋙ hoPullback K = 𝟭 _) {G : D.toBasedCategory ⥤ᵇ W.toBasedCategory}
    (hS : ∀ z, IsReduced (D.p.obj z) → G.obj z ∈ S)
    (hff : ∀ z z' : D.obj, IsReduced (D.p.obj z') →
      Function.Bijective (G.map : (z ⟶ z') → (G.obj z ⟶ G.obj z')))
    (hcov : ∀ b ∈ S, IsReduced (W.p.obj b) → ∃ z, Nonempty (G.obj z ⟶ b))
    {s : B.toBasedCategory ⥤ᵇ D.toBasedCategory} {σ : B.toBasedCategory ⥤ᵇ W.toBasedCategory}
    (hσ : (s.comp G).toFunctor = σ.toFunctor)
    {Q : ObjectProperty (hoFunctor.obj (Prestack.QCoh D.deRham : SSet.{u + 1}))}
    (hs : (Q.ι ⋙ hoPullback s).IsEquivalence) (hQ : ∀ {b b'}, (b' ≅ b) → Q b → Q b')
    {R : (Prestack.QCoh W.deRham : SSet.{u + 1}) _⦋0⦌}
    (hR : Q (hoObj ((ClassicalPrestack.dmodPullback G).app _ R)))
    (hoff : ∀ y, classicalPointAt y ∈ O → ∀ (d : ℤ) a,
      ((valueTuple _ R y).obj a).toDGModule.HomologyVanishes d)
    (C : (Prestack.QCoh A.deRham : SSet.{u + 1}) _⦋0⦌) :
    ∃ N : (Prestack.QCoh W.deRham : SSet.{u + 1}) _⦋0⦌,
      (∀ y, classicalPointAt y ∈ O → ∀ (d : ℤ) a,
        ((valueTuple _ N y).obj a).toDGModule.HomologyVanishes d) ∧
      Nonempty (hoObj ((underlyingPullback (ClassicalPrestack.deRhamMap K)).app _
        ((underlyingPullback (ClassicalPrestack.deRhamMap σ)).app _ N)) ≅ hoObj C) ∧
      (Subsingleton (hoObj R ⟶ hoObj N) →
        Subsingleton (hoObj ((underlyingPullback (ClassicalPrestack.deRhamMap K)).app _
          ((underlyingPullback (ClassicalPrestack.deRhamMap σ)).app _ R)) ⟶ hoObj C)) := by
  have := (isStableCategory_qcoh W.deRham).quasicategory
  have := (isStableCategory_qcoh D.deRham).quasicategory
  have hσ' : hoPullback σ = hoPullback G ⋙ hoPullback s :=
    (congrArg (fun f => (hoFunctor.map (Prestack.underlyingPullback f)).toFunctor)
      (deRhamMap_eq_of_toFunctor_eq hσ.symm)).trans (hoPullback_comp _ _).symm
  have hK₀ : (hoPullback K).IsEquivalence := (CategoryTheory.Equivalence.mk (hoPullback K)
    (hoPullback K') (eqToIso hK.symm) (eqToIso hK')).isEquivalence_functor
  obtain ⟨L, hL, hLff, himg⟩ := hcut.exists_isLeftAdjoint_dmodPullback G hS hff hcov
  obtain ⟨N, hN, hβ⟩ := exists_preimage_of_isEquivalence (o := hoObj) hσ' hK₀ hs hQ
    (fun b => hL.exists_app_iso hLff b.as.as) (r := R) hR
    (fun n => (hL.bijective_map_of_mem_essentialImage hLff
      ((himg R).2 (Kashiwara.mem_zeroCrystals_of_forall_homologyVanishes R hoff)) n).2)
    (R := fun V => hoObj ((underlyingPullback (ClassicalPrestack.deRhamMap K)).app _
      ((underlyingPullback (ClassicalPrestack.deRhamMap σ)).app _ V))) (fun _ => rfl) (hoObj C)
  exact ⟨N, homologyVanishes_of_mem_zeroCrystals ((himg _).1 hN), hβ⟩

include hH in
/-- **Untwisting and Kashiwara's theorem along the unit section**: every crystal on the curve is
the pullback of one on the Grassmannian that vanishes off the unit locus, with no more maps from a
half-twisted sheaf that vanishes there. -/
theorem exists_extension_of_curve (htw : IsHalfTwisted M)
    (hoff : ∀ y, classicalPointAt y ∈ Kashiwara.avoiding _ (UnitLocus.unitLocus k H X 0) →
      ∀ (d : ℤ) a, ((valueTuple _ (grassmannianRestriction M hM) y).obj a
        ).toDGModule.HomologyVanishes d)
    (C : (Prestack.QCoh (CrystalPoint.schemePrestack X).deRham : SSet.{u + 1}) _⦋0⦌) :
    ∃ N : (Prestack.QCoh (grassmannianGerbe k H X 0).deRham : SSet.{u + 1}) _⦋0⦌,
      (∀ y, classicalPointAt y ∈ Kashiwara.avoiding _ (UnitLocus.unitLocus k H X 0) →
        ∀ (d : ℤ) a, ((valueTuple _ N y).obj a).toDGModule.HomologyVanishes d) ∧
      Nonempty (hoObj (curveRestriction hH N) ≅ hoObj C) ∧
      (Subsingleton (hoObj (grassmannianRestriction M hM) ⟶ hoObj N) →
        Subsingleton (hoObj (curveRestriction hH (grassmannianRestriction M hM)) ⟶ hoObj C)) := by
  have h := hoPullback_constantTuple_comp_tuplePoint (X := X)
  exact exists_extension_of_cutOut (k := k) (UnitLocus.cutOut_unitLocus k H X 0) h.1 h.2
    (fun P _ => UnitSection.gerbeToGrassmannian_mem_unitLocus hH P)
    (fun P P' _ => UnitSection.bijective_map_gerbeToGrassmannian hH P P')
    (fun b hb _ =>
      let ⟨P, ⟨f⟩⟩ := UnitSection.exists_gerbePoint_hom hH b.obj hb
      ⟨P, ⟨ObjectProperty.homMk f⟩⟩)
    (UnitSection.sqrtSection_comp_gerbeToGrassmannian hH)
    (UnitSection.isEquivalence_ι_comp_sqrtSection _)
    (fun e h => h.imp fun F hF => ⟨hF.1, hF.2.map (· ≪≫ e.symm)⟩)
    ⟨_, UnitSection.mem_halfTwisted_gerbeToGrassmannian hH M hM htw, ⟨Iso.refl _⟩⟩ hoff C

include hH in
/-- **The pullback along the unit section of a perverse half-twisted sheaf that vanishes off the
unit locus is connective at points of the curve.** -/
theorem isConnectiveAt_unitCrystal (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hperv : IsShiftedPerverse M hM) (htw : IsHalfTwisted M)
    (hoff : ∀ y, classicalPointAt y ∈ Kashiwara.avoiding _ (UnitLocus.unitLocus k H X 0) →
      ∀ (d : ℤ) a, ((valueTuple _ (grassmannianRestriction M hM) y).obj a
        ).toDGModule.HomologyVanishes d)
    (c : ReductionPoint X) :
    CrystalPoint.IsConnectiveAt (unitCrystal hH M hM)
      ((CrystalPoint.mapPoints (CrystalPoint.constantTuple X (ULift.{u} (Fin 1)))).obj
        ((CrystalPoint.ofReductionPoint X).obj c)) := by
  have := IsSmoothProjectiveCurve.connectedSpace (f := X.hom)
  have := ClassicalLanglands.CurveBridge.isIntegral_of_connected X.hom
  have hconn := isConnectiveAt_of_leftOrthogonal hT
    (F := curveRestriction hH (grassmannianRestriction M hM)) (fun C hC => by
      obtain ⟨N, hNoff, ⟨β⟩, hsub⟩ := exists_extension_of_curve hH M hM htw hoff C
      exact hsub (subsingleton_hom_of_isShiftedPerverse M hM hperv
        (mem_perverseCoconnective_of_unitSection hH N hNoff (hC.of_iso β)))) c
  have h₁ := (isConnectiveAt_pullback_iff (k := k)).1 hconn
  have h₂ := (isConnectiveAt_pullback_iff (k := k)).1 h₁
  exact isConnectiveAt_pullback_iff.2 h₂

end SatakeTheory.HeckeUnit

end
