import Canon.Lemmas.MainEquivalence.TStructure.Proofs.Charts
import Canon.Lemmas.MainEquivalence.TStructure.RaisedDegrees
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.RepresentationBound

/-!
# The values of representations at compact crystals

The values of all representations of the dual group at a point, at a compact half-twisted crystal on
bundles, have one bound from below on each smooth chart.

## Main definitions and results

* `SatakeTheory.MainEquivalence.satakeAt`: the functors of the representations at a point.
* `SatakeTheory.MainEquivalence.chartValues`: cohomology on smooth charts.
* `SatakeTheory.MainEquivalence.boundedValues_of_compact`: the bound.
-/

noncomputable section

universe w' v' u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits ClassicalLanglands SSet InfinityCat
  LanglandsStatement LanglandsSpectral LanglandsTheory DerivedGeometry SatakeTheory.CoarseFunctor
  SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel SatakeTheory.Tori MonoidalCategory
open LanglandsTheory.RanTuples (Labels)
open DerivedGeometry.ClassicalPrestack (deRhamMap elementsProj pointSpec prodLift)
open DerivedGeometry.Prestack (pullbackClass sheafClass sheafPullback QCoh isStableCategory_qcoh
  underlyingPullback)
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums prop_of_factorsFiniteSums)
open SatakeTheory.CoarseFunctor.Frame (pointRestriction)
open SatakeTheory.CoarseFunctor.Joint (chartRestriction moduleCrystal)

/-- A complex has no homology in degree zero if it receives no nonzero maps from the free module. -/
theorem DerivedCategory.isZero_homology_of_free {R : Type u} [Ring R]
    [HasDerivedCategory.{w'} (ModuleCat.{u} R)] {K : DerivedCategory (ModuleCat.{u} R)}
    (h : ∀ f : (singleFunctor _ 0).obj (ModuleCat.of R R) ⟶ K, f = 0) :
    IsZero ((homologyFunctor (ModuleCat.{u} R) 0).obj K) := by
  refine ModuleCat.isZero_iff_subsingleton.2 (subsingleton_of_forall_eq 0 fun c => ?_)
  obtain ⟨g, hg, -⟩ := existsUnique_map_homologyFunctor (P := ModuleCat.of R R) (Y := K)
    (ModuleCat.ofHom (LinearMap.toSpanSingleton R _ c))
  rw [h g, Functor.map_zero, comp_zero] at hg
  exact ((LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hg) (1 : R)).trans (one_smul R c)).symm

namespace SatakeTheory.MainEquivalence

/-- The objects at which the values of some functors are bounded are stable under retracts. -/
instance isStableUnderRetracts_boundedValues {C : Type*} [Category* C] [Preadditive C]
    [HasShift C ℤ] {J ι : Type*} (V : J → C ⥤ C) (H : ι → C ⥤ AddCommGrpCat.{v'}) :
    (boundedValues V H).IsStableUnderRetracts where
  of_retract r h w := by
    obtain ⟨a, ha⟩ := h w
    exact ⟨a, fun j m hm => .of_mono (r.map (V j ⋙ shiftFunctor C m ⋙ H w)).i (ha j m hm)⟩

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- **Crystals with values of bounded homology at a chart** have bounded cohomology there. -/
theorem exists_forall_chartsVanish_isZero {X : ClassicalPrestack k} (w : Chart X) (c : ℤ) :
    ∃ b : ℤ, ∀ N : StableHomotopy (isStableCategory_qcoh X.deRham),
      (∀ n, c < n → ChartsVanish (X := pointSpec w.1)
        ((pointRestriction X w.1).app _ N.as.as) n) →
          ∀ m < b, IsZero ((chartHomology w).obj (N⟦m⟧)) := by
  have := w.2.1
  have h : Smooth (pointSpec w.1).hom := (HasRingHomProperty.Spec_iff (P := @Smooth)).2
    ((RingHom.smooth_algebraMap (R := k) (S := X.p.obj w.1)).2 inferInstance)
  let V : (smoothSeparatedFiniteType k).FullSubcategory := ⟨pointSpec w.1, h,
    inferInstanceAs (IsSeparated (Spec.map _)), inferInstanceAs (QuasiCompact (Spec.map _))⟩
  let hQ := isStableCategory_qcoh X.deRham
  let hV := isStableCategory_qcoh (schemeDeRham (pointSpec w.1))
  let E : _ ⥤ StableHomotopy hV := moduleCrystal k (X.p.obj w.1)
  let R : StableHomotopy hQ ⥤ StableHomotopy hV := chartRestriction w.1
  obtain ⟨_, -⟩ : ∃ _ : R.CommShift ℤ, R.IsTriangulated :=
    StableHomotopy.exists_isTriangulated_map.{u, u + 1}
      (Prestack.preservesSmallColimits_underlyingPullback_field _)
  have : HasCoproducts.{u} (StableHomotopy hV) :=
    FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (Prestack.isCocomplete_qcoh _)
  have : E.IsEquivalence := Joint.isEquivalence_moduleCrystal k _
  have : E.asEquivalence.inverse.Additive := Functor.additive_of_preserves_binary_products _
  let P := DerivedCategory.freeObject (differentialOperators k (X.p.obj w.1))
  obtain ⟨b, hb⟩ := exists_forall_chartsVanish_hom_eq_zero (X := V) (M := E.obj P)
    (Triangulated.factorsFiniteSums_obj E.asEquivalence.toAdjunction
      DerivedCategory.factorsFiniteSums_free) c
  refine ⟨-b, fun N hN m hm => (isZero_chartHomology_iff w.1 w.2.2 _).2
    (DerivedCategory.isZero_homology_of_free fun f => ?_)⟩
  let adj := E.asEquivalence.toAdjunction
  have h₀ (g : E.obj P ⟶ R.obj (N⟦m⟧)) : g = 0 := by
    let i := (shiftFunctor _ (-m)).mapIso ((R.commShiftIso m).app N) ≪≫ shiftShiftNeg (R.obj N) m
    exact (shiftFunctor _ (-m)).map_injective ((cancel_mono i.hom).1
      ((hb (R.obj N) hN (-m) (by lia) _).trans (hb (R.obj N) hN (-m) (by lia) _).symm))
  exact (adj.homEquiv P (R.obj (N⟦m⟧))).symm.injective ((h₀ _).trans (h₀ _).symm)

variable {H : Type u} [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

section Kernel

variable {L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k))))}

variable (L) in
/-- The cohomology of half-twisted crystals on the smooth charts. -/
abbrev chartValues (w : Chart (squareRootGerbe L)) :
    StableHomotopy (isStableCategory_halfTwisted L) ⥤ AddCommGrpCat.{u} :=
  ofHalfTwisted L ⋙ chartHomology w

variable {W Y : ClassicalPrestack k} (hY : HasIsomorphismAlgebras Y)
  {F G : W.toBasedCategory ⥤ᵇ (squareRootGerbe L).toBasedCategory}
  (hZ : ∀ s t : (squareRootGerbe L).obj, Algebra.FiniteType k ((squareRootGerbe L).p.obj s) →
    Algebra.FiniteType k ((squareRootGerbe L).p.obj t) → Nonempty (AffineStages (sliceTotal
      ((elementsProj W (F.toFunctor ⋙ coyoneda.obj (op s))).comp G) t)))
  {D : ObjectProperty (squareRootGerbe L).obj}
  (hD : ∀ {s s' : (squareRootGerbe L).obj}, (s ⟶ s') → D s → D s')
  (hcov : ∀ s : (squareRootGerbe L).obj, ∃ (s' : (squareRootGerbe L).obj) (m : s ⟶ s'),
    ((squareRootGerbe L).p.map m).hom.toRingHom.Smooth ∧
      Function.Surjective (PrimeSpectrum.comap ((squareRootGerbe L).p.map m).hom.toRingHom) ∧
        D s')
  {J : Type*} {K : J → (QCoh W.deRham : SSet.{u + 1}) _⦋0⦌}
  {S : J → (QCoh Y.deRham : SSet.{u + 1}) _⦋0⦌} {a : ℤ} (hS : ∀ v, HasChartBound Y a (S v))
  (hT : ∀ s, D s → ∃ T : (sliceTotal F s).toBasedCategory ⥤ᵇ Y.toBasedCategory,
    IsPointEquivalence (prodLift (sliceMap F s) T) ∧
      ∀ v, pullbackClass (deRhamMap (elementsProj W _)) (sheafClass (K v)) =
        pullbackClass (deRhamMap T) (sheafClass (S v)))

include hG hY hZ hD hcov hS hT in
/-- **The values of kernels with one bound** at a compact half-twisted crystal are bounded. -/
theorem boundedValues_of_kernels (hL : IsDetLine L)
    {Φ : J → ((halfTwisted L : SSet.{u + 1}) ⟶ (halfTwisted L : SSet.{u + 1}))}
    (hΦ : ∀ v, SSet.PreservesSmallColimits.{u} (Φ v))
    (hη : ∀ v (A : (halfTwisted L : SSet.{u + 1}) _⦋0⦌), ∃ P,
      ∃ η : hoObj P ⟶ (sheafPullback (deRhamMap G)).obj (hoObj ((Φ v).app _ A).1),
        (sheafPullback (deRhamMap G)).IsUniversalArrowTo η ∧
          sheafClass P = sheafClass (K v) * pullbackClass (deRhamMap F) (sheafClass A.1))
    {B : StableHomotopy (isStableCategory_halfTwisted L)} (hB : factorsFiniteSums.{u} _ B) :
    boundedValues (fun v => StableHomotopy.map (isStableCategory_halfTwisted L)
      (isStableCategory_halfTwisted L) (Φ v)) (chartValues L) B := by
  have := quasicategory_dgAlgebra k
  obtain ⟨_, hp⟩ := exists_isPresentable_halfTwisted L
    (isPresentablySymmetricMonoidal_qcoh_gerbeBun hG X L).1
  have : LocallySmall.{u} (StableHomotopy (isStableCategory_halfTwisted L)) :=
    locallySmall_hoFunctor hp.2.1
  have : HasCoproducts.{u} (StableHomotopy (isStableCategory_halfTwisted L)) :=
    FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (isCocomplete_halfTwisted L)
  choose c hc using fun v => StableHomotopy.exists_isTriangulated_map.{u, u + 1}
    (hC := isStableCategory_halfTwisted L) (hD := isStableCategory_halfTwisted L) (hΦ v)
  obtain ⟨ι, w, M, E, hw, hlift, hM, hE, hcomp, hdet⟩ := exists_halfTwisted_generators hG L hL
  refine prop_of_factorsFiniteSums E (boundedValues _ _) hcomp (fun j t => ?_) hdet hB
  obtain ⟨B', e', he', ⟨r'⟩⟩ := hE j
  have := hw j
  have := t.2.1
  obtain ⟨c, hc⟩ := exists_forall_chartsVanish_kernels hG hY hZ hD hcov hS hT (hM j) he' r' t.2.2
  obtain ⟨b, hb⟩ := exists_forall_chartsVanish_isZero t c
  refine ⟨b, fun v m hm => ?_⟩
  let N := (StableHomotopy.map (isStableCategory_halfTwisted L)
    (isStableCategory_halfTwisted L) (Φ v)).obj (E j)
  exact (hb ((ofHalfTwisted L).obj N) (hc _ ⟨v, hη v (E j).as.as⟩) m hm).of_iso
    ((chartHomology t).mapIso (((ofHalfTwisted L).commShiftIso m).app N))

end Kernel

variable {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L}
  {hχ : IsDetRatio χ} {hG' : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}

include hG in
/-- **The values of colours with one bound at a point** at a compact half-twisted crystal are
bounded. -/
theorem boundedValues_of_colours (hL : IsDetLine L) {s : ℕ} {e : Fin 1 → Fin s}
    {x : ULift.{u} (Fin (mapOperation (colourAction.{u + 1} 0 e)).tgt.size) →
      (testScheme (CommAlgCat.of k k) ⟶ X)}
    [IsAffine (graphsComplement fun i => x ⟨actionLabels.{u} e i⟩).left] {J : Type*}
    {v : J → (partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (colourChain.{u} 0) ⟶ moduleFamily k)}
    (hv : ∀ j, IsCorrespondenceSection
      (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X)
      (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
      (colourChain.{u} 0) (v j)) {a : ℤ}
    (hS : ∀ j, HasChartBound (grassmannianGerbeAt (x ⟨e 0⟩)) a
      (fibreRestriction ⟨_, v j, hv j⟩ rfl (x ⟨e 0⟩)))
    {Φ : J → ((halfTwisted L : SSet.{u + 1}) ⟶ (halfTwisted L : SSet.{u + 1}))}
    (hΦ : ∀ j, SSet.PreservesSmallColimits.{u} (Φ j))
    (hη : ∀ j (A : (halfTwisted L : SSet.{u + 1}) _⦋0⦌), ∃ P, ∃ η : hoObj P ⟶
        (sheafPullback (deRhamMap (lastBundle L _ x))).obj (hoObj ((Φ j).app _ A).1),
      (sheafPullback (deRhamMap (lastBundle L _ x))).IsUniversalArrowTo η ∧
        sheafClass P = pullbackClass (deRhamMap (elementsProj _ _))
            (sheafClass (chainSheaf hG' (hv j) (e := e))) *
          pullbackClass (deRhamMap (firstBundle L _ x)) (sheafClass A.1))
    {F : StableHomotopy (isStableCategory_halfTwisted L)} (hF : factorsFiniteSums.{u} _ F) :
    boundedValues (fun j => StableHomotopy.map (isStableCategory_halfTwisted L)
      (isStableCategory_halfTwisted L) (Φ j)) (chartValues L) F := by
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  exact boundedValues_of_kernels hG (hasIsomorphismAlgebras_grassmannianFibre hG _)
    (fun s t hs ht => nonempty_affineStages_doubleSlice (isStep_colourAction e) x s t)
    (D := fun s => Nonempty (DiscSection (x ⟨e 0⟩) ((squareRootGerbeProj L).obj s)))
    (fun m ⟨σ⟩ => ⟨σ.map ((squareRootGerbeProj L).map m)⟩)
    (DiscSection.exists_root_of_smooth (x ⟨e 0⟩) L)
    (K := fun j => (underlyingPullback (deRhamMap (elementsProj _ _))).app _
      (chainSheaf hG' (hv j) (e := e))) hS
    (fun s ⟨σ⟩ => ⟨_, isPointEquivalence_slice hG' σ hG (leftFibrations_chains hG).1,
      fun j => pullbackClass_chainSheaf_at hG σ _ (hv j)⟩) hL hΦ
    (fun j A => by
      obtain ⟨P, η, hη, hP⟩ := hη j A
      refine ⟨P, η, hη, hP.trans ?_⟩
      rw [← Prestack.pullbackClass_sheafClass]) hF

variable {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)} {BG : Prestack k}

/-- **The functors of the representations** of the dual group at a point of the curve. -/
abbrev satakeAt (η : classifyingPoints k Hd ⟶ BG.obj)
    (b : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
      (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0)))
    (x : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X)) (O : RepresentationSheaf X η) :
    StableHomotopy (isStableCategory_halfTwisted L) ⥤
      StableHomotopy (isStableCategory_halfTwisted L) :=
  StableHomotopy.map _ _ (actionAtPoint b x O.1)

variable {η : classifyingPoints k Hd ⟶ BG.obj}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : IsSatakeMap P Pd η S}
  {b : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
    (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0))}

include hG in
/-- **The values of all representations at a point** at a compact half-twisted crystal have one
bound from below on each smooth chart. -/
theorem boundedValues_of_compact (hL : IsDetLine L) (hb : IsColourValue hS.1 hG' b)
    (x : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X))
    {F : StableHomotopy (isStableCategory_halfTwisted L)} (hF : factorsFiniteSums.{u} _ F) :
    boundedValues (satakeAt η b x) (chartValues L) F := by
  have : AlgebraicGeometry.IsIntegral X.left := CurveBridge.isIntegral X.hom
  have hx (x : ULift.{u} (Fin pointOperation.{u}.tgt.size) → (testScheme (.of k k) ⟶ X)) :
      IsAffine (graphsComplement fun i => x ⟨actionLabels.{u} (id : Fin (0 + 1) → _) i⟩).left :=
    have : Unique (ULift.{u} (Fin (0 + 1))) := inferInstanceAs (Unique (ULift.{u} (Fin 1)))
    isAffine_graphsComplement _
  have := hx x
  choose v hv h₀ using fun O : RepresentationSheaf X η =>
    exists_colourSection ((fibreMap S hS.1.choose _).app _ ((fromSpreadSheaves X BG 0).app _ O.1))
  refine boundedValues_of_colours hG (e := (id : Fin (0 + 1) → Fin (0 + 1))) (x := x) hL hv
    (a := 1) (fun O => ?_) (fun O => preservesSmallColimits_actionAtPoint x O.1 hG hb)
    (fun O A => exists_isUniversalArrowTo_actionAtPoint x O.1 hG hb (hv O) (h₀ O) A) hF
  obtain ⟨V, c, hc, hO⟩ := O.2
  have key : ∀ M : (localHeckeSheaves k H X) _⦋0⦌,
      (S ≫ (automorphicFamily k H X).ι).app _ ((fromSpreadSheaves X BG 0).app _ O.1).1 = M →
        ∀ hM, HasChartBound (grassmannianGerbeAt (x ⟨0⟩)) 1 (fibreRestriction M hM (x ⟨0⟩)) := by
    rintro _ rfl hM
    exact hasChartBound_of_isSatakeMap hS (isGivenByRepresentation_ofComodule hc hO) hM _
  exact key _ (h₀ O) rfl

end SatakeTheory.MainEquivalence

end
