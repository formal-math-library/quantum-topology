/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSpectral.LS.Proofs.ParabolicClause
import Canon.Lemmas.LanglandsSpectral.RK1.Component.Proofs.SliceValues
import Canon.Lemmas.SatakeTheory.MainEquivalence.DirectImages.Proofs.CompositeImages
import Canon.Lemmas.SatakeTheory.MainEquivalence.DirectImages.Proofs.TensorPull
import Canon.Lemmas.SatakeTheory.MainEquivalence.FiniteFamilies.Proofs.ChartDuals
import Canon.Lemmas.SatakeTheory.MainEquivalence.Finiteness.Proofs.BoundedBelow
import Canon.Lemmas.SatakeTheory.MainEquivalence.Finiteness.Proofs.CoherentValues
import Canon.Lemmas.SatakeTheory.MainEquivalence.Finiteness.Proofs.NoetherianSheaves
import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.LocalSystemsGenerators
import Canon.Lemmas.SatakeTheory.MainEquivalence.Resolutions.Proofs.SupportedSheaves
import Canon.Lemmas.SatakeTheory.MainEquivalence.Resolutions.Proofs.ZeroLocusResolutions

/-!
# Coherent sheaves and bounded sheaves

Coherent sheaves on a quasi-smooth stack with smooth generators are compact for bounded sheaves.
Let `i` be a closed map to a smooth perfect stack.  The direct image of a coherent sheaf along `i`
has a dual, so its products with bounded sheaves are bounded, and then so are the products of the
coherent sheaf with pullbacks of bounded sheaves.  This applies to the sums of the direct images of
the functions on ordinary affines, and to the stack of local systems for a reductive group.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 10.

## Main results

* `SatakeTheory.MainEquivalence.boundedSheaves_sigma_directImage`
* `SatakeTheory.MainEquivalence.boundedSheaves_tensor_pullback`
* `SatakeTheory.MainEquivalence.factorsSumsIn_of_isCoherent`
* `SatakeTheory.MainEquivalence.boundedSheaves_of_isCoherent`
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated Simplicial Opposite SSet
  MonoidalCategory InfinityCat DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
  LanglandsSpectral.RankOne CategoryTheory.Triangulated.CompactThick AlgebraicGeometry
  LanglandsStatement

noncomputable section

namespace SatakeTheory.MainEquivalence

open CoarseFunctor

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours commShiftPullback commShiftToColours
  hasCoproductsColours

section

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {S Y : Prestack k}

/-- Maps from the positive shifts of the unit of an ordinary affine to sums of copies of it. -/
theorem unit_shift_hom_sigma_unit_eq_zero {x : DiscretePoint S.proj} (hx : IsStronglyInitial x.pt)
    {J : Type u} {n : ℤ} (hn : 0 < n)
    (f : (𝟙_ (ColoursQCoh hm S))⟦n⟧ ⟶ ∐ fun _ : J => 𝟙_ (ColoursQCoh hm S)) : f = 0 := by
  obtain ⟨c, hc, -⟩ := Tori.exists_dgPoint_of_isStronglyInitial hx x.over
  let E := toColours hm S
  obtain ⟨u⟩ := nonempty_toColours_unitObject_iso hm S
  have := subsingleton_shift_unitObject hx hn.ne'
  have h : Subsingleton ((𝟙_ (ColoursQCoh hm S))⟦n⟧ ⟶ 𝟙_ (ColoursQCoh hm S)) :=
    ((Functor.FullyFaithful.ofFullyFaithful E).homEquiv.trans
      (((E.commShiftIso n).app _ ≪≫ (shiftFunctor _ n).mapIso u).homCongr u)).symm.subsingleton
  obtain ⟨s, hs⟩ := (factorsFiniteSums.{u} _).le_shift n _ (factorsFiniteSums_unit (hm := hm) hc)
    _ f
  rw [← hs, sigmaRestrict, Preadditive.comp_sum]
  exact Finset.sum_eq_zero fun j _ => by rw [← Category.assoc, h.elim (f ≫ _) 0, zero_comp]

/-- **Direct images of functions on ordinary affines** are bounded, with one bound for all their
sums. -/
theorem boundedSheaves_sigma_directImage (hY : IsArtinStack Y) (z : DiscretePoint Y.proj)
    (D : DirectImage (pointSlice.toBase Y z.pt)) (J : Type u) :
    boundedSheaves hm Y (∐ fun _ : J => (toColours hm Y).obj D.sheaf) := by
  have hT := isEquivalence_toAnimated k
  have := animatedAlgebras.quasicategory k
  have := pointSlice.quasicategory_base Y
  let v := pointSlice.toBase Y z.pt
  let L := pullbackColourMap hm v
  have hv : leftFibrations (Hom.points v) := pointSlice.leftFibrations_points Y z.pt
  have hva : IsAffineMorphism (Hom.points v) := isAffineMorphism_forget_points hT hY.2.1 z.pt
  obtain ⟨T, adj, -⟩ := exists_affineProjection hm v hv hva
  have := preservesCoproducts_affinePushforward hv hva adj J
  let x : DiscretePoint (pointSlice Y z.pt).proj := DiscretePoint.identity z
  have hx : IsStronglyInitial x.pt := HomInitial.isStronglyInitial_identity z.pt
  obtain ⟨c, hc, -⟩ := Tori.exists_dgPoint_of_isStronglyInitial hx x.over
  obtain ⟨u⟩ := nonempty_toColours_unitObject_iso hm (pointSlice Y z.pt)
  let e : (toColours hm Y).obj D.sheaf ≅ T.obj (𝟙_ _) :=
    (toColours hm Y).mapIso (D.iso (DirectImage.ofAdjunction (hoPullAdjunction adj))) ≪≫
      (toColours hm Y).asEquivalence.counitIso.app _ ≪≫ T.mapIso u
  let i : ∐ (fun _ : J => (toColours hm Y).obj D.sheaf) ≅ T.obj (∐ fun _ : J => 𝟙_ _) :=
    Sigma.mapIso (fun _ => e) ≪≫ asIso (sigmaComparison T fun _ : J => 𝟙_ _)
  refine (boundedSheaves hm Y).prop_of_iso i.symm ⟨0, fun n hn F hF f =>
    (adj.homEquiv _ _).symm.injective ?_⟩
  have key (g : L.obj (((hoToColours hm Y).obj (hoObj F))⟦n⟧) ⟶ ∐ fun _ : J => 𝟙_ _) : g = 0 :=
    hom_eq_zero_of_unit_shift hc (l := n)
      (fun m hm f => (cancel_mono ((L.commShiftIso n).hom.app _)).1
        ((eq_zero_of_shift ((forall_unit_shift_hom_pullback_eq_zero_iff hc _).2 fun a =>
          hF _ a _ (by lia)) _).trans zero_comp.symm))
      (fun m hm => unit_shift_hom_sigma_unit_eq_zero hx (by lia)) g
  exact (key _).trans (key _).symm

/-- **Products of coherent sheaves with pullbacks of bounded sheaves** along a closed map to a
smooth perfect stack are bounded. -/
theorem boundedSheaves_tensor_pullback (hS : IsArtinStack S) (hY : IsPerfectArtinStack Y)
    (hYs : IsSmoothStack Y) {i : S ⟶ Y} (hi : IsAffineMorphismWith Y.proj
      {e | Function.Surjective (animatedAlgebras.piZeroMap e)} (Hom.points i))
    {M : (QCoh S : SSet.{u + 1}) _⦋0⦌} (hM : ∀ (y : (smoothPoints S : SSet.{u + 1}) _⦋0⦌) (a),
      ((valueTuple S M y.1).obj a).toDGModule.IsCoherent) {N : ColoursQCoh hm Y}
    (hN : boundedSheaves hm Y N) :
    boundedSheaves hm S ((toColours hm S).obj (hoObj M) ⊗ (pullbackColourMap hm i).obj N) := by
  have := animatedAlgebras.quasicategory k
  let j := pathReplacement.incl i
  let a := pathReplacement.proj i
  let c : pathReplacement i ⟶ S := fibreProduct.snd (𝟙 Y) i
  have hj : InfinityCat.IsEquivalence (Hom.points j) := isEquivalence_points_incl i
  have hjc : j ≫ c = 𝟙 S := pathReplacement.incl_snd i
  have hja : j ≫ a = i := pathReplacement.incl_proj i
  have hc : InfinityCat.IsEquivalence (Hom.points c) :=
    isEquivalence_of_trivialFibration (Hom.points c) fun _ =>
      InfinityCat.pathFibreProduct.trivialFibrations_snd_id i.hom Y.property _
        (MorphismProperty.monomorphisms.infer_property _)
  have ha : IsAffineMorphismWith Y.proj {e | Function.Surjective (animatedAlgebras.piZeroMap e)}
      (Hom.points a) := (show Hom.points i = Hom.points j ≫ Hom.points a from
        congrArg Hom.points hja.symm) ▸ hi |>.of_isEquivalence_comp surjective_piZeroMap_δ_one
    surjective_piZeroMap_of_isInvertibleEdge Y.property (MorphismProperty.comp_mem
      SSet.leftHornInclusions.rlp _ _ (pathReplacement.leftFibrations_points i) Y.property) hj
  have haa : IsAffineMorphism (Hom.points a) := fun x =>
    (ha.exists_initial x).imp fun _ h => h.1
  have hal := pathReplacement.leftFibrations_points i
  let M' : (QCoh (pathReplacement i) : SSet.{u + 1}) _⦋0⦌ := (underlyingPullback c).app _ M
  have hM' (y : (smoothPoints (pathReplacement i) : SSet.{u + 1}) _⦋0⦌) :
      ∀ b, ((valueTuple _ M' y.1).obj b).toDGModule.IsCoherent :=
    (congrArg (fun T => ∀ a, (T.obj a).toDGModule.IsCoherent) (valueTuple_pullback c M y.1)).mpr
      (hM ⟨_, range_smoothPoints_dgPointsMap_le c hc _ ⟨y, rfl⟩⟩)
  obtain ⟨q, adj, hq⟩ := exists_affineProjection hm a hal haa
  obtain ⟨P, ⟨_⟩⟩ := exists_exactPairing_of_isCoherent hY.1 hYs a hal ha hM' adj
  let J := pullbackColourMap hm j
  have : J.IsEquivalence := isEquivalence_pullbackColourMap hm j hj
  let X := (toColours hm _).obj (hoObj M')
  let e : pullbackColourMap hm a ⋙ J ≅ pullbackColourMap hm i :=
    eqToIso (pullbackColourMap_comp hm hja)
  let adj' := (adj.comp J.asEquivalence.toAdjunction).ofNatIsoLeft e
  refine boundedSheaves_of_affinePushforward hS hY.1
    (fun x => (hi.exists_initial x).imp fun _ h => h.1) adj' ?_
  obtain ⟨s⟩ := nonempty_colourPullback_section hm hjc
  let f : J.obj X ≅ (toColours hm S).obj (hoObj M) :=
    J.mapIso ((toColoursPull hm c).app (hoObj M)) ≪≫ s.app ((toColours hm S).obj (hoObj M))
  let A := (pullbackColourMap hm a).obj N
  let g : (J.inv ⋙ q).obj ((toColours hm S).obj (hoObj M) ⊗ (pullbackColourMap hm i).obj N) ≅
      q.obj X ⊗ N :=
    q.mapIso (J.inv.mapIso ((f.symm ⊗ᵢ (e.app N).symm) ≪≫ Functor.Monoidal.μIso J X A) ≪≫
      (J.asEquivalence.unitIso.app _).symm ≪≫ β_ X A) ≪≫ (asIso (adj.projectionMap N X)).symm ≪≫
        β_ _ _
  exact (boundedSheaves hm Y).prop_of_iso g.symm (boundedSheaves_tensorObj hY (q.obj X) P hN)

/-- **Coherent sheaves are compact for bounded sheaves** on a quasi-smooth stack with smooth
generators. -/
theorem factorsSumsIn_of_isCoherent (hY : IsQuasiSmoothStack Y) (hΔ : HasAffineDiagonal Y.proj)
    (hg : HasSmoothGenerators hm Y) {M : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (hM : ∀ (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (a),
      ((valueTuple Y M y.1).obj a).toDGModule.IsCoherent) :
    factorsSumsIn.{u} (boundedSheaves hm Y) ((hoToColours hm Y).obj (hoObj M)) := by
  obtain ⟨n, y, hy, hg⟩ := hg
  choose c hc hcy using fun i => exists_dgPoint_smoothSlice (hy i)
  let v (i) := pointSlice.toBase Y (y i)
  let w (i) : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌ :=
    ⟨(dgPointsMap (v i)).app _ (c i), mem_smoothPoints_of_isSmoothPoint (hcy i)⟩
  obtain ⟨e⟩ := nonempty_pullbackColourMap_id_iso hm Y
  have hA (i) : IsNoetherianRing
      (algebraOf ((dgPoints.algebra _).app _ (c i))).1.zeroHomology :=
    (noetherian_isCoherent_smoothPoints hY (w i)).1
  have hO (i) : noetherianSheaves hm (pointSlice Y (y i)) (𝟙_ _) := fun m => by
    have := isNoetherian_unit_shift_hom (hm := hm) (hc i)
      (noetherian_isCoherent_smoothPoints hY (w i)).2.2 0 m
    exact isNoetherian_hom_of_full (𝟭 _) ((shiftFunctorZero _ ℤ).app _) (Iso.refl _)
  have hX (i) : noetherianSheaves hm (pointSlice Y (y i))
      ((pullbackColourMap hm (v i)).obj ((hoToColours hm Y).obj (hoObj M))) := fun m => by
    have := isNoetherianRing_end_unit_shift (hm := hm) (hc i) (-m)
    have := (hasFiniteHomology_iff_finite_unit_shift_hom_pullback (hm := hm) (hc i) (v i) (M := M)
      (n := -m)).1 fun a => (hM (w i) a).2 _
    exact isNoetherian_hom_of_full (shiftFunctor _ m) ((shiftNegShift _ m)) (Iso.refl _)
  have hX' (i) : ∃ l : ℤ, ∀ m < l, ∀ f : (𝟙_ (ColoursQCoh hm (pointSlice Y (y i))))⟦m⟧ ⟶
      (pullbackColourMap hm (v i)).obj ((hoToColours hm Y).obj (hoObj M)), f = 0 := by
    choose a b hab using fun j => (hM (w i) j).1
    obtain ⟨l, hl⟩ := (Set.finite_range a).bddBelow
    exact ⟨l, fun m hm => (forall_unit_shift_hom_pullback_eq_zero_iff (hc i) (v i)).2 fun j =>
      hab j m (.inl (hm.trans_le (hl ⟨j, rfl⟩)))⟩
  exact factorsSumsIn_boundedSheaves (p := 𝟙 Y) (a := fun i => 𝟙 _) (q := v) (hY.isArtinStack hΔ)
    hy hg (MorphismProperty.rlp_of_isIso _ (𝟙 Y.points))
    (isAffineMorphism_of_isEquivalence (isEquivalence_of_isIso (𝟙 Y.points)))
    (Adjunction.id.ofNatIsoLeft e.symm)
    (fun i => (Category.comp_id _).trans (Category.id_comp _).symm)
    (fun i => IsPullback.id_vert _) hc hO hX hX'

end

/-- Coherent sheaves on local systems are compact for bounded sheaves, and their products with
direct images of functions on affines are bounded. -/
theorem boundedSheaves_of_isCoherent {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    (hG : HopfAlgebra.IsReductive k H) {BG : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
    (hη : IsClassifyingStack k H η) [Quasicategory (DGAlgebra k)]
    (hm : IsCoCartesianFamily (moduleFamilyProj k)) {Y : Prestack k} (hY : IsPerfectArtinStack Y)
    (hYs : IsSmoothStack Y) {i : localSystems X BG ⟶ Y} (hi : IsAffineMorphismWith Y.proj
      {e | Function.Surjective (animatedAlgebras.piZeroMap e)} (Hom.points i))
    (D : ∀ z : Y.points _⦋0⦌, DirectImage (pointSlice.toBase Y z))
    {M : (QCoh (localSystems X BG) : SSet.{u + 1}) _⦋0⦌}
    (hM : M ∈ (supportedCoherent (localSystems X BG) ⊤).obj (op ⦋0⦌)) :
    factorsSumsIn.{u} (boundedSheaves hm _) ((toColours hm _).obj (hoObj M)) ∧
      ∀ (z : DiscretePoint Y.proj) (J : Type u), boundedSheaves hm _
        (∐ fun _ : J => (tensorPull hm i (hoObj M)).obj (D z.pt).sheaf) := by
  have hL := isArtinStack_localSystems X hG BG η hη
  have hM' := isCoherent_valueTuple_of_mem_supportedCoherent hM
  refine ⟨factorsSumsIn_of_isCoherent (isQuasiSmoothStack_and_atlas_localSystems X hG BG η hη).1
    hL.2.1 (hasSmoothGenerators_localSystems hG hη) hM', fun z J => ?_⟩
  have h := boundedSheaves_tensor_pullback hL hY hYs hi hM'
    (boundedSheaves_sigma_directImage (hm := hm) hY.1 z (D z.pt) J)
  let F := pullbackColourMap hm i ⋙ tensorLeft ((toColours hm _).obj (hoObj M))
  have := Tori.preservesCoproducts_pullbackColourMap (hq := hm) i J
  have := Tori.preservesCoproducts_tensorLeft (hq := hm) ((toColours hm _).obj (hoObj M)) J
  exact (boundedSheaves hm _).prop_of_iso
    (asIso (sigmaComparison F fun _ : J => (toColours hm Y).obj (D z.pt).sheaf)).symm h

end SatakeTheory.MainEquivalence

end
