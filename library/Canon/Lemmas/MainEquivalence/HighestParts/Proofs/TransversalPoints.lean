import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ZeroOver
import Canon.Lemmas.MainEquivalence.HighestParts.Proofs.TransversalCrystals
import Canon.Lemmas.MainEquivalence.LocallyClosed.Proofs.LocalCrystals
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.ChartCovers
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.ClassCovers

/-!
# Crystals of intermediate extensions at the points over a transversal subvariety

Let a subvariety `C` of a smooth scheme be transversal to a smaller one `C'`, of codimension `a`.
The crystals of the intermediate extensions of their structure sheaves, the second one shifted by
`a`, agree at the points over the closure of `C'`.

## Main results

* `MainEquivalence.nonempty_pullback_iso_of_closed`: crystals with one restriction to a closed
  subscheme.
* `MainEquivalence.nonempty_sheafPullback_iso_of_isTransversalPair`
-/

noncomputable section

universe w u

open CategoryTheory Limits Opposite AlgebraicGeometry DerivedGeometry SatakeTheory SatakeTheory.OneLabel
  TopologicalSpace
open ClassicalLanglands (IsIntermediateExtensionOfStructure)
open DerivedCategory (singleFunctor)
open DerivedGeometry.ClassicalPrestack (deRhamMap restrictPoints restrictPointsLift
  restrictPointsι)
open DerivedGeometry.ClosedSupport (pointRange pointRange_subset)
open DerivedGeometry.Prestack (QCoh pullbackClass pullbackClass_sheafClass schemeDeRham sheafClass
  sheafPullback underlyingPullback)
open DerivedGeometry.SmoothCrystals (fromKFlat qcQuasiIso)
open LanglandsTheory.CrystalPoint (isSeparated_of_fullSubcategory schemePrestack
  smooth_of_fullSubcategory)

namespace MainEquivalence

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k : Type u} [Field k]

/-- The points of a scheme over a closed part. -/
@[reducible] def closedPoints {Y : Over (Spec (CommRingCat.of k))} (Z : Closeds Y.left) :=
  restrictPointsι (schemePrestack Y) (fun x => pointRange x ⊆ Z) fun f h =>
    (pointRange_subset f).trans h

variable [CharZero k]

/-- **Crystals with one restriction to a closed subscheme**: let `K'` and `L` vanish off a closed
part `Z` that lies in the closed subscheme `V` over the open part `U`.  If `K'` agrees with `K` at
the points over `Z`, and `K` with `L` on `V`, then `K'` agrees with `L` on `U`. -/
theorem nonempty_pullback_iso_of_closed {Y U V : (smoothSeparatedFiniteType k).FullSubcategory}
    (j : U ⟶ Y) (s : V ⟶ U) [IsClosedImmersion s.hom.left] (Z : Closeds Y.obj.left)
    (hZ : j.hom.left ⁻¹' Z ⊆ Set.range s.hom.left) {K K' L : Crystals (schemePrestack Y.obj)}
    (hK' : ZeroOver {x : (schemePrestack Y.obj).obj | pointRange x ⊆ Z.compl} K')
    (hL : ZeroOver {x : (schemePrestack Y.obj).obj | pointRange x ⊆ Z.compl} L)
    (h₁ : pullbackClass (deRhamMap (closedPoints Z)) (sheafClass K'.as.as) =
      pullbackClass (deRhamMap (closedPoints Z)) (sheafClass K.as.as))
    (h₂ : pullbackClass ((schemeDeRham k).map (s ≫ j).hom) (sheafClass K.as.as) =
      pullbackClass ((schemeDeRham k).map (s ≫ j).hom) (sheafClass L.as.as)) :
    Nonempty ((sheafPullback ((schemeDeRham k).map j.hom)).obj K' ≅
      (sheafPullback ((schemeDeRham k).map j.hom)).obj L) := by
  let P := Scheme.schemePoints (CommRingCat.of k)
  let J := ClassicalPrestack.ofFunctorMap (k := k) (P.map j.hom)
  let σ := ClassicalPrestack.ofFunctorMap (k := k) (P.map s.hom)
  let Z' : Closeds U.obj.left := ⟨j.hom.left ⁻¹' Z, Z.isClosed.preimage j.hom.left.continuous⟩
  let Z'' : Closeds V.obj.left := ⟨s.hom.left ⁻¹' Z', Z'.isClosed.preimage s.hom.left.continuous⟩
  let Φ := (closedPoints Z'').comp σ
  have hΦ : CoversLocus Φ {x | pointRange x ⊆ Z'} :=
    (coversLocus_restrictPointsι _).comp_schemePoints (i := s.hom) subset_rfl fun R _ x hx => by
      have : AlgebraicGeometry.IsReduced ((algSpec (.of k)).obj (op R)).left :=
        inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (CommRingCat.of R)))
      obtain ⟨t, rfl⟩ := exists_lift_over_of_range_subset s.hom x (hx.trans hZ)
      refine ⟨t, rfl, ?_⟩
      rintro _ ⟨z, rfl⟩
      exact hx ⟨z, rfl⟩
  have hcut := cutOut_range U Z'.compl
  have e : ((Z'.compl : Set U.obj.left))ᶜ = Z' := compl_compl _
  rw [e] at hcut
  let θ : _ ⥤ᵇ _ := restrictPointsLift (hP := fun f h => (pointRange_subset f).trans h) (Φ.comp J)
    (P := fun x => pointRange x ⊆ Z) fun b => by
      rintro _ ⟨z, rfl⟩
      exact b.property ⟨z, rfl⟩
  have key (A : Crystals (schemePrestack Y.obj)) : pullbackClass (deRhamMap Φ)
      (sheafClass ((crystalPullback J).obj A).as.as) =
        pullbackClass (deRhamMap (Φ.comp J)) (sheafClass A.as.as) :=
    (congrArg _ (pullbackClass_sheafClass (deRhamMap J) A.as.as).symm).trans
      (pullbackClass_deRhamMap_comp _ _ _).symm
  have h₃ (c) : pullbackClass (deRhamMap (σ.comp J)) c =
      pullbackClass ((schemeDeRham k).map (s ≫ j).hom) c :=
    (pullbackClass_deRhamMap_comp σ J c).trans ((Prestack.pullbackClass_pullbackClass _ _ c).trans
      (congrArg (pullbackClass · c) ((schemeDeRham k).map_comp s.hom j.hom).symm))
  have : Mono s.hom := Over.mono_of_mono_left _
  refine hΦ.nonempty_iso_of_class (fun a b => ?_) hcut (M := (crystalPullback J).obj K')
    (N := (crystalPullback J).obj L) (zeroOver_crystalPullback (fun x hx => ?_) hK')
    (zeroOver_crystalPullback (fun x hx => ?_) hL) ?_
  · refine ⟨fun f g h => ?_, fun f => ⟨ObjectProperty.homMk ⟨f.1,
      (cancel_mono s.hom).1 ((Category.assoc _ _ _).trans f.2)⟩, rfl⟩⟩
    have h' := congrArg Subtype.val h
    exact ObjectProperty.hom_ext _ (Subtype.ext h')
  · rintro _ ⟨z, rfl⟩
    exact hx ⟨z, rfl⟩
  · rintro _ ⟨z, rfl⟩
    exact hx ⟨z, rfl⟩
  · refine (key K').trans (Eq.trans ?_ (key L).symm)
    refine (pullbackClass_deRhamMap_comp θ (closedPoints Z) _).trans ((congrArg _ h₁).trans
      ((pullbackClass_deRhamMap_comp θ (closedPoints Z) _).symm.trans
        ((pullbackClass_deRhamMap_comp (closedPoints Z'') (σ.comp J) _).trans
          ((congrArg _ ((h₃ _).trans (h₂.trans (h₃ _).symm))).trans
            (pullbackClass_deRhamMap_comp (closedPoints Z'') (σ.comp J) _).symm))))

/-- Crystals that vanish off a closed part agree near the points off it. -/
theorem exists_open_pullback_iso_of_notMem {Y : (smoothSeparatedFiniteType k).FullSubcategory}
    {Z : Closeds Y.obj.left} {K L : Crystals (schemePrestack Y.obj)}
    (hK : ZeroOver {x : (schemePrestack Y.obj).obj | pointRange x ⊆ Z.compl} K)
    (hL : ZeroOver {x : (schemePrestack Y.obj).obj | pointRange x ⊆ Z.compl} L) {x : Y.obj.left}
    (hx : x ∉ Z) : ∃ (U : (smoothSeparatedFiniteType k).FullSubcategory) (j : U ⟶ Y),
      IsOpenImmersion j.hom.left ∧ x ∈ Set.range j.hom.left ∧
        Nonempty ((sheafPullback ((schemeDeRham k).map j.hom)).obj K ≅
          (sheafPullback ((schemeDeRham k).map j.hom)).obj L) := by
  have hY := Y.property
  have : IsNoetherian Y.obj.left := SmoothCrystals.isNoetherian_of_smoothSeparatedFiniteType hY
  have := hY.1
  have := hY.2.1
  let W : Y.obj.left.Opens := Z.compl
  let U : (smoothSeparatedFiniteType k).FullSubcategory := ⟨Over.mk (W.ι ≫ Y.obj.hom),
    inferInstanceAs (Smooth (W.ι ≫ Y.obj.hom)), inferInstanceAs (IsSeparated (W.ι ≫ Y.obj.hom)),
    inferInstanceAs (QuasiCompact (W.ι ≫ Y.obj.hom))⟩
  let j : U ⟶ Y := ObjectProperty.homMk (Over.homMk W.ι)
  have h {A : Crystals (schemePrestack Y.obj)}
      (hA : ZeroOver {x : (schemePrestack Y.obj).obj | pointRange x ⊆ Z.compl} A) :
      IsZero ((sheafPullback ((schemeDeRham k).map j.hom)).obj A) :=
    SatakeTheory.MainEquivalence.isZero_iff_zeroOver_univ.2 (zeroOver_crystalPullback
      (F := ClassicalPrestack.ofFunctorMap ((Scheme.schemePoints (.of k)).map j.hom))
      (fun x _ => by
        rintro _ ⟨z, rfl⟩
        exact (x.2.left z).2) hA)
  exact ⟨U, j, inferInstanceAs (IsOpenImmersion W.ι), ⟨⟨x, hx⟩, rfl⟩, ⟨(h hK).iso (h hL)⟩⟩

variable [IsAlgClosed k]
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    SSet.hoFunctor.obj (QCoh (schemePrestack Y.obj).deRham : SSet.{u + 1})}
  (hE : ∀ Y, IsCrystalComparison Y (E Y))
  (hloc : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    (fromKFlat Y.obj ⋙ DerivedCategory.Q).IsLocalization
      ((qcQuasiIso Y.obj).inverseImage (fromKFlat Y.obj)))
  (hpull : ∀ {Y Z : (smoothSeparatedFiniteType k).FullSubcategory} (f : Z ⟶ Y),
    Nonempty (transferKFlat f.hom ⋙ (fromKFlat Z.obj ⋙ DerivedCategory.Q) ⋙ E Z ≅
      ((fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y) ⋙
        (SSet.hoFunctor.map (underlyingPullback ((schemeDeRham k).map f.hom))).toFunctor))
  {Y : (smoothSeparatedFiniteType k).FullSubcategory} {C C' : Set Y.obj.left} {M M' : DModule Y.obj}

include hE hloc hpull

/-- **Crystals that agree with an intermediate extension on closed subschemes** that contain its
support agree with it at the points over the support. -/
theorem nonempty_sheafPullback_iso_of_forall_exists (hC' : IsLocallyClosed C')
    (hCi' : IsIrreducible C') (hM' : IsIntermediateExtensionOfStructure Y.obj C' M'.obj) {m : ℤ}
    {K L : Crystals (schemePrestack Y.obj)}
    (i : L ≅ (E Y).obj ((singleFunctor (DModule Y.obj) m).obj M'))
    (h : ∀ z ∈ closure C', ∃ (U V : (smoothSeparatedFiniteType k).FullSubcategory) (j : U ⟶ Y)
      (s : V ⟶ U), IsOpenImmersion j.hom.left ∧ IsClosedImmersion s.hom.left ∧
        z ∈ Set.range j.hom.left ∧ j.hom.left ⁻¹' closure C' ⊆ Set.range s.hom.left ∧
        Nonempty ((sheafPullback ((schemeDeRham k).map (s ≫ j).hom)).obj K ≅
          (sheafPullback ((schemeDeRham k).map (s ≫ j).hom)).obj L))
    {P : ClassicalPrestack k} (q : P.toBasedCategory ⥤ᵇ (schemePrestack Y.obj).toBasedCategory)
    (hq : ∀ x : P.obj, Set.range (q.obj x).2.left ⊆ closure C') :
    Nonempty ((sheafPullback (deRhamMap q)).obj K ≅ (sheafPullback (deRhamMap q)).obj L) := by
  let Z : Closeds Y.obj.left := ⟨closure C', isClosed_closure⟩
  have hcut := cutOut_range Y Z.compl
  have e : ((Z.compl : Set Y.obj.left))ᶜ = Z := compl_compl _
  rw [e] at hcut
  have hL : ZeroOver {x : (schemePrestack Y.obj).obj | pointRange x ⊆ Z.compl} L := fun _ hy n =>
    ((hE Y).vanishesOn_single i.symm hM'.2.1).homologyVanishes hy n
  obtain ⟨K', hK', ⟨a⟩⟩ := (coversLocus_restrictPointsι _).exists_hoPullback_iso
    (fun _ _ _ => ⟨fun _ _ e => ObjectProperty.hom_ext _ e, fun f => ⟨ObjectProperty.homMk f, rfl⟩⟩)
    hcut ((crystalPullback (closedPoints Z)).obj K)
  have hK := mem_zeroCrystals_iff.1 hK'
  have h₁ := nonempty_crystalPullback_iso_iff.1 ⟨a⟩
  have := (hE Y).isEquivalence
  let b : (E Y).obj ((E Y).objPreimage K') ≅ K' := (E Y).objObjPreimageIso K'
  have key (x : Y.obj.left) : ∃ (U : (smoothSeparatedFiniteType k).FullSubcategory) (j : U ⟶ Y),
      IsOpenImmersion j.hom.left ∧ x ∈ Set.range j.hom.left ∧
        Nonempty ((sheafPullback ((schemeDeRham k).map j.hom)).obj K' ≅
          (sheafPullback ((schemeDeRham k).map j.hom)).obj L) := by
    by_cases hx : x ∈ Z
    · obtain ⟨U, V, j, s, hj, hs, hxj, hsZ, hKL⟩ := h x hx
      exact ⟨U, j, hj, hxj, nonempty_pullback_iso_of_closed j s Z hsZ hK hL h₁
        (nonempty_crystalPullback_iso_iff.1 hKL)⟩
    · exact exists_open_pullback_iso_of_notMem hK hL hx
  obtain ⟨t⟩ := nonempty_iso_single_of_forall_pullback hE hloc hpull hC' hCi' hM'
    (K := (E Y).objPreimage K') (m := m) fun x => by
      obtain ⟨U, j, hj, hx, ⟨c⟩⟩ := key x
      exact ⟨U, j, hj, hx, ⟨(sheafPullback ((schemeDeRham k).map j.hom)).mapIso b ≪≫ c ≪≫
        (sheafPullback ((schemeDeRham k).map j.hom)).mapIso i⟩⟩
  have c : K' ≅ L := b.symm ≪≫ (E Y).mapIso t ≪≫ i.symm
  let θ : P.toBasedCategory ⥤ᵇ (restrictPoints (schemePrestack Y.obj) (fun x => pointRange x ⊆ Z)
    fun f h => (pointRange_subset f).trans h).toBasedCategory := restrictPointsLift q hq
  obtain ⟨d⟩ := nonempty_crystalPullback_iso_iff.2 ((pullbackClass_deRhamMap_comp θ (closedPoints Z)
    _).trans ((congrArg _ h₁.symm).trans (pullbackClass_deRhamMap_comp θ (closedPoints Z) _).symm))
  exact ⟨d ≪≫ (crystalPullback q).mapIso c⟩

/-- **Crystals of intermediate extensions on a transversal subvariety** agree up to a shift at the
points over its closure. -/
theorem nonempty_sheafPullback_iso_of_isTransversalPair (hC : IsLocallyClosed C)
    (hCi : IsIrreducible C) (hC' : IsLocallyClosed C') (hCi' : IsIrreducible C')
    (hM : IsIntermediateExtensionOfStructure Y.obj C M.obj)
    (hM' : IsIntermediateExtensionOfStructure Y.obj C' M'.obj) {a : ℕ}
    (h : IsTransversalPair Y C C' a) (n : ℤ) {P : ClassicalPrestack k}
    (q : P.toBasedCategory ⥤ᵇ (schemePrestack Y.obj).toBasedCategory)
    (hq : ∀ x : P.obj, Set.range (q.obj x).2.left ⊆ closure C') :
    Nonempty ((sheafPullback (deRhamMap q)).obj
        ((E Y).obj ((singleFunctor (DModule Y.obj) n).obj M)) ≅
      (sheafPullback (deRhamMap q)).obj
        ((E Y).obj ((singleFunctor (DModule Y.obj) (n + a)).obj M'))) :=
  nonempty_sheafPullback_iso_of_forall_exists hE hloc hpull hC' hCi' hM' (Iso.refl _)
    (fun _ hz => exists_open_crystal_iso_of_isTransversalPair hE hloc hpull hC hCi hC' hCi' hM hM'
      h n hz) q hq

end MainEquivalence

end
