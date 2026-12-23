import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ChartArrows
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Strata.Proofs.TupleDegrees

/-!
# Charts that read crystals

A prestack isomorphic to the de Rham prestack of a smooth scheme has charts for every affine cover
of the scheme.  The sections of sheaves over these charts read the degrees of the t-structure of
connective sheaves, and they are maps from the crystal of differential operators.

## Main results

* `SatakeTheory.CoarseFunctor.ReadsDegrees.comp`: functors read degrees along an equivalence.
* `SatakeTheory.ExtendsReductionPoints.exists_openCharts`: the charts.
-/

universe w u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack InfinityCat Limits
  Opposite Pretriangulated SatakeTheory.CoarseFunctor Simplicial SSet Triangulated
open LanglandsSpectral (connectiveHo connectiveHo_pullback)
open DerivedCategory (singleFunctor)
open LanglandsTheory.CrystalPoint (dgPoint exists_openDeRham_pushforward finiteTypePoints
  isSeparated_of_fullSubcategory ofReductionPoint openDeRham schemePrestack
  smooth_of_fullSubcategory)

noncomputable section

namespace SatakeTheory

section Equivalence

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]

/-- Functors read the degrees of a t-structure along an equivalence. -/
theorem CoarseFunctor.ReadsDegrees.comp {t : TStructure C} {t₀ : TStructure D} (G : C ⥤ D)
    [G.IsEquivalence] [G.CommShift ℤ] (hG : ∀ X, t.le 0 X ↔ t₀.le 0 (G.obj X)) {J : Type*}
    {Γ : J → D ⥤ AddCommGrpCat.{w}} (h : ReadsDegrees t₀ Γ) :
    ReadsDegrees t fun j => G ⋙ Γ j := by
  have h1 (X : C) (j : J) (m : ℤ) :
      IsZero ((Γ j).obj ((G.obj X)⟦m⟧)) ↔ IsZero ((G ⋙ Γ j).obj (X⟦m⟧)) :=
    ((Γ j).mapIso ((G.commShiftIso m).app X)).isZero_iff.symm
  have h2 (X : C) : t.IsLE X (-1) ↔ t₀.IsLE (G.obj X) (-1) := by
    rw [← t.isLE_shift_iff X (-1) (-1) 0, ← t₀.isLE_shift_iff (G.obj X) (-1) (-1) 0,
      ← t.le_iff_isLE, ← t₀.le_iff_isLE, hG]
    exact (t₀.le 0).prop_iff_of_iso ((G.commShiftIso (-1 : ℤ)).app X)
  have h3 (X : C) : t.ge 0 X ↔ t₀.ge 0 (G.obj X) := by
    rw [t.ge_iff_isGE, t₀.ge_iff_isGE, t.isGE_iff_orthogonal (-1) 0 (by lia),
      t₀.isGE_iff_orthogonal (-1) 0 (by lia)]
    refine ⟨fun hX Y f hY => ?_, fun hX Y f hY => ?_⟩
    · let i := G.objObjPreimageIso Y
      obtain ⟨g, hg⟩ := G.map_surjective (i.hom ≫ f)
      have h4 := t₀.isLE_of_iso i.symm (-1)
      rw [← cancel_epi i.hom, ← hg, hX _ g ((h2 _).2 h4)]
      simp
    · exact G.map_injective ((hX _ (G.map f) ((h2 Y).1 hY)).trans (by simp))
  exact ⟨fun X => (hG X).trans ((h.le_iff _).trans (forall₃_congr fun j m _ => h1 X j m)),
    fun X => (h3 X).trans ((h.ge_iff _).trans (forall₃_congr fun j m _ => h1 X j m))⟩

end Equivalence

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k : Type u} [Field k] [CharZero k]

/-- The charts of an affine open, with an initial dg point. -/
private theorem exists_openChart (Y : (smoothSeparatedFiniteType k).FullSubcategory)
    {W : Y.obj.left.Opens} (hW : IsAffineOpen W) :
    ∃ (p : ReductionPoint Y.obj) (U : Prestack k) (y : (dgPoints U : SSet.{u + 1}) _⦋0⦌)
      (e : U ⟶ (schemePrestack (openOver W)).deRham), Algebra.Smooth k p.1.obj ∧
        IsOpenImmersion p.2.left ∧ Set.range p.2.left = W ∧ IsStronglyInitial y ∧
          (dgPointsMap (e ≫ openDeRham W)).app _ y = dgPoint ((ofReductionPoint Y.obj).obj p) := by
  obtain ⟨p, hp, hp', hpW⟩ := exists_chart_of_isAffineOpen Y hW
  obtain ⟨U, y, e, hy, he⟩ := exists_openDeRham_chart p hpW.le
  exact ⟨p, U, y, e, hp, hp', hpW, hy, he⟩

/-- The connective sheaves are those without homology at the charts in negative degrees. -/
private theorem connectiveHo_iff (Y : (smoothSeparatedFiniteType k).FullSubcategory)
    {T : Prestack k} (f : T ≅ (schemePrestack Y.obj).deRham) (M : qcohHo.obj (op T)) :
    connectiveHo T M ↔ ∀ n < 0, ChartsVanish ((sheafPullback f.inv).obj M).as.as n := by
  refine ⟨fun h n hn c _ _ a => connectiveHo_pullback f.inv h _ a n hn, fun h => ?_⟩
  have h' := connectiveHo_pullback f.hom (isConnectiveSheaf_of_chartsVanish Y h)
  rwa [show (sheafPullback f.hom).obj _ = M from
    (congrArg (fun G : _ ⥤ _ => G.obj M) (sheafPullback_comp f.hom f.inv)).symm.trans (by
      rw [f.hom_inv_id, sheafPullback_id]
      rfl)] at h'

variable [hD : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory,
    HasDerivedCategory.{w} (DModule X.obj)]
  {E : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule X.obj) ⥤
    hoFunctor.obj (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1})}

/-- **Charts for an affine cover** of a smooth scheme: the sections over them read the degrees of
crystals, and they are the maps from the crystal of differential operators. -/
theorem ExtendsReductionPoints.exists_openCharts (hE : ExtendsReductionPoints E)
    (Y : (smoothSeparatedFiniteType k).FullSubcategory) {I : Type*} {W : I → Y.obj.left.Opens}
    (hW : ∀ i, IsAffineOpen (W i)) (hcov : ∀ x, ∃ i, x ∈ W i) {T : Prestack k}
    (f : T ≅ (schemePrestack Y.obj).deRham)
    {t : TStructure (StableHomotopy (isStableCategory_qcoh T))}
    (ht : ∀ Z, t.le 0 Z ↔ connectiveHo T Z) {P : StableHomotopy (isStableCategory_qcoh T)}
    (hP : Nonempty ((hoPull f.inv).obj P ≅
      (E Y).obj ((singleFunctor _ 0).obj (operatorModule Y.obj)))) :
    ∃ (U : I → Prestack k) (e : ∀ i, U i ⟶ (schemePrestack (openOver (W i))).deRham)
      (a : ∀ i, unitObject (U i) ⟶
        (hoPull (e i)).obj ((hoPull (openDeRham (W i) ≫ f.inv)).obj P)),
      ReadsDegrees t (fun i => chartSections (e i ≫ openDeRham (W i) ≫ f.inv)) ∧
      (∀ i K, Function.Bijective fun v : (hoPull (openDeRham (W i) ≫ f.inv)).obj P ⟶ K =>
        a i ≫ (hoPull (e i)).map v) ∧
      ∀ i, ∃ (R : _ ⥤ _) (_ : hoPull (openDeRham (W i) ≫ f.inv) ⊣ R), R.Full ∧ R.Faithful := by
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  have : IsIso (Hom.points f.inv) :=
    inferInstanceAs (IsIso ((ObjectProperty.ι _ ⋙ Over.forget _).map f.inv))
  have : (hoPull f.inv).IsEquivalence :=
    (isPointwiseEquivalence_of_rlp (MorphismProperty.of_isIso _ (Hom.points
      f.inv))).isEquivalence_qcohHo_map
  have hpull {A B : Prestack k} (c : A ⟶ B) (d : B ⟶ T) : hoPull (c ≫ d) = hoPull d ⋙ hoPull c :=
    (congrArg (StableHomotopy.map _ _) (underlyingPullback_comp c d)).trans
      (StableHomotopy.map_comp _ _)
  choose p U y e hp hp' hpW hy hd using fun i => exists_openChart Y (hW i)
  choose a ha using fun i => hE.exists_chartArrow Y (hp i) (hp' i) (hpW i) (hy i) (hd i)
  let φ i := (hoPull (openDeRham (W i))).mapIso hP.some.symm ≪≫
    eqToIso (congrArg (fun G : _ ⥤ _ => G.obj P) (hpull (openDeRham (W i)) f.inv)).symm
  refine ⟨U, e, fun i => a i ≫ (hoPull (e i)).map (φ i).hom, ?_, fun i K => ?_, fun i => ?_⟩
  · obtain ⟨t₀, ht₀⟩ := exists_tStructure_crystals Y
    obtain ⟨_, -⟩ := StableHomotopy.exists_isTriangulated_map.{u, u + 1}
      (hC := isStableCategory_qcoh T) (hD := isStableCategory_qcoh (schemePrestack Y.obj).deRham)
      (preservesSmallColimits_underlyingPullback_field f.inv)
    have h := (readsDegrees_chartSections Y ht₀ hp hp' (fun x => (hcov x).imp fun i hi =>
      (hpW i).ge hi) hy (fun i => e i ≫ openDeRham (W i)) hd).comp (t := t) (hoPull f.inv) fun M =>
        (ht M).trans ((connectiveHo_iff Y f M).trans (ht₀ _).1.symm)
    have hΓ (i : I) : hoPull f.inv ⋙ chartSections (e i ≫ openDeRham (W i)) =
        chartSections (e i ≫ openDeRham (W i) ≫ f.inv) :=
      (congrArg (· ⋙ preadditiveCoyoneda.obj (op (unitObject (U i))))
        (hpull (e i ≫ openDeRham (W i)) f.inv).symm).trans
          (congrArg chartSections (Category.assoc _ _ _))
    exact (congrArg (ReadsDegrees t) (funext hΓ)).mp h
  · refine (congrArg Function.Bijective (funext fun v => ?_)).mp
      ((ha i K).comp ((φ i).homCongr (Iso.refl K)).symm.bijective)
    simp [Functor.map_comp]
  · obtain ⟨R, adj, hR, hR', -⟩ := exists_openDeRham_pushforward (isEquivalence_toAnimated k) (hW i)
    let R' : StableHomotopy (isStableCategory_qcoh (schemePrestack (openOver (W i))).deRham) ⥤
        StableHomotopy (isStableCategory_qcoh (schemePrestack Y.obj).deRham) := R
    let adj' : hoPull (openDeRham (W i)) ⊣ R' := adj
    have : R'.Full := hR
    have : R'.Faithful := hR'
    rw [hpull]
    exact ⟨_, (hoPull f.inv).asEquivalence.toAdjunction.comp adj', inferInstance, inferInstance⟩

end SatakeTheory

end
