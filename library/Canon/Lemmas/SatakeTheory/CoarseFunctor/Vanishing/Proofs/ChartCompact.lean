import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.UnitLocus
import Canon.Lemmas.InfinityCat.MarkedDescent.BaseChange
import Canon.Lemmas.LanglandsStatement.Whittaker.ChartDescent
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ChartSquares
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.SmoothUnits

/-!
# Restriction to charts keeps compact crystals

Let charts `a i` reach every point of a prestack in groupoids smooth locally, and let each have a
coproduct with a point `b`, smooth over it.  Over the parameters that a chart reaches the
chart of `b` is a change of base of a smooth map of affine schemes, so pushforward from it exists
and preserves colimits.  Hence restriction to `b` keeps compact crystals.

## Main results

* `SatakeTheory.CoarseFunctor.Vanishing.isCardinalCompact_pointRestriction`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite Simplicial SSet AlgebraicGeometry InfinityCat
open MonoidalCategory CartesianMonoidalCategory
open DerivedGeometry DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (QCoh dgPoints.algebra leftFibrations_dgPointsAlgebra)
open InfinityCat.FamilySheaves InfinityCat.SymmetricMonoidalInfinityCategory
open SatakeTheory.CoarseFunctor.Frame
open scoped Cardinal

namespace SatakeTheory.CoarseFunctor.Vanishing

variable {k : Type u} [Field k] (X : ClassicalPrestack k)

/-- A parameter whose initial point receives a map from `a` lifts to the chart of `a`. -/
theorem exists_lift_slicePoints {a : X.obj} {U : SSet.{u + 1}}
    {g : U ⟶ (Prestack.dgPoints X.deRham : SSet.{u + 1})} (hg : leftFibrations g) {c : U _⦋0⦌}
    (hc : IsStronglyInitial c) (h : Nonempty (a ⟶ classicalPointAt (g.app _ c))) :
    ∃ g', g' ≫ slicePoints X a = g ∧ leftFibrations g' := by
  obtain ⟨z, hz⟩ := (mem_imageVertices_slicePoints_iff X a (g.app _ c)).2 h
  have := hc.leftAnodyne _ (leftFibrations_slicePoints X a)
  have sq : CommSq (SSet.yonedaEquiv.symm z) (SSet.yonedaEquiv.symm c) (slicePoints X a) g :=
    ⟨by rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]; exact congrArg _ hz⟩
  exact ⟨sq.lift, sq.fac_right,
    (isDiscreteLeftFibration_nerveElements _ _).leftFibrations_of_comp sq.fac_right hg⟩

variable [CharZero k] [Quasicategory (DGAlgebra k)] {ι : Type (u + 1)} (a : ι → X.obj) (b : X.obj)
  (hb : ∀ i, ∃ (c : X.obj) (m : a i ⟶ c) (n : b ⟶ c), (X.p.map m).hom.toRingHom.Smooth ∧
    ∀ {y : X.obj} (f : a i ⟶ y) (g : b ⟶ y), ∃! t : c ⟶ y, m ≫ t = f ∧ n ≫ t = g)

include hb in
/-- **Over the points that the charts reach, the unit sheaf is compact along the chart of `b`.** -/
theorem hasCompactUnits_slicePoints {K L : SSet.{u + 1}}
    {j : K ⟶ (Prestack.dgPoints X.deRham : SSet.{u + 1})} (hj : leftFibrations j)
    (h : ∀ x, j.app _ x ∈ X.reachedPoints a)
    {l : L ⟶ (nerveElements (classicalPoints X) (X.mapsFrom b)).left} {z : L ⟶ K}
    (sq : IsPullback l z (slicePoints X b) j) :
    HasCompactUnits (isModuleFamily_moduleFamilyProj k) (j ≫ dgPoints.algebra X.deRham) z := by
  intro U W g s f hsq hg c hc
  obtain ⟨i, hi⟩ := h (g.app _ c)
  have hgj : leftFibrations (g ≫ j) := leftHornInclusions.rlp.comp_mem _ _ hg hj
  obtain ⟨g', hg', hl⟩ := exists_lift_slicePoints X hgj hc hi
  obtain ⟨c', m, n, hm, hu⟩ := hb i
  have h₁ := hsq.paste_horiz sq
  rw [← hg'] at h₁
  have h₂ := isPullback_slicePoints X hu
  have h₃ : IsPullback (h₂.lift (s ≫ l) (f ≫ g') (h₁.w.trans (Category.assoc _ _ _).symm)) f
      (sliceMap X m).left g' :=
    IsPullback.of_right (by rwa [h₂.lift_fst]) (h₂.lift_snd _ _ _) h₂
  have h₄ := h₃.paste_horiz (isPullback_sliceScheme X m (𝟙 (pointSpec (a i))) (𝟙 (pointSpec c'))
    ((algSpec (CommRingCat.of k)).map (X.p.map m).op)
    ((Category.id_comp _).trans (Category.comp_id _).symm))
  have hτ : leftFibrations (sliceScheme X (𝟙 (pointSpec (a i)))) :=
    leftFibrations_of_trivialFibrations (trivialFibrations_sliceScheme X _)
  have key := hasCompactUnits_of_smooth (X.p.map m) hm _ _ _ h₄
    (leftHornInclusions.rlp.comp_mem _ _ hl hτ) c hc
  have e : (g' ≫ sliceScheme X (𝟙 (pointSpec (a i)))) ≫ dgPoints.algebra _ =
      g ≫ j ≫ dgPoints.algebra X.deRham := by
    rw [Category.assoc, sliceScheme_algebra, ← Category.assoc g, ← hg', Category.assoc]
    rfl
  exact e ▸ key

/-- Sheaves descend along a map as the sections of modules do. -/
theorem isEquivalence_pullbackFunctor_of_descends {M S K L : SSet.{u + 1}}
    {p : M ⟶ S ⊗ NFin.{u + 1}} [Quasicategory S] (hp : IsCoCartesianFamily p) {v : K ⟶ S}
    {w : L ⟶ S} {r : L ⟶ K} (e : r ≫ v = w) (h : MarkedPair.Descends (oneProj p) v r) :
    InfinityCat.IsEquivalence (pullbackFunctor hp r e).hom := by
  subst e
  have h₁ := sectionsIso_hom_comp_pullback hp r (rfl : r ≫ v = r ≫ v)
  rw [← Iso.eq_inv_comp] at h₁
  have hq := (isCoCartesianFibration_oneProj hp.1).1
  have := MarkedPair.quasicategory_sectionsOver hq v
  have := MarkedPair.quasicategory_sectionsOver hq (r ≫ v)
  have := InfinityCat.quasicategory_of_iso (sectionsIso hp v)
  rw [h₁]
  exact .comp (isEquivalence_of_isIso _) (.comp h (isEquivalence_of_isIso _))

omit [Quasicategory (DGAlgebra k)] in
/-- Sections of single modules descend as those of modules do. -/
theorem descends_oneProj {U C : SSet.{u + 1}} {f : U ⟶ (Prestack.dgPoints X.deRham : SSet.{u + 1})}
    {r : C ⟶ U} (h : MarkedPair.Descends (moduleFamilyProj k)
      (f ≫ MarkedPair.baseAt (dgPoints.algebra X.deRham ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1)) r) :
    MarkedPair.Descends (oneProj (moduleFamilyProj k)) (f ≫ dgPoints.algebra X.deRham) r := by
  refine MarkedPair.Descends.of_isPullback isPullback_oneProj
    (isCoCartesianFibration_moduleFamilyProj k) ?_
  have e : MarkedPair.baseAt (dgPoints.algebra X.deRham ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1) =
      dgPoints.algebra X.deRham ≫ lift (𝟙 (DGAlgebra k)) (SSet.const (NFin.pt.{u + 1} 1)) := by
    rw [MarkedPair.baseAt, lift_whiskerRight, Category.id_comp, comp_lift, comp_const,
      Category.comp_id]
  rw [Category.assoc, ← e]
  exact h

variable (ha : ∀ x : X.obj, IsReduced (X.p.obj x) → ∀ p : PrimeSpectrum (X.p.obj x),
    ∃ (i : ι) (b : X.obj) (m : x ⟶ b), Nonempty (a i ⟶ b) ∧
      (X.p.map m).hom.toRingHom.Smooth ∧
      p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom))

include hb ha in
/-- Restriction to the chart of `b` keeps compact crystals. -/
theorem isCardinalCompact_slicePoints
    {F : (underlyingQCat (sheaves (isModuleFamily_moduleFamilyProj k).family
      (dgPoints.algebra X.deRham))).obj _⦋0⦌} (hF : SSet.IsCardinalCompact.{u} ℵ₀ F) :
    SSet.IsCardinalCompact.{u} ℵ₀ ((pullbackFunctor (isModuleFamily_moduleFamilyProj k).family
      (slicePoints X b) rfl).hom.app _ F) := by
  have hp := isModuleFamily_moduleFamilyProj k
  have := Prestack.quasicategory_dgPoints X.deRham
  obtain ⟨z, -, sq⟩ := exists_isPullback_fullSubcomplex_preimage (slicePoints X b)
    (X.reachedPoints a)
  let j := (InfinityCat.fullSubcomplex (Prestack.dgPoints X.deRham : SSet.{u + 1})
    (X.reachedPoints a)).ι
  have hj : leftFibrations j := leftFibrations_fullSubcomplex_ι _
    fun x y e ⟨i, ⟨g⟩⟩ => ⟨i, ⟨g ≫ classicalHom e⟩⟩
  have hzl : leftFibrations z :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) sq (leftFibrations_slicePoints X b)
  have := quasicategory_of_leftFibrations hj
  have hz := hasCompactUnits_slicePoints X a b hb hj
    (fun x => (vertex_mem_fullSubcomplex_iff x.1).1 x.2) sq
  obtain ⟨-, G, adj, hG, -⟩ := hz.exists_pushforward
    (fun _ _ v _ hc _ he => isCompactGenerator_unit_moduleFamily k v hc he)
    (hasPushouts_dgAlgebra k) (leftHornInclusions.rlp.comp_mem _ _ hj
      (leftFibrations_dgPointsAlgebra X.deRham)) hzl
  have hd := descends_oneProj X (f := 𝟙 _)
    (by rw [Category.id_comp]; exact descends_reachedPoints X a ha)
  rw [Category.id_comp] at hd
  have hd' := descends_oneProj X (descends_reachedPoints_preimage X a ha _
    (leftFibrations_slicePoints X b))
  have h₁ := ((isEquivalence_pullbackFunctor_of_descends hp.family rfl hd).isCardinalCompact_iff
    ℵ₀ F).2 hF
  have h₂ := adj.isCardinalCompact_app (fun K hK p c _ hc => hG K hK p c hc) h₁
  refine ((isEquivalence_pullbackFunctor_of_descends hp.family
    (square_comp sq.w (dgPoints.algebra X.deRham)) hd').isCardinalCompact_iff ℵ₀ _).1 ?_
  have h₃ := congrArg (fun φ => φ.app (op ⦋0⦌) F)
    (pullbackFunctor_square hp.family sq.w (v := dgPoints.algebra X.deRham))
  have h₄ := h₃.symm ▸ h₂
  exact h₄

omit [Quasicategory (DGAlgebra k)] in
include hb ha in
/-- **Restriction to a point keeps compact crystals.** -/
theorem isCardinalCompact_pointRestriction {F : (QCoh X.deRham : SSet.{u + 1}) _⦋0⦌}
    (hF : SSet.IsCardinalCompact.{u} ℵ₀ F) :
    SSet.IsCardinalCompact.{u} ℵ₀ ((pointRestriction X b).app _ F) := by
  have := quasicategory_dgAlgebra k
  have hp := isModuleFamily_moduleFamilyProj k
  have hq := isCoCartesianFibration_oneProj hp.family.1
  let e := 𝟙 (pointSpec b)
  have hs : schemeSlice X e ≫ slicePoints X b ≫ dgPoints.algebra X.deRham = dgPoints.algebra _ :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (dgPointsMap_pointFunctor X e).symm).trans
      (Prestack.dgPointsMap_algebra _))
  have hd : MarkedPair.Descends (oneProj (moduleFamilyProj k))
      (slicePoints X b ≫ dgPoints.algebra X.deRham) (schemeSlice X e) := by
    rw [← show sliceScheme X e ≫ dgPoints.algebra _ = slicePoints X b ≫ dgPoints.algebra X.deRham
      from sliceScheme_algebra X e]
    exact (MarkedPair.descends_of_trivialFibration hq.1
      (trivialFibrations_sliceScheme X e)).of_comp_left
        (by rw [schemeSlice_sliceScheme]; exact MarkedPair.descends_id hq.1 _)
  have h₁ := ((isEquivalence_pullbackFunctor_of_descends hp.family hs hd).isCardinalCompact_iff
    ℵ₀ _).2 (isCardinalCompact_slicePoints X a b hb ha hF)
  have key (r) (hr : r ≫ dgPoints.algebra X.deRham = dgPoints.algebra _)
      (h : schemeSlice X e ≫ slicePoints X b = r) :
      pullbackFunctor hp.family (slicePoints X b) rfl ≫
        pullbackFunctor hp.family (schemeSlice X e) hs = pullbackFunctor hp.family r hr := by
    subst h
    exact pullbackFunctor_comp _ _ _ _ _
  have h₂ := congrArg (fun φ => φ.hom.app (op ⦋0⦌) F)
    (key _ (Prestack.dgPointsMap_algebra _) (dgPointsMap_pointFunctor X e).symm)
  have h₃ := h₂ ▸ h₁
  exact h₃

end SatakeTheory.CoarseFunctor.Vanishing

end
