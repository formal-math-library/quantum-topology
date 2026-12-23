import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.ChainUnits
import Canon.Lemmas.SatakeTheory.Existence.SmoothParts
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.ExternalFactors
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.ExternalProducts
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.JointWindow
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.ModuleWindows
import Canon.Lemmas.SatakeTheory.Existence.Values.Units.Proofs.PureTransfer

/-!
# Products of D-modules on windows

Let crystals be D-modules, each in one degree, on windows of several prestacks in groupoids, and let
an open part of the product of the windows be a window for families.  A crystal that is on the
families the product of the given ones is then the external product of the D-modules.  So its bound
at charts is the sum of those of the factors, and it has no maps to crystals with a lower bound.

## Main results

* `SatakeTheory.exists_dModuleClass_eq_prod`: external products of D-modules on open parts.
* `SatakeTheory.IsGluedWindow.nonempty_iso`: products of crystals.
* `SatakeTheory.IsGluedWindow.hasChartBound_of_reads`: bounds and maps.
-/

universe u w

open CategoryTheory Limits Simplicial SSet InfinityCat AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement LanglandsTheory LanglandsTheory.CrystalPoint
open ClassicalLanglands (dimensionLocus)
open DerivedCategory (singleFunctor)
open DerivedGeometry.ClassicalPrestack (deRhamMap dmodPullback ofFunctorMap)
open DerivedGeometry.SmoothCrystals (fromKFlat qcQuasiIso)
open LanglandsTheory.Kashiwara (zeroCrystals)

noncomputable section

namespace SatakeTheory

/-- Finite products of smooth separated schemes of finite type over a field are such. -/
theorem smoothSeparatedFiniteType_of_isLimit {k : Type u} [Field k] {ι : Type*} [Finite ι]
    {L : ι → Over (Spec (CommRingCat.of k))} {c : Fan L} (hc : IsLimit c)
    (hL : ∀ i, smoothSeparatedFiniteType k (L i)) : smoothSeparatedFiniteType k c.pt := by
  have := isMultiplicative_smooth.{u}
  have h₁ := isClosedUnderFiniteProducts_overObj (S := Spec (CommRingCat.of k)) @Smooth.{u}
  have h₂ := isClosedUnderFiniteProducts_overObj (S := Spec (CommRingCat.of k)) @IsSeparated.{u}
  have h₃ := isClosedUnderFiniteProducts_overObj (S := Spec (CommRingCat.of k)) @QuasiCompact.{u}
  exact ⟨ObjectProperty.prop_of_isLimit_fan (MorphismProperty.overObj @Smooth.{u}) hc fun i =>
    (hL i).1, ObjectProperty.prop_of_isLimit_fan (MorphismProperty.overObj @IsSeparated.{u}) hc
    fun i => (hL i).2.1, ObjectProperty.prop_of_isLimit_fan
    (MorphismProperty.overObj @QuasiCompact.{u}) hc fun i => (hL i).2.2⟩

/-- Products can be indexed in other ways. -/
def isLimitReindex {C : Type*} [Category* C] {ι κ : Type*} (e : κ ≃ ι) {L : ι → C} {Z : C}
    {pr : ∀ i, Z ⟶ L i} (hZ : IsLimit (Fan.mk Z pr)) : IsLimit (Fan.mk Z fun j => pr (e j)) :=
  Fan.IsLimit.mk _ (fun s => Fan.IsLimit.lift hZ (Equiv.piCongrLeft (fun i => s.pt ⟶ L i) e s.proj))
    (fun s j => (Fan.IsLimit.fac hZ _ _).trans
      (Equiv.piCongrLeft_apply_apply (fun i => s.pt ⟶ L i) e s.proj j))
    fun s f h => Fan.IsLimit.hom_ext hZ _ _ fun i => by
      obtain ⟨j, rfl⟩ := e.surjective i
      exact (h j).trans ((Fan.IsLimit.fac hZ _ _).trans
        (Equiv.piCongrLeft_apply_apply (fun i => s.pt ⟶ L i) e s.proj j)).symm

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

section Products

variable {k : Type u} [Field k] [CharZero k]
  [∀ X : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule X.obj)]
  {E : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory,
    DerivedCategory (DModule X.obj) ⥤ HoCrystals (schemePrestack X.obj)}
  (hloc : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory,
    (fromKFlat X.obj ⋙ DerivedCategory.Q).IsLocalization
      ((qcQuasiIso X.obj).inverseImage (fromKFlat X.obj)))
  (hp : ∀ {X Y : (smoothSeparatedFiniteType k).FullSubcategory} (f : Y ⟶ X),
    Nonempty (transferKFlat f.hom ⋙ (fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y ≅
      ((fromKFlat X.obj ⋙ DerivedCategory.Q) ⋙ E X) ⋙
        (hoFunctor.map (underlyingPullback ((schemeDeRham k).map f.hom))).toFunctor))
  (hE : TakesExternalProducts E)

include hloc hp hE

/-- **External products of D-modules on open parts of products**, by their classes. -/
theorem exists_dModuleClass_eq_prod {ι : Type*} [Fintype ι] [Nonempty ι]
    {L : ι → (smoothSeparatedFiniteType k).FullSubcategory} {M : ∀ i, DModule (L i).obj} (n : ι → ℤ)
    {U : ∀ i, (L i).obj.left.Opens} (hM : ∀ i, dModulesOff (L i) (U i) (M i)) {r : ι → ℕ}
    (hr : ∀ i, (U i : Set (L i).obj.left)ᶜ ⊆ dimensionLocus (L i).obj (r i))
    {Z : Over (Spec (CommRingCat.of k))} {pr : ∀ i, Z ⟶ (L i).obj} (hZ : IsLimit (Fan.mk Z pr))
    {W : (smoothSeparatedFiniteType k).FullSubcategory} (j : W.obj ⟶ Z) [IsOpenImmersion j.left] :
    ∃ N : DModule W.obj, dModulesOff W (⨆ i, (j ≫ pr i).left ⁻¹ᵁ U i) N ∧
      ((⨆ i, (j ≫ pr i).left ⁻¹ᵁ U i : W.obj.left.Opens) : Set W.obj.left)ᶜ ⊆
        dimensionLocus W.obj (∑ i, r i) ∧
      dModuleClass E N (∑ i, n i) =
        ∏ i, pullCrystalClass (j ≫ pr i) (dModuleClass E (M i) (n i)) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := ι))
  let e : Fin (m + 1) ≃ ι := (Fintype.equivFinOfCardEq hm).symm
  have hj : Fan.IsLimit.lift (isLimitReindex e hZ) (fun i => j ≫ pr (e i)) = j :=
    Fan.IsLimit.hom_ext (isLimitReindex e hZ) _ _ fun i => Fan.IsLimit.fac _ _ _
  have : IsOpenImmersion
      (Fan.IsLimit.lift (isLimitReindex e hZ) fun i => j ≫ pr (e i)).left := by
    rwa [hj]
  obtain ⟨N, hN, hd, hT⟩ := exists_isTensorOfCrystals_of_isOpenImmersion hloc hp hE
    (fun i => L (e i)) (fun i => M (e i)) (fun i => n (e i)) (fun i => U (e i)) (fun i => hM _)
    (fun i => r (e i)) (fun i => hr _) (W := W) (fun i => j ≫ pr (e i)) (isLimitReindex e hZ)
  rw [isTensorOfCrystals_iff] at hT
  rw [← e.iSup_comp, ← e.sum_comp, ← e.sum_comp, ← e.prod_comp]
  exact ⟨N, hN, hd, hT⟩

end Products

/-- Products of pulled back crystals pull back. -/
theorem pullbackClass_eq_prod {k : Type u} [Field k] [CharZero k] {ι : Type*} [Fintype ι]
    {Q D S : ClassicalPrestack k} {P R : ι → ClassicalPrestack k}
    {q : S.toBasedCategory ⥤ᵇ D.toBasedCategory} {r : D.toBasedCategory ⥤ᵇ Q.toBasedCategory}
    {T : ∀ i, Q.toBasedCategory ⥤ᵇ (P i).toBasedCategory}
    {T' : ∀ i, S.toBasedCategory ⥤ᵇ (R i).toBasedCategory}
    {a : ∀ i, (R i).toBasedCategory ⥤ᵇ (P i).toBasedCategory}
    (h : ∀ i, (q.comp r).comp (T i) = (T' i).comp (a i))
    {K : (QCoh Q.deRham : SSet.{u + 1}) _⦋0⦌} {J : ∀ i, (QCoh (P i).deRham : SSet.{u + 1}) _⦋0⦌}
    (hK : sheafClass K = ∏ i, pullbackClass (deRhamMap (T i)) (sheafClass (J i))) :
    pullbackClass (deRhamMap q) (sheafClass ((dmodPullback r).app _ K)) =
      ∏ i, pullbackClass (deRhamMap (T' i)) (sheafClass ((dmodPullback (a i)).app _ (J i))) := by
  refine (congrArg _ (pullbackClass_sheafClass _ K).symm).trans ?_
  rw [hK, map_prod, map_prod]
  refine Finset.prod_congr rfl fun i _ => Eq.trans ?_
    (congrArg _ (pullbackClass_sheafClass _ (J i)))
  rw [pullbackClass_pullbackClass, pullbackClass_pullbackClass, pullbackClass_pullbackClass,
    ← Hecke.deRhamMap_comp, ← Hecke.deRhamMap_comp, ← Hecke.deRhamMap_comp, h]

section Windows

variable {k : Type u} [Field k] {ι : Type} {Q : ClassicalPrestack k} {P : ι → ClassicalPrestack k}
  {β : ∀ i, (P i).baseCenter} {V : ∀ i, SchemeWindow (P i) (β i)}
  {T : ∀ i, Q.toBasedCategory ⥤ᵇ (P i).toBasedCategory}

/-- The map to the scheme for families lies over those to the schemes of the windows. -/
theorem IsGluedWindow.toScheme_comp_eq {W : Over (Spec (CommRingCat.of k))}
    {pr : ∀ i, W ⟶ (V i).scheme.obj} (h : IsGluedWindow V T pr) (i : ι) :
    h.toScheme.comp (ofFunctorMap ((Scheme.schemePoints (CommRingCat.of k)).map (pr i))) =
      (toWindow V T i).comp (V i).toScheme :=
  ClassicalPrestack.ext_of_valueAt fun b =>
    (Functor.map_id_apply ((Scheme.schemePoints (.of k)).obj (V i).scheme.obj) _ _).trans
      (h.toScheme_comp b i)

variable [CharZero k] [Fintype ι]
  [∀ X : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule X.obj)]
  {E : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory,
    DerivedCategory (DModule X.obj) ⥤ HoCrystals (schemePrestack X.obj)}

/-- The crystals of one D-module on a prestack over the scheme, by their classes. -/
theorem sheafClass_eq_pullbackClass_dModuleClass_iff {S : ClassicalPrestack k}
    {X : (smoothSeparatedFiniteType k).FullSubcategory}
    {Ψ : S.toBasedCategory ⥤ᵇ (schemePrestack X.obj).toBasedCategory}
    {F : (QCoh S.deRham : SSet.{u + 1}) _⦋0⦌} {M : DModule X.obj} {n : ℤ} :
    sheafClass F = pullbackClass (deRhamMap Ψ) (dModuleClass E M n) ↔
      Nonempty (hoObj F ≅ (hoPullback Ψ).obj ((E X).obj ((singleFunctor _ n).obj M))) := by
  obtain ⟨i⟩ := (exists_isCrystalOfModule E M n).choose_spec.nonempty_iso
  let i' := (hoPullback Ψ).mapIso i
  rw [dModuleClass, pullbackClass_sheafClass]
  exact sheafClass_eq_iff.trans ⟨fun ⟨e⟩ => ⟨e ≪≫ i'⟩, fun ⟨e⟩ => ⟨e ≪≫ i'.symm⟩⟩

variable {W : (smoothSeparatedFiniteType k).FullSubcategory} {pr : ∀ i, W.obj ⟶ (V i).scheme.obj}
  (h : IsGluedWindow V T pr) {J : ∀ i, (QCoh (P i).deRham : SSet.{u + 1}) _⦋0⦌} {n : ι → ℤ}
  {M : ∀ i, DModule (V i).scheme.obj}
  (hJ : ∀ i, Nonempty ((hoPullback (V i).toPoints).obj (hoObj (J i)) ≅
    (hoPullback (V i).toScheme).obj ((E _).obj ((singleFunctor _ (n i)).obj (M i)))))
  {N : DModule W.obj} {d : ℤ}
  (hN : dModuleClass E N d = ∏ i, pullCrystalClass (pr i) (dModuleClass E (M i) (n i)))
  {D : ClassicalPrestack k} {q : Q.toBasedCategory ⥤ᵇ D.toBasedCategory}
  {K : (QCoh D.deRham : SSet.{u + 1}) _⦋0⦌}
  (hK : pullbackClass (deRhamMap q) (sheafClass K) =
    ∏ i, pullbackClass (deRhamMap (T i)) (sheafClass (J i)))

include hJ hN hK

/-- **Products of D-modules on windows** are their external products on windows for families. -/
theorem IsGluedWindow.nonempty_iso :
    Nonempty ((hoPullback ((fromSource T fun i => (V i).roots).comp q)).obj (hoObj K) ≅
      (hoPullback h.toScheme).obj ((E W).obj ((singleFunctor _ d).obj N))) := by
  refine sheafClass_eq_pullbackClass_dModuleClass_iff.1
    ((pullbackClass_sheafClass _ K).symm.trans ?_)
  rw [hN, map_prod, Hecke.deRhamMap_comp, ← pullbackClass_pullbackClass, hK, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hi := (pullbackClass_sheafClass _ (J i)).trans
    (sheafClass_eq_pullbackClass_dModuleClass_iff.2 (hJ i))
  have h₁ := congrArg (pullbackClass (deRhamMap (toWindow V T i))) hi
  rw [pullbackClass_pullbackClass, pullbackClass_pullbackClass, ← Hecke.deRhamMap_comp,
    ← Hecke.deRhamMap_comp, ← h.toScheme_comp_eq] at h₁
  rw [pullbackClass_pullbackClass, ← Hecke.deRhamMap_comp]
  refine h₁.trans ?_
  rw [Hecke.deRhamMap_comp, ← pullbackClass_pullbackClass]
  rfl

end Windows

section Perverse

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {ι : Type} [Fintype ι] [Nonempty ι]
  {Q : ClassicalPrestack k} {P : ι → ClassicalPrestack k} {β : ∀ i, (P i).baseCenter}
  {V : ∀ i, SchemeWindow (P i) (β i)} {T : ∀ i, Q.toBasedCategory ⥤ᵇ (P i).toBasedCategory}
  (hT : IsJoint T) (hβ : ∀ i, β i * β i = 1)
  [∀ X : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule X.obj)]
  {E : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory,
    DerivedCategory (DModule X.obj) ⥤ HoCrystals (schemePrestack X.obj)}
  (hE : ∀ X, IsCrystalComparison X (E X))
  (hloc : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory,
    (fromKFlat X.obj ⋙ DerivedCategory.Q).IsLocalization
      ((qcQuasiIso X.obj).inverseImage (fromKFlat X.obj)))
  (hp : ∀ {X Y : (smoothSeparatedFiniteType k).FullSubcategory} (f : Y ⟶ X),
    Nonempty (transferKFlat f.hom ⋙ (fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y ≅
      ((fromKFlat X.obj ⋙ DerivedCategory.Q) ⋙ E X) ⋙
        (hoFunctor.map (underlyingPullback ((schemeDeRham k).map f.hom))).toFunctor))
  (hprod : TakesExternalProducts E)

include hT hβ hE hloc hp hprod

/-- **Products of D-modules on windows**, when an open part of the product of the windows is a
window for families: bounds at charts add, and there are no maps to crystals with a lower bound. -/
theorem IsGluedWindow.hasChartBound_of_reads {Z : Over (Spec (CommRingCat.of k))}
    {pr : ∀ i, Z ⟶ (V i).scheme.obj} (hZ : IsLimit (Fan.mk Z pr))
    {W : (smoothSeparatedFiniteType k).FullSubcategory} (j : W.obj ⟶ Z) [IsOpenImmersion j.left]
    (h : IsGluedWindow V T fun i => j ≫ pr i)
    {J : ∀ i, (QCoh (P i).deRham : SSet.{u + 1}) _⦋0⦌} {n : ι → ℤ}
    (hJ : ∀ i, (V i).Reads (E _) (n i) (hoObj (J i))) {D : ClassicalPrestack k}
    {q : Q.toBasedCategory ⥤ᵇ D.toBasedCategory} {K : (QCoh D.deRham : SSet.{u + 1}) _⦋0⦌}
    (hK : pullbackClass (deRhamMap q) (sheafClass K) =
      ∏ i, pullbackClass (deRhamMap (T i)) (sheafClass (J i)))
    (hcov : CoversLocus q Set.univ)
    (hq : ∀ G, Function.Injective ((hoPullback q).map : (hoObj K ⟶ G) → _))
    (hrat : ∀ a b : Q.obj, Nonempty (Q.p.obj a ≅ CommAlgCat.of k k) →
      Nonempty (q.obj a ≅ q.obj b) → Nonempty (a ≅ b)) :
    HasChartBound D (∑ i, ((V i).dim - n i)) K ∧
      ∀ N, HasChartBound D (∑ i, ((V i).dim - n i) - 1) N → Subsingleton (hoObj K ⟶ hoObj N) := by
  obtain ⟨M, hM⟩ := Classical.axiomOfChoice fun i => (hJ i).exists_iso
  obtain ⟨N, hN, hd, hNc⟩ := exists_dModuleClass_eq_prod hloc hp hprod n (fun i => (hM i).1)
    (fun i => (V i).subset_dimensionLocus) hZ j
  obtain ⟨e⟩ := h.nonempty_iso (fun i => (hM i).2) hNc hK
  have hN' : withCohomology (dModulesOff W (compl fun i => j ≫ pr i))
      ((singleFunctor _ (∑ i, n i)).obj N) :=
    (withCohomology_singleFunctor_iff (fun i _ => dModulesOff_of_mono i) _).2 hN
  have hcut (i : ι) : Kashiwara.CutOut (P i) {a | (V i).level a}
      (Kashiwara.avoiding (P i) {a | (V i).level a}) :=
    Kashiwara.cutOut_avoiding_of_isReduced (V i).level_of_hom fun a ha =>
      ((V i).cutOut a ha).imp fun t ht b φ hb => (ht b φ hb).1
  have hsupp := mem_zeroCrystals_of_sheafClass_eq_prod T (fun i => (V i).level_of_hom) hcut
    (fun i => OneLabel.mem_zeroCrystals_iff.1 (mem_zeroCrystals_of_cutOut (V i).cutOut (hcut i)
      (fun _ _ h => h) (hJ i).mem_zeroCrystals))
    ((pullbackClass_sheafClass _ K).symm.trans (hK.trans (Finset.prod_congr rfl fun i _ =>
      pullbackClass_sheafClass _ (J i))))
  have hsum : ((∑ i, (V i).dim : ℕ) : ℤ) - ∑ i, ((V i).dim - n i) = ∑ i, n i := by
    simp [Finset.sum_sub_distrib]
  refine ⟨h.hasChartBound hT hβ hd (hE W) hN' hsupp e hcov ?_, fun G hG => ?_⟩
  · rw [hsum]
    infer_instance
  · have : ((singleFunctor _ (∑ i, n i)).obj N).IsLE
        (((∑ i, (V i).dim : ℕ) : ℤ) - (∑ i, ((V i).dim - n i) - 1) - 1) := by
      rw [← sub_add, add_sub_cancel_right, hsum]
      infer_instance
    exact h.subsingleton_hom hT hβ hd (hE W) hN' hsupp e hq hrat hG

end Perverse

end SatakeTheory

end
