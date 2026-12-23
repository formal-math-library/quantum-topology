import Canon.Lemmas.LanglandsTheory.SignDescent.Proofs.PlusTrivial
import Canon.Lemmas.SatakeTheory.Existence.Signs.Proofs.NegatedCrystals
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.LocusCrystals
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.SchemeWindow
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.SupportedBounds

/-!
# Crystals seen through windows in smooth schemes

Through a window of a prestack in a smooth scheme the crystals on the prestack that the involution
negates and that vanish off the part of the window are the complexes of D-modules on the scheme with
cohomology supported in the closed subset, and bounds at smooth charts are bounds of the cohomology.

## Main definitions and results

* `SatakeTheory.negatedCrystals_hoPullback`: negated crystals and pullback.
* `SatakeTheory.negatedCrystalsOff`: negated crystals with supports.
* `SatakeTheory.SchemeWindow.isCrystalWindow`: windows in smooth schemes are windows.
-/

universe u w

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement LanglandsTheory LanglandsTheory.CrystalPoint
open DerivedGeometry.ClassicalPrestack (restrictPoints restrictPointsι elementsProj)
open LanglandsTheory.Kashiwara (zeroCrystals)

noncomputable section

namespace SatakeTheory

attribute [local instance] preadditiveCrystals

section Negated

/-- Crystals isomorphic to negated ones are negated. -/
instance {k : Type u} [Field k] [CharZero k] {A : ClassicalPrestack k}
    (c : CatCenter (HoCrystals A)) : (negatedCrystals c).IsClosedUnderIsomorphisms where
  of_iso i h := eq_neg_id_of_retract (fun f => c.naturality f) i.inv_hom_id
    (by rw [show c.app _ = -𝟙 _ from h, Preadditive.comp_neg, Category.comp_id])

variable {k : Type u} [Field k] [CharZero k] {A B : ClassicalPrestack k}
  (F : A.toBasedCategory ⥤ᵇ B.toBasedCategory) {β : A.baseCenter} {γ : B.baseCenter}
  (h : ∀ P, F.map (β.1.app P) = γ.1.app (F.obj P))
  [Quasicategory (QCoh A.deRham : SSet.{u + 1})] [Quasicategory (QCoh B.deRham : SSet.{u + 1})]
  {M : HoCrystals B}

/-- Pullback is additive. -/
instance : (hoPullback F).Additive :=
  additive_hoFunctor_map.{u} (isStableCategory_qcoh _) (isStableCategory_qcoh _)
    (isCocomplete_qcoh _) (preservesSmallColimits_underlyingPullback_field _)

include h

/-- Pullbacks of negated crystals are negated. -/
theorem negatedCrystals_hoPullback (hM : negatedCrystals (B.hoCentre γ) M) :
    negatedCrystals (A.hoCentre β) ((hoPullback F).obj M) := by
  have h₁ : (hoPullback F).map ((B.hoCentre γ).app M) =
    (A.hoCentre β).app ((hoPullback F).obj M) := sheafPullback_map_hoCentre_app F β γ h M
  have h₂ : (B.hoCentre γ).app M = -𝟙 M := hM
  refine h₁.symm.trans ?_
  rw [h₂, Functor.map_neg, CategoryTheory.Functor.map_id]

/-- A crystal is negated when its pullback is and its endomorphisms are seen there. -/
theorem negatedCrystals_of_hoPullback
    (hM : Function.Injective ((hoPullback F).map : (M ⟶ M) → _))
    (h' : negatedCrystals (A.hoCentre β) ((hoPullback F).obj M)) :
    negatedCrystals (B.hoCentre γ) M := by
  have h₁ : (hoPullback F).map ((B.hoCentre γ).app M) =
    (A.hoCentre β).app ((hoPullback F).obj M) := sheafPullback_map_hoCentre_app F β γ h M
  refine hM (h₁.trans (Eq.trans h' ?_))
  rw [Functor.map_neg, CategoryTheory.Functor.map_id]

end Negated

section FullPart

variable {C D : Type*} [Category* C] [Category* D] {R : ObjectProperty C} {G : C ⥤ D}
  (h : (R.ι ⋙ G).IsEquivalence)

include h

/-- A functor that is an equivalence on a full part is bijective on its maps. -/
theorem bijective_map_of_isEquivalence_ι_comp {M N : C} (hM : R M) (hN : R N) :
    Function.Bijective (G.map : (M ⟶ N) → _) := by
  obtain ⟨hi, hs⟩ :=
    (Functor.FullyFaithful.ofFullyFaithful (R.ι ⋙ G)).map_bijective ⟨M, hM⟩ ⟨N, hN⟩
  exact ⟨fun f g hfg => congrArg (·.hom) (hi (a₁ := R.homMk f) (a₂ := R.homMk g) hfg),
    fun φ => let ⟨f, hf⟩ := hs φ; ⟨f.hom, hf⟩⟩

/-- A functor that is an equivalence on a full part reaches all objects from there. -/
theorem exists_obj_iso_of_isEquivalence_ι_comp (K : D) : ∃ M, R M ∧ Nonempty (G.obj M ≅ K) :=
  ⟨_, ((R.ι ⋙ G).objPreimage K).property, ⟨(R.ι ⋙ G).objObjPreimageIso K⟩⟩

end FullPart

section Supported

variable {k : Type u} [Field k] [CharZero k] {P : ClassicalPrestack k}
  (c : CatCenter (HoCrystals P)) (O : Set P.obj)

/-- The negated crystals that vanish over a set of points. -/
def negatedCrystalsOff : ObjectProperty (HoCrystals P) :=
  fun Y => negatedCrystals c Y ∧ Y.as.as ∈ zeroCrystals P O

/-- Crystals isomorphic to such crystals are such. -/
theorem isClosedUnderIsomorphisms_negatedCrystalsOff :
    (negatedCrystalsOff c O).IsClosedUnderIsomorphisms where
  of_iso i h := ⟨(negatedCrystals c).prop_of_iso i h.1,
    Kashiwara.mem_zeroCrystals_of_forall_homologyVanishes _ fun y hy n =>
      forall_valueTuple_of_retract (Retract.ofIso i.symm) y (fun M => M.HomologyVanishes n)
        (fun g g' hg hN => hN.of_maps g g' hg) (homologyVanishes_of_mem_zeroCrystals h.2 hy n)⟩

end Supported

namespace SchemeWindow

variable {k : Type u} [Field k] [CharZero k] {P : ClassicalPrestack k} {β : P.baseCenter}
  (V : SchemeWindow P β) [HasDerivedCategory.{w} (DModule V.scheme.obj)]
  {E : DerivedCategory (DModule V.scheme.obj) ⥤ HoCrystals (schemePrestack V.scheme.obj)}
  (hE : IsCrystalComparison V.scheme E)

include hE

/-- Supported complexes have supported crystals. -/
theorem mem_zeroCrystals {K : DerivedCategory (DModule V.scheme.obj)}
    (hK : withCohomology (dModulesOff V.scheme V.compl) K) :
    (E.obj K).as.as ∈ zeroCrystals (schemePrestack V.scheme.obj)
      {a | Set.range a.2.left ⊆ V.compl} :=
  (hE.withCohomology_dModulesOff_iff (Iso.refl (E.obj K))).1 hK

/-- **Bounds on the double cover** are bounds of the cohomology. -/
theorem hasChartBound_source_iff [IsAlgClosed k] {K : DerivedCategory (DModule V.scheme.obj)}
    (hK : withCohomology (dModulesOff V.scheme V.compl) K)
    {G : (QCoh V.source.deRham : SSet.{u + 1}) _⦋0⦌}
    (e : hoObj G ≅ (hoPullback V.toScheme).obj (E.obj K)) (s : ℤ) :
    HasChartBound V.source s G ↔ K.IsGE (V.dim - s) := by
  rw [← hE.hasChartBound_iff (Iso.refl (E.obj K)) V.subset_dimensionLocus hK s]
  exact ⟨fun h => hasChartBound_of_pullback V.toScheme (cutOut_range V.scheme V.compl)
    V.coversLocus_toScheme (V.mem_zeroCrystals hE hK) (h.of_retract (Retract.ofIso e.symm)),
    fun h => (h.pullback V.toScheme fun _ _ hb i => V.nonempty_iso_of_toScheme hb i).of_retract
      (Retract.ofIso e)⟩

/-- **Supports on the double cover** are those of the cohomology. -/
theorem isSupportedIn_source_iff [IsAlgClosed k] {K : DerivedCategory (DModule V.scheme.obj)}
    (hK : withCohomology (dModulesOff V.scheme V.compl) K)
    {G : (QCoh V.source.deRham : SSet.{u + 1}) _⦋0⦌}
    (e : hoObj G ≅ (hoPullback V.toScheme).obj (E.obj K)) (Y : V.scheme.obj.left.Opens) :
    IsSupportedIn V.source G {b | ¬ Set.range (V.toScheme.obj b).2.left ⊆ Y} ↔
      withCohomology (dModulesOff V.scheme Y) K := by
  refine Iff.trans ⟨fun h => ?_, fun h => ?_⟩
    ((isSupportedIn_iff_vanishesOn Y).trans (hE.vanishesOn_iff (Iso.refl (E.obj K)) Y))
  · exact isSupportedIn_of_pullback V.toScheme (cutOut_range V.scheme V.compl)
      V.coversLocus_toScheme (V.mem_zeroCrystals hE hK)
      fun d z hz hav n => valueVanishes_of_retract (Retract.ofIso e.symm) (h d z hz hav n)
  · have h' := isSupportedIn_pullback V.toScheme (fun _ => hasFiniteRationalFibres_obj V.toScheme
      fun _ _ hb i => V.nonempty_iso_of_toScheme hb i)
      (Z' := {b | ¬ Set.range (V.toScheme.obj b).2.left ⊆ Y}) (fun b' b hb _ ⟨i⟩ => ?_) h
    · exact fun d z hz hav n => valueVanishes_of_retract (Retract.ofIso e) (h' d z hz hav n)
    · refine fun hY => hb ?_
      rw [left_eq_of_hom i.hom]
      exact (Set.range_comp_subset_range _ (V.toScheme.obj b').2.left).trans hY

/-- **Windows in smooth schemes are windows**: negated crystals supported in the part are complexes
of D-modules supported in the closed subset. -/
theorem isCrystalWindow [IsAlgClosed k] [Quasicategory (QCoh P.deRham : SSet.{u + 1})]
    (hβ : β * β = 1) :
    IsCrystalWindow (P.hoCentre β) (negatedCrystalsOff (P.hoCentre β) V.off)
      (hoPullback V.toPoints) (dModulesOff V.scheme V.compl) (E ⋙ hoPullback V.toScheme) V.dim := by
  have := quasicategory_qcoh (restrictPoints P V.level V.level_of_hom).deRham
  have := hE.isEquivalence
  have hπ := V.isDoubleCover.isEquivalence_negatedCrystals (by rw [← map_mul, hβ, map_one])
  let ι := restrictPointsι P V.level V.level_of_hom
  have hπι : hoPullback V.toPoints = hoPullback ι ⋙ hoPullback (elementsProj _ V.roots) :=
    (hoPullback_comp (elementsProj _ V.roots) ι).symm
  have hιs : CoversLocus ι {a | V.level a} := coversLocus_restrictPointsι V.level_of_hom
  have hιb : ∀ a b, IsReduced ((restrictPoints P V.level V.level_of_hom).p.obj b) →
      Function.Bijective (ι.map : (a ⟶ b) → _) := fun _ _ _ =>
    ⟨fun _ _ h => V.level.hom_ext h, fun f => ⟨V.level.homMk f, rfl⟩⟩
  have hneg : ∀ {M : HoCrystals P}, negatedCrystals (P.hoCentre β) M →
      negatedCrystals ((restrictPoints P V.level V.level_of_hom).hoCentre
        (restrictCentre V.level_of_hom β)) ((hoPullback ι).obj M) :=
    negatedCrystals_hoPullback ι fun _ => rfl
  have hW := cutOut_range V.scheme V.compl
  refine ⟨fun _ h => h.1, dModulesOff_of_mono,
    fun {M N} hM hN => ?_, fun {K L} hK => ?_, fun {K} hK => ?_, fun {G} hG => ?_,
    fun {G K s} hG hK e h => ?_, fun {G K s} hG hK e h => ?_⟩
  · rw [hπι]
    exact (bijective_map_of_isEquivalence_ι_comp hπ (hneg hM.1) (hneg hN)).comp
      (hιs.bijective_hoPullback_map hιb V.cutOut hM.2)
  · exact (V.coversLocus_toScheme.bijective_hoPullback_map V.bijective_map hW
      (V.mem_zeroCrystals hE hK)).comp ((Functor.FullyFaithful.ofFullyFaithful E).map_bijective K L)
  · obtain ⟨N, hN, ⟨i⟩⟩ :=
      exists_obj_iso_of_isEquivalence_ι_comp hπ ((hoPullback V.toScheme).obj (E.obj K))
    obtain ⟨M, hM, ⟨j⟩⟩ := hιs.exists_hoPullback_iso hιb V.cutOut N
    refine ⟨M, ⟨negatedCrystals_of_hoPullback (β := restrictCentre V.level_of_hom β) ι
      (fun _ => rfl) (hιs.bijective_hoPullback_map hιb V.cutOut hM).1
        ((negatedCrystals _).prop_of_iso j.symm hN), hM⟩, ⟨?_⟩⟩
    rw [hπι]
    exact (hoPullback (elementsProj _ V.roots)).mapIso j ≪≫ i
  · obtain ⟨M, hM, ⟨i⟩⟩ := V.coversLocus_toScheme.exists_hoPullback_iso V.bijective_map hW
      ((hoPullback V.toPoints).obj G)
    exact ⟨E.objPreimage M, (hE.withCohomology_dModulesOff_iff (E.objObjPreimageIso M)).2 hM,
      ⟨i.symm ≪≫ (hoPullback V.toScheme).mapIso (E.objObjPreimageIso M).symm⟩⟩
  · exact (V.hasChartBound_source_iff hE hK e s).1
      (h.pullback V.toPoints fun _ _ hb i => V.nonempty_iso_of_toPoints hb i)
  · exact hasChartBound_of_pullback V.toPoints V.cutOut V.coversLocus_toPoints hG.2
      ((V.hasChartBound_source_iff hE hK e s).2 h)

end SchemeWindow

end SatakeTheory

end
