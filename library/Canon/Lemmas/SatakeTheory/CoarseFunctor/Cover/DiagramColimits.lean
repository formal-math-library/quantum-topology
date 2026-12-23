import Canon.Lemmas.ComplementaryLemmas.SectionsTStructure
import Canon.Lemmas.FurtherTheory.RelativeTensor.Universal
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Colimits

/-!
# Colimits of sections over a diagram

Let a family of stable infinity-categories with small colimits be given over a diagram, with
transports that preserve small colimits.  Its coCartesian sections form a stable infinity-category
with small colimits.  These are computed member by member, so a functor to the sections preserves
small colimits as soon as its values do.

## Main results

* `SatakeTheory.CoarseFunctor.isStableCategory_sectionsOver`,
  `SatakeTheory.CoarseFunctor.isCocomplete_sectionsOver`,
  `SatakeTheory.CoarseFunctor.preservesSmallColimits_of_values`: sections over a map to the base.
* `SatakeTheory.CoarseFunctor.exists_isAssociatedFunctor_nerveMap`: the transports of a diagram.
* `SatakeTheory.CoarseFunctor.preservesSmallColimits_of_members`: functors to sections over a diagram.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open Limits (pullback pullback.fst pullback.snd)
open InfinityCat InfinityCat.MarkedPair

namespace SatakeTheory.CoarseFunctor

section

variable {X S K L : SSet.{u}} [Quasicategory S] [Quasicategory K] {q : X ⟶ S} {v : K ⟶ S}

omit [Quasicategory S] in
/-- **Sections over a map** have the colimits of the fibres over its values that the transports
preserve, computed value by value. -/
theorem hasColimitsOfShape_sectionsOver_of_values (hq : IsCoCartesianFibration q)
    (hcol : ∀ c, HasColimitsOfShape L (fibre q (v.app _ c) : SSet.{u}))
    (hF : ∀ {c d : K _⦋0⦌} (f : Edge c d), ∃ F, IsAssociatedFunctor q (f.map v) F ∧
      PreservesColimitsOfShape L F) :
    HasColimitsOfShape L (sectionsOver q v) ∧
      ∀ c, PreservesColimitsOfShape L (sectionsOverValue q v c) := by
  have sq : IsPullback (pullback.fst q v) (pullback.snd q v) q v := IsPullback.of_hasPullback q v
  set p := pullback.snd q v
  have hp : IsCoCartesianFibration p := hq.of_isPullback sq
  have hcol' (c : K _⦋0⦌) : HasColimitsOfShape L (fibre p c : SSet.{u}) :=
    (hcol c).of_iso (fibreIsoOfIsPullback sq c).symm
  have hF' {c d : K _⦋0⦌} (f : Edge c d) : ∃ F, IsAssociatedFunctor p f F ∧
      PreservesColimitsOfShape L F :=
    let ⟨_, hF, hL⟩ := hF f
    ⟨_, hF.of_isPullback sq f, hL.iso_comp_iso _ (fibreIsoOfIsPullback sq d).symm⟩
  obtain ⟨i, hi⟩ : ∃ i : K ⟶ K, i = 𝟙 K := ⟨_, rfl⟩
  have hiv : i ≫ v = v := by rw [hi, Category.id_comp]
  choose e he using fun c => exists_fibre_iso_of_isPullback sq
    (s := i.app _ c) (v := v.app _ c) (by rw [hi]; rfl)
  obtain ⟨F, hFi, hFf⟩ : ∃ F : sectionsOver p i ⟶ sectionsOver q v, IsIso F ∧
      K ◁ F ≫ MarkedPair.sectionFamily q (fst K Δ[0] ≫ v) (stdSimplex.obj₀Equiv.symm 0) =
        MarkedPair.sectionFamily p (fst K Δ[0] ≫ i) (stdSimplex.obj₀Equiv.symm 0) ≫
          pullback.fst q v := by
    have h := exists_isIso_sectionsOver_of_isPullback sq hq i
    rwa [hiv] at h
  have hval (c) : sectionsOverValue p i c ≫ (e c).hom = F ≫ sectionsOverValue q v c := by
    rw [← cancel_mono (fibre q (v.app _ c)).ι, Category.assoc, Category.assoc, he,
      ← Category.assoc, sectionsOverValue, sectionsOverValue, Subcomplex.lift_ι,
      Subcomplex.lift_ι, Category.assoc]
    refine (congrArg (_ ≫ ·) hFf.symm).trans ?_
    simp only [← Category.assoc]
    refine congrArg (· ≫ _) ?_
    rw [lift_whiskerLeft, comp_lift, comp_const, Category.id_comp, Category.comp_id]
  refine ⟨(hasColimitsOfShape_sectionsOver hp hcol' hF' i).of_iso (asIso F), fun c => ?_⟩
  have h : PreservesColimitsOfShape L (sectionsOverValue p i c) := fun g x hg =>
    (isColimitCocone_sectionsOver_iff hp hcol' hF' hg.1).1 hg c
  have h' := h.iso_comp_iso (asIso F).symm (e c)
  rwa [hval, Iso.symm_hom, asIso_inv, IsIso.inv_hom_id_assoc] at h'

variable (hq : IsCoCartesianFibration q)
  (hF : ∀ {c d : K _⦋0⦌} (f : Edge c d), ∃ F, IsAssociatedFunctor q (f.map v) F ∧
    SSet.PreservesSmallColimits.{w} F)

include hq hF

/-- **Sections with stable fibres** form a stable infinity-category. -/
theorem isStableCategory_sectionsOver
    (hst : ∀ c, IsStableCategory (fibre q (v.app _ c) : SSet.{u})) :
    IsStableCategory (sectionsOver q v) := by
  have := hq.1
  refine (isTStructure_sectionsOver hq (fun c => ComplementaryLemmas.isTStructure_zeros (hst c))
    fun {c d} f => ?_).isStableCategory
  obtain ⟨F, hFa, hFc⟩ := hF f
  have h0 := fun x => isZeroVertex_app_of_preservesSmallColimits hFc (hst d).exists_zero (x := x)
  refine ⟨F, hFa, (preservesSmallColimits_iff _).1 hFc _ fun n => ?_, h0, h0, fun _ _ => trivial⟩
  have : Finite ((Λ[2, 0] : SSet.{u}).obj n) := Subtype.finite
  exact Countable.toSmall _

variable (hc : ∀ c, SSet.IsCocomplete.{w} (fibre q (v.app _ c) : SSet.{u}))

include hc

omit [Quasicategory S] in
/-- **Sections with cocomplete fibres** form a cocomplete infinity-category, and their values
preserve small colimits. -/
theorem isCocomplete_sectionsOver : SSet.IsCocomplete.{w} (sectionsOver q v) ∧
    ∀ c, SSet.PreservesSmallColimits.{w} (sectionsOverValue q v c) := by
  have := hq.1
  have := quasicategory_sectionsOver hq.1 v
  have h (L : SSet.{u}) (hL : ∀ n, Small.{w} (L.obj n)) :=
    hasColimitsOfShape_sectionsOver_of_values (L := L) hq
      (fun c => hasColimitsOfShape_of_isCocomplete (hc c) hL) fun f =>
        let ⟨F, hFa, hFc⟩ := hF f
        ⟨F, hFa, (preservesSmallColimits_iff F).1 hFc L hL⟩
  exact ⟨FurtherTheory.hasSmallColimits_of_hasColimitsOfShape fun L hL => (h L hL).1,
    fun c => (preservesSmallColimits_iff _).2 fun L hL => (h L hL).2 c⟩

/-- **A functor to sections preserves small colimits** as soon as its values do. -/
theorem preservesSmallColimits_of_values {C : SSet.{u}} [Quasicategory C]
    {R : C ⟶ sectionsOver q v}
    (hR : ∀ c, SSet.PreservesSmallColimits.{w} (R ≫ sectionsOverValue q v c)) :
    SSet.PreservesSmallColimits.{w} R := by
  have := hq.1
  have := quasicategory_sectionsOver hq.1 v
  obtain ⟨h, hv⟩ := isCocomplete_sectionsOver hq hF hc
  exact preservesSmallColimits_of_jointlyConservative (fun c => sectionsOverValue q v c)
    (fun e => isInvertibleEdge_sectionsOver hq.1 e) h hv hR

end

variable {I D : Type u} [Category.{0} I] [Category.{0} D] {G : I ⥤ D} {A : SSet.{u}}
  {q : A ⟶ nerve D}

/-- The fibre of a family at a member of a diagram is its fibre over the vertex of the nerve. -/
theorem exists_isEquivalence_fibre_nerveMap (q : A ⟶ nerve D) [InnerFibration q] (G : I ⥤ D)
    (c : (nerve I) _⦋0⦌) : ∃ V : (fibre q (nerveEquiv.symm (G.obj (nerveEquiv c))) : SSet.{u}) ⟶
      fibre q ((nerveMap G).app _ c), IsEquivalence V ∧ V ≫ (fibre q _).ι = (fibre q _).ι := by
  have hs : (nerveMap G).app _ c = nerveEquiv.symm (G.obj (nerveEquiv c)) :=
    ComposableArrows.ext₀ rfl
  rw [hs]
  have := quasicategory_fibre q (nerveEquiv.symm (G.obj (nerveEquiv c)))
  exact ⟨𝟙 _, isEquivalence_of_isIso _, Category.id_comp _⟩

variable (hq : IsCoCartesianFibration q)
  (hT : ∀ {i j : I} (f : i ⟶ j), ∃ T, SSet.PreservesSmallColimits.{w} T ∧
    Carries q (G.map f) (𝟙 _) T)

include hq hT

/-- **The transports of a diagram** are those of the family over its nerve. -/
theorem exists_isAssociatedFunctor_nerveMap {c d : (nerve I) _⦋0⦌} (e : Edge c d) :
    ∃ F, IsAssociatedFunctor q (e.map (nerveMap G)) F ∧ SSet.PreservesSmallColimits.{w} F := by
  have := hq.1
  obtain ⟨i, rfl⟩ := nerveEquiv.symm.surjective c
  obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective d
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
  obtain ⟨T, hTc, hTf⟩ := hT f
  obtain ⟨V, hVe, hV⟩ := exists_isEquivalence_fibre_nerveMap q G (nerveEquiv.symm i)
  obtain ⟨W, hWe, hW⟩ := exists_isEquivalence_fibre_nerveMap q G (nerveEquiv.symm j)
  obtain ⟨F, hF, hFT⟩ := exists_isAssociatedFunctor_of_carries hq (W := 𝟙 _)
    ((congrArg (Carries q (G.map f) (𝟙 _)) (Category.comp_id T)).mpr hTf)
    (e := (nerve.edgeMk f).map (nerveMap G)) (nerveMap_app_mk₁ G f)
    (hV.trans (Category.id_comp _).symm) (hW.trans (Category.id_comp _).symm)
  exact ⟨F, hF, preservesSmallColimits_of_square hVe hWe hFT hTc⟩

/-- **Sections over a diagram of stable infinity-categories** form one. -/
theorem isStableCategory_sectionsOver_nerveMap
    (hst : ∀ i, IsStableCategory (fibre q (nerveEquiv.symm (G.obj i)) : SSet.{u})) :
    IsStableCategory (sectionsOver q (nerveMap G)) :=
  have := hq.1
  isStableCategory_sectionsOver hq (exists_isAssociatedFunctor_nerveMap hq hT) fun c =>
    let ⟨_, hV, _⟩ := exists_isEquivalence_fibre_nerveMap q G c
    have := hV.1
    have := hV.2.1
    isStableCategory_of_isEquivalence hV (hst _)

variable (hc : ∀ i, SSet.IsCocomplete.{w} (fibre q (nerveEquiv.symm (G.obj i)) : SSet.{u}))

include hc

/-- **Sections over a diagram of cocomplete infinity-categories** form one. -/
theorem isCocomplete_sectionsOver_nerveMap :
    SSet.IsCocomplete.{w} (sectionsOver q (nerveMap G)) :=
  have := hq.1
  (isCocomplete_sectionsOver hq (exists_isAssociatedFunctor_nerveMap hq hT) fun c =>
    let ⟨_, hV, _⟩ := exists_isEquivalence_fibre_nerveMap q G c
    FurtherTheory.hasSmallColimits_of_isEquivalence hV (hc _)).1

/-- **A functor to sections over a diagram preserves small colimits** if all its members do. -/
theorem preservesSmallColimits_of_members {C : SSet.{u}} [Quasicategory C]
    {R : C ⟶ sectionsOver q (nerveMap G)}
    {ρ : ∀ i, C ⟶ (fibre q (nerveEquiv.symm (G.obj i)) : SSet.{u})}
    (hρ : ∀ i, lift (SSet.const (nerveEquiv.symm i)) R ≫ familyOver q (nerveMap G) =
      ρ i ≫ (fibre q _).ι)
    (h : ∀ i, SSet.PreservesSmallColimits.{w} (ρ i)) : SSet.PreservesSmallColimits.{w} R := by
  have := hq.1
  refine preservesSmallColimits_of_values hq (exists_isAssociatedFunctor_nerveMap hq hT)
    (fun c => ?_) fun c => ?_
  · obtain ⟨_, hV, _⟩ := exists_isEquivalence_fibre_nerveMap q G c
    exact FurtherTheory.hasSmallColimits_of_isEquivalence hV (hc _)
  · obtain ⟨V, hV, hVι⟩ := exists_isEquivalence_fibre_nerveMap q G c
    have h₁ := (congrArg (fun c => lift (SSet.const c) R ≫ familyOver q (nerveMap G))
      (nerveEquiv.symm_apply_apply c)).symm.trans (hρ (nerveEquiv c))
    have e : R ≫ sectionsOverValue q (nerveMap G) c = ρ (nerveEquiv c) ≫ V := by
      rw [← cancel_mono (fibre q _).ι, comp_sectionsOverValue_ι, h₁, Category.assoc, hVι]
    have := hV.1
    have := hV.2.1
    rw [e]
    exact PresentableObj.preservesSmallColimits_comp (h _) hV.preservesSmallColimits

end SatakeTheory.CoarseFunctor
