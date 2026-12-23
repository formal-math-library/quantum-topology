import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.Bridge.Proofs.InfinityCat.PrLimits.SectionsPresentable
import Canon.Lemmas.FurtherNotions.RanRepresentations.Proofs.RanSections
import Canon.Lemmas.SSet.NerveSmall
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Cover.SectionTStructure
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.ColourDiagonals

/-!
# Sheaves over the Ran space form a presentable infinity-category

If an infinity-category consists of the coCartesian sections of a family of presentable
infinity-categories over a small diagram, with transports that preserve small colimits, it is
presentable.  So the sheaves on a prestack spread over the Ran space of a curve form a presentable
infinity-category as soon as those on the prestacks spread over the powers of the curve do.

See more: Lurie, *Higher topos theory*, Proposition 5.5.3.13.

## Main results

* `SatakeTheory.CoarseFunctor.isPresentable_of_sections`: limits of small diagrams.
* `SatakeTheory.CoarseFunctor.isPresentable_qcoh_ranSpread`: sheaves over the Ran space.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  AlgebraicGeometry
open Limits (pullback pullback.fst pullback.snd)
open DerivedGeometry InfinityCat InfinityCat.MarkedPair LanglandsStatement LanglandsTheory.RanTuples
  LanglandsSpectral FurtherNotions

noncomputable section

namespace SatakeTheory.CoarseFunctor

section

variable {I D : Type (u + 1)} [Category.{0} I] [Small.{u} I] [Category.{0} D] {G : I ⥤ D}
  {A C : SSet.{u + 1}} {q : A ⟶ nerve D} {E : I → SSet.{u + 1}}
  {V : ∀ i, E i ⟶ (fibre q (nerveEquiv.symm (G.obj i)) : SSet.{u + 1})}

/-- **The limit of a small diagram of presentable infinity-categories is presentable.** -/
theorem isPresentable_of_sections (hq : IsCoCartesianFibration q) (hV : ∀ i, IsEquivalence (V i))
    (hE : ∀ i, ∃ _ : Quasicategory (E i), InfinityCat.IsPresentable.{u} (E i))
    (hT : ∀ {i j : I} (f : i ⟶ j), ∃ T : E i ⟶ E j, SSet.PreservesSmallColimits.{u} T ∧
      Carries q (G.map f) (V i) (T ≫ V j))
    {R : C ⟶ sectionsOver q (nerveMap G)} (hR : IsEquivalence R) :
    ∃ _ : Quasicategory C, InfinityCat.IsPresentable.{u} C := by
  have := hq.1
  have sq := IsPullback.of_hasPullback q (nerveMap G)
  have hp : IsCoCartesianFibration (pullback.snd q (nerveMap G)) := hq.of_isPullback sq
  have := hp.1
  have hv (c : (nerve I) _⦋0⦌) : ∃ V' : E (nerveEquiv c) ⟶
      (fibre q ((nerveMap G).app _ c) : SSet.{u + 1}), IsEquivalence V' ∧
        V' ≫ (fibre q _).ι = V (nerveEquiv c) ≫ (fibre q _).ι := by
    have hs : (nerveMap G).app _ c = nerveEquiv.symm (G.obj (nerveEquiv c)) :=
      ComposableArrows.ext₀ rfl
    rw [hs]
    exact ⟨_, hV _, rfl⟩
  choose V' hV' hVι using hv
  have hfib (c : (nerve I) _⦋0⦌) : ∃ _ : Quasicategory
      (fibre (pullback.snd q (nerveMap G)) c : SSet.{u + 1}),
      InfinityCat.IsPresentable.{u} (fibre (pullback.snd q (nerveMap G)) c : SSet.{u + 1}) := by
    obtain ⟨_, h⟩ := hE (nerveEquiv c)
    have := (hV' c).2.1
    have h' := (hV' c).comp (isEquivalence_of_isIso_map (fibreIsoOfIsPullback sq c).inv)
    have := h'.2.1
    exact ⟨this, h'.isPresentable_iff.1 h⟩
  have hF {s t : (nerve I) _⦋0⦌} (e : Edge s t)
      (F' : (fibre (pullback.snd q (nerveMap G)) s : SSet.{u + 1}) ⟶
        fibre (pullback.snd q (nerveMap G)) t)
      (hF' : IsAssociatedFunctor (pullback.snd q (nerveMap G)) e F') :
      SSet.PreservesSmallColimits.{u} F' := by
    obtain ⟨i, rfl⟩ := nerveEquiv.symm.surjective s
    obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective t
    obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
    obtain ⟨T, hTc, hTf⟩ := hT f
    obtain ⟨F, hF, hFT⟩ := exists_isAssociatedFunctor_of_carries hq hTf
      (e := (nerve.edgeMk f).map (nerveMap G)) (nerveMap_app_mk₁ G f) (hVι (nerveEquiv.symm i))
      (hVι (nerveEquiv.symm j))
    have := (hV' (nerveEquiv.symm i)).2.1
    have := (hV' (nerveEquiv.symm j)).2.1
    obtain ⟨_, ha⟩ := hfib (nerveEquiv.symm i)
    obtain ⟨_, hb⟩ := hfib (nerveEquiv.symm j)
    exact preservesSmallColimits_of_areNaturallyEquivalent (fun L hL => hb.hasColimitsOfShape hL)
      (PresentableObj.preservesSmallColimits_comp
        (isEquivalence_of_isIso_map (fibreIsoOfIsPullback sq _).hom).preservesSmallColimits
        (PresentableObj.preservesSmallColimits_comp (preservesSmallColimits_of_square
          (hV' (nerveEquiv.symm i)) (hV' (nerveEquiv.symm j)) hFT hTc)
          (isEquivalence_of_isIso_map (fibreIsoOfIsPullback sq _).inv).preservesSmallColimits))
      (IsAssociatedFunctor.areNaturallyEquivalent hp rfl (hF.of_isPullback sq _) hF')
  obtain ⟨_, h⟩ := isPresentable_coCartesianSections_of_small
    (fun n => SSet.small_nerve_obj_of_locallySmall I n) hp hfib fun _ _ => hF
  obtain ⟨ψ, hψ, -⟩ := exists_isIso_coCartesianSections_of_isPullback sq hq
    (fst (nerve I) (Δ[0] : SSet.{u + 1}))
  let j := (MarkedPair.sectionsAt q (fst (nerve I) (Δ[0] : SSet.{u + 1}) ≫ nerveMap G)
    (stdSimplex.obj₀Equiv.symm 0)).ι
  have : IsIso j := isIso_sectionsOver_ι q (nerveMap G)
  have := quasicategory_sectionsOver (q := q) inferInstance (nerveMap G)
  have := hR.1
  have := quasicategory_of_iso (asIso ψ)
  refine ⟨hR.1, hR.isPresentable_iff.2 ?_⟩
  exact (isEquivalence_of_isIso_map (ψ ≫ inv j)).isPresentable_iff.1 h

end

open DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- **Sheaves over the Ran space form a presentable infinity-category** if those over the powers of
the curve do. -/
theorem isPresentable_qcoh_ranSpread
    (h : ∀ n : ℕ, ∃ _ : Quasicategory (QCoh (spreadPrestack X W (Labels.{u} n)) : SSet.{u + 1}),
      InfinityCat.IsPresentable.{u} (QCoh (spreadPrestack X W (Labels.{u} n)) : SSet.{u + 1})) :
    ∃ _ : Quasicategory (QCoh (ranSpread X W) : SSet.{u + 1}),
      InfinityCat.IsPresentable.{u} (QCoh (ranSpread X W) : SSet.{u + 1}) := by
  have : Small.{u} LabelSet.{u} := small_of_injective (f := LabelSet.last) fun ⟨_⟩ ⟨_⟩ h =>
    congrArg LabelSet.mk h
  exact isPresentable_of_sections (isCoCartesianFibration_representationFamily X W)
    (fun I => isEquivalence_fromSpreadSheaves X W I.last) (fun I => h I.last)
    (G := LabelSet.toColour.{u})
    (fun {I J} f => ⟨_, preservesSmallColimits_underlyingPullback_field _,
      carries_spreadDiagonal (φ := fun i : Labels.{u} I.last => .up (f.1 i.down)) rfl
        (fun _ => rfl) (V := 𝟙 _) (areNaturallyEquivalent_refl _)⟩)
    (isEquivalence_ranSections X W)

end SatakeTheory.CoarseFunctor
