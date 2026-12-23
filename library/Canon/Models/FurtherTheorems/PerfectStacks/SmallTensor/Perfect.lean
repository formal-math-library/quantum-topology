import Canon.Lemmas.InfinityCat.CutBaseChange
import Canon.Lemmas.FurtherTheorems.PerfectStacks.PerfectPullback
import Canon.Lemmas.FurtherTheorems.PerfectStacks.SmallTensor.Objects
import Canon.Models.FurtherNotions.PerfectStack

/-!
# Perfect complexes on a perfect stack are small and stable

On a perfect stack the perfect complexes are the compact objects of the quasi-coherent sheaves, so
they form a small stable idempotent complete infinity-category, and pullback between them is exact.

## Main results

* `FurtherTheorems.PerfectStacks.isSmallStable_perf`
* `FurtherTheorems.PerfectStacks.isRightExact_perfPullback`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Limits InfinityCat DerivedGeometry
  DerivedGeometry.Prestack FurtherTheory.SimplicialModules

open scoped Cardinal

namespace FurtherTheorems.PerfectStacks

variable {k : Type u} [CommRing k] {X Y : Prestack k}

/-- On a perfect stack the perfect complexes are the full subcategory of the compact sheaves. -/
theorem exists_isIso_compactObjects (hY : IsPerfectQC Y) :
    ∃ θ : (deltaUnderlying 1 (associativeMonoidal (perfProj Y)) : SSet.{u + 1}) ⟶
        (InfinityCat.fullSubcomplex (QC Y) {x | SSet.IsCardinalCompact.{u} ℵ₀ x} : SSet.{u + 1}),
      IsIso θ ∧ θ ≫ (InfinityCat.fullSubcomplex _ _).ι ≫ (QC Y).ι =
        (deltaUnderlying 1 _).ι ≫ pullback.fst _ _ ≫ (perfTensor Y).ι := by
  obtain ⟨e, he⟩ : ∃ e : (deltaUnderlying 1 (associativeMonoidal (perfProj Y)) : SSet.{u + 1}) ≅
      (underlying (perfProj Y) : SSet.{u + 1}),
      e.hom ≫ (underlying (perfProj Y)).ι = (deltaUnderlying 1 _).ι ≫ pullback.fst _ _ :=
    exists_deltaUnderlying_iso_of_isPullback_cut
      (IsPullback.of_hasPullback (perfProj Y) (NDelta.cut 1))
  have hS : {x : (QC Y : SSet.{u + 1}) _⦋0⦌ | SSet.IsCardinalCompact.{u} ℵ₀ x} =
      {x | x.1 ∈ dualisableFamilies (qcMonoidal Y)} := Set.ext fun x =>
    (FurtherNotions.isCardinalCompact_iff_isDualisable hY x).trans
      (mem_dualisableFamilies_iff (C := qcMonoidal Y)).symm
  obtain ⟨θ, _, hθ⟩ : ∃ θ : (underlying (perfProj Y) : SSet.{u + 1}) ⟶
        (InfinityCat.fullSubcomplex (QC Y) {x | SSet.IsCardinalCompact.{u} ℵ₀ x} : SSet.{u + 1}),
      IsIso θ ∧ θ ≫ (InfinityCat.fullSubcomplex _ _).ι ≫ (QC Y).ι =
        (underlying (perfProj Y)).ι ≫ (perfTensor Y).ι :=
    hS ▸ exists_isIso_fibre_fullSubfamily (qcProj Y) (dualisableFamilies (qcMonoidal Y)) (NFin.pt 1)
  exact ⟨e.hom ≫ θ, inferInstance, by rw [Category.assoc, hθ, reassoc_of% he]⟩

/-- **The perfect complexes on a perfect stack form an object of `st`.** -/
theorem isSmallStable_perf (hY : IsPerfectQC Y) :
    IsSmallStable.{u} (deltaUnderlying 1 (associativeMonoidal (perfProj Y)) : SSet.{u + 1}) := by
  obtain ⟨θ, _, -⟩ := exists_isIso_compactObjects hY
  have hQ := isStableCategory_qc Y
  have := hQ.quasicategory
  have hS : {x : (QC Y : SSet.{u + 1}) _⦋0⦌ | SSet.IsCardinalCompact.{u} ℵ₀ x} = _ :=
    Set.ext fun x => (FurtherNotions.isCardinalCompact_iff_isDualisable hY x).trans
      ((FurtherNotions.isDualisable_iff_mem_perfectComplexes x).trans (vertex_mem_fullSubcomplex_iff _))
  have hC := (isStableCategory_compactObjects.{u, u + 1} hQ).1
  have h : IsSmallStable.{u} (InfinityCat.fullSubcomplex (QC Y : SSet.{u + 1})
      {x | SSet.IsCardinalCompact.{u} ℵ₀ x} : SSet.{u + 1}) :=
    ⟨hC, isIdempotentComplete_fullSubcomplex
      (fun p => hasSmallColimits_qc Y _ (fun _ => Countable.toSmall _) p)
      fun r hy => isCardinalCompact_of_retract r hy, by rw [hS]; exact hY.2.1⟩
  have := hC.quasicategory
  exact h.of_isEquivalence (isEquivalence_of_isIso (inv θ))

/-- **Pullback of perfect complexes between perfect stacks is exact.** -/
theorem isRightExact_perfPullback (hX : IsPerfectQC X) (hY : IsPerfectQC Y) (f : X ⟶ Y) :
    SSet.IsRightExact (fibreMap (perfMonoidalPullback f) (perfMonoidalPullback_proj f)
      (NDelta.corolla 1)) := by
  obtain ⟨θ, _, hθ⟩ := exists_isIso_compactObjects hX
  obtain ⟨η, _, hη⟩ := exists_isIso_compactObjects hY
  let C (Z : Prestack k) := InfinityCat.fullSubcomplex (QC Z) {x | SSet.IsCardinalCompact.{u} ℵ₀ x}
  let F := fibreMap (perfMonoidalPullback f) (perfMonoidalPullback_proj f) (NDelta.corolla 1)
  let G := fibreMap (qcPullback f) (qcPullback_proj f) (NFin.pt.{u + 1} 1)
  have hG := preservesSmallColimits_qcPullback (isCoCartesianFamily_simplicialModuleFamilyProj k)
    hasColimitsOfShape_modulesOver (fun L _ _ _ φ => exists_baseChange_preservesColimits L φ) f
  have key : (F ≫ θ) ≫ (C X).ι = η ≫ (C Y).ι ≫ G := by
    have hF : F ≫ (deltaUnderlying 1 (associativeMonoidal (perfProj X))).ι =
      (deltaUnderlying 1 (associativeMonoidal (perfProj Y))).ι ≫ perfMonoidalPullback f :=
        Subcomplex.lift_ι _ _
    have hG : G ≫ (QC X).ι = (QC Y).ι ≫ qcPullback f := Subcomplex.lift_ι _ _
    refine (cancel_mono (QC X).ι).1 ?_
    rw [Category.assoc, Category.assoc, hθ, reassoc_of% hF, perfMonoidalPullback_fst,
      Category.assoc, Category.assoc, hG, reassoc_of% hη]
  have := (isStableCategory_qc X).quasicategory
  have := (isStableCategory_qc Y).quasicategory
  have := (isSmallStable_perf hX).1.quasicategory
  have := (isSmallStable_perf hY).1.quasicategory
  have hC := isStableCategory_compactObjects.{u, u + 1} (isStableCategory_qc Y)
  have := hC.1.quasicategory
  refine (isRightExact_iff_isColimitCocone F).2 fun K _ h x hh => ?_
  have h₁ := (isRightExact_iff_isColimitCocone _).1 hC.2 K _ _
    ((isColimitCocone_comp_iso_iff η h x).2 hh)
  have h₂ := (preservesSmallColimits_iff _).1 hG K (fun _ => inferInstance) _ _ h₁
  rw [← isColimitCocone_comp_iso_iff θ]
  refine isColimitCocone_of_comp_fullSubcomplex_ι _ _ ?_
  rw [Category.assoc, Category.assoc, ← Category.assoc F, key]
  have e : (θ.app _ (F.app _ x)).1 = (η ≫ (C Y).ι ≫ G).app (Opposite.op ⦋0⦌) x :=
    congrArg (fun φ => φ.app (Opposite.op ⦋0⦌) x) key
  rw [Category.assoc, Category.assoc] at h₂
  exact e ▸ h₂

end FurtherTheorems.PerfectStacks
