import Canon.Lemmas.LanglandsSpectral.SL.Proofs.KernelExtendable
import Canon.Lemmas.MainEquivalence.HorizontalSections.SectionsChange
import Canon.Lemmas.MainEquivalence.HorizontalSections.SectionsPrestack
import Canon.Lemmas.MainEquivalence.HorizontalSections.TimesSquares

/-!
# Functions on sections near finite subsets extend along enlargements

Sections near a finite subset of the curve restrict to sections near a smaller one.  So the
functions on them extend along enlargements of finite subsets.

## Main results

* `MainEquivalence.isExtendableSheaf_ranSections`.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory
open DerivedGeometry LanglandsStatement LanglandsSpectral InfinityCat

noncomputable section

namespace MainEquivalence

section

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k))) (S : Prestack k)
  {N : CommAlgCat.{u} k ⥤ Type u} (α β : N ⟶ finiteSubsets (Prestack.algebraPoints X))
  (h : ∀ R n, (α.app R n).1 ⊆ (β.app R n).1)

/-- The incidence along a family, times the base. -/
theorem isPullback_incidenceBase :
    IsPullback (Prestack.Hom.points ((timesDeRham S).map (markedAlongMap X α)))
      (Prestack.Hom.points ((timesDeRham S).map ((markedAlong X α).ι ≫ FunctorToTypes.prod.fst)))
      (Prestack.Hom.points (incidenceBase X S)) (Prestack.Hom.points ((timesDeRham S).map α)) :=
  isPullback_timesDeRham S (isPullback_markedAlongMap X α)

/-- The inclusion of the graphs of the smaller family in those of the larger, times the base. -/
def incidenceEnlarge : pullback (Prestack.Hom.points (incidenceBase X S))
      (Prestack.Hom.points ((timesDeRham S).map α)) ⟶
    (Prestack.prod S ((functorDeRham k).obj (markedInGraphs X).toFunctor)).points :=
  (isPullback_incidenceBase X S α).isoPullback.inv ≫ Prestack.Hom.points
    ((timesDeRham S).map (Subfunctor.homOfLe (markedAlong_le X α β h) ≫ markedAlongMap X β))

/-- The inclusion lies over the larger family. -/
theorem incidenceEnlarge_base :
    incidenceEnlarge X S α β h ≫ Prestack.Hom.points (incidenceBase X S) =
      pullback.snd _ _ ≫ Prestack.Hom.points ((timesDeRham S).map β) := by
  refine (Category.assoc _ _ _).trans ((Iso.inv_comp_eq _).2 ?_)
  refine Eq.trans ?_ ((congrArg (· ≫ _)
    (isPullback_incidenceBase X S α).isoPullback_hom_snd).symm.trans (Category.assoc _ _ _))
  exact congrArg Prestack.Hom.points (((timesDeRham S).map_comp _ _).symm.trans
    ((congrArg (timesDeRham S).map (by ext R p; rfl :
      (Subfunctor.homOfLe (markedAlong_le X α β h) ≫ markedAlongMap X β) ≫
          (markedInGraphs X).ι ≫ FunctorToTypes.prod.fst =
        ((markedAlong X α).ι ≫ FunctorToTypes.prod.fst) ≫ β)).trans
      ((timesDeRham S).map_comp _ _)))

/-- The inclusion keeps the point of the curve. -/
theorem incidenceEnlarge_times :
    incidenceEnlarge X S α β h ≫ Prestack.Hom.points (incidenceTimes X S) =
      pullback.fst _ _ ≫ Prestack.Hom.points (incidenceTimes X S) := by
  refine (Category.assoc _ _ _).trans ((Iso.inv_comp_eq _).2 ?_)
  refine Eq.trans ?_ ((congrArg (· ≫ _)
    (isPullback_incidenceBase X S α).isoPullback_hom_fst).symm.trans (Category.assoc _ _ _))
  exact congrArg Prestack.Hom.points (((timesDeRham S).map_comp _ (incidenceMark X)).symm.trans
    ((congrArg (timesDeRham S).map (by ext R p; rfl :
      (Subfunctor.homOfLe (markedAlong_le X α β h) ≫ markedAlongMap X β) ≫ incidenceMark X =
        markedAlongMap X α ≫ incidenceMark X)).trans
      ((timesDeRham S).map_comp _ (incidenceMark X))))

/-- Products with families of finite subsets have unique lifts from the first vertex. -/
theorem isDiscreteLeftFibration_timesFamily :
    IsDiscreteLeftFibration (Prestack.Hom.points ((timesDeRham S).map α)) :=
  (isDiscreteLeftFibration_familyMap X α).of_isPullback
    (isPullback_prodSnd S ((functorDeRham k).map α))

/-- The inclusion is trivial where the two families agree. -/
theorem section_incidenceEnlarge (e : finiteSubsets (Prestack.algebraPoints X) ⟶ N)
    (hα : e ≫ α = 𝟙 _) (hβ : e ≫ β = 𝟙 _) (w) :
    pullback.lift (𝟙 _) (Prestack.Hom.points (incidenceBase X S) ≫
        Prestack.Hom.points ((timesDeRham S).map e)) w ≫ incidenceEnlarge X S α β h = 𝟙 _ := by
  let ε : (markedInGraphs X).toFunctor ⟶ (markedAlong X α).toFunctor :=
    { app R := ↾fun p => ⟨(e.app R p.1.1, p.1.2), by
        change (α.app R (e.app R p.1.1), p.1.2) ∈ (markedInGraphs X).obj R
        rw [show α.app R (e.app R p.1.1) = p.1.1 from
          ConcreteCategory.congr_hom (NatTrans.congr_app hα R) p.1.1]
        exact p.2⟩
      naturality R R' f := by
        ext p
        refine Subtype.ext (Prod.ext ?_ ?_)
        · exact NatTrans.naturality_apply e f p.1.1
        · rfl }
  have hεα : ε ≫ markedAlongMap X α = 𝟙 _ := NatTrans.ext (funext fun R =>
    ConcreteCategory.hom_ext _ _ fun p =>
      Subtype.ext (Prod.ext (by exact ConcreteCategory.congr_hom (NatTrans.congr_app hα R) p.1.1)
        (by rfl)))
  have hεβ : ε ≫ Subfunctor.homOfLe (markedAlong_le X α β h) ≫ markedAlongMap X β = 𝟙 _ :=
    NatTrans.ext (funext fun R => ConcreteCategory.hom_ext _ _ fun p =>
      Subtype.ext (Prod.ext (by exact ConcreteCategory.congr_hom (NatTrans.congr_app hβ R) p.1.1)
        (by rfl)))
  have hε : pullback.lift (𝟙 _) (Prestack.Hom.points (incidenceBase X S) ≫
      Prestack.Hom.points ((timesDeRham S).map e)) w = Prestack.Hom.points ((timesDeRham S).map ε) ≫
        (isPullback_incidenceBase X S α).isoPullback.hom := by
    refine pullback.hom_ext ?_ ?_
    · refine (pullback.lift_fst _ _ _).trans ?_
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
        (isPullback_incidenceBase X S α).isoPullback_hom_fst)).symm
      exact (congrArg Prestack.Hom.points (((timesDeRham S).map_comp ε _).symm.trans
        ((congrArg (timesDeRham S).map hεα).trans ((timesDeRham S).map_id _)))).symm
    · refine (pullback.lift_snd _ _ _).trans ?_
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
        (isPullback_incidenceBase X S α).isoPullback_hom_snd)).symm
      exact congrArg Prestack.Hom.points (((timesDeRham S).map_comp _ _).symm.trans
        ((congrArg (timesDeRham S).map (by ext R p; rfl :
          ((markedInGraphs X).ι ≫ FunctorToTypes.prod.fst) ≫ e =
            ε ≫ (markedAlong X α).ι ≫ FunctorToTypes.prod.fst)).trans
          ((timesDeRham S).map_comp _ _)))
  rw [hε]
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (Iso.hom_inv_id_assoc (isPullback_incidenceBase X S α).isoPullback _)).trans ?_)
  exact congrArg Prestack.Hom.points (((timesDeRham S).map_comp ε _).symm.trans
    ((congrArg (timesDeRham S).map hεβ).trans ((timesDeRham S).map_id _)))

end

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k)))
  {S E : Prestack k} (q : E ⟶ Prestack.prod S (schemeDeRham X))
  (hq : SSet.leftFibrations (Prestack.Hom.points q))

/-- **Functions on sections near finite subsets extend along enlargements.** -/
theorem isExtendableSheaf_ranSections
    (ha : IsAffineMorphism (Prestack.Hom.points (ranSectionsBase X q hq)))
    {R : sheafColours (ranSections X q hq) ⥤ sheafColours (Prestack.prod S (Prestack.ranSpace X))}
    (adj : colourPullback (ranSectionsBase X q hq) ⊣ R) :
    IsExtendableSheaf (ranEnlargements S X) (R.obj (𝟙_ _)) := by
  let A := Prestack.algebraPoints X
  let r := ranSectionsBase X q hq
  let E := ranEnlargements S X
  have hr : SSet.leftFibrations (Prestack.Hom.points r) := leftFibrations_sectionsBase _ _ q hq
  let hle : ∀ T n, ((subsetSrc A).app T n).1 ⊆ ((subsetTgt A).app T n).1 := fun _ n => n.2
  let χ₀ := relativeSections.change (p := Prestack.Hom.points q)
    (isDiscreteLeftFibration_timesFamily X S (subsetSrc A))
    (incidenceEnlarge X S (subsetSrc A) (subsetTgt A) hle)
    (incidenceEnlarge_base X S _ _ hle) (incidenceEnlarge_times X S _ _ hle)
  let ZM : Prestack k := ⟨Over.mk (pullback.snd (Prestack.Hom.points r)
    (Prestack.Hom.points E.tgt) ≫ E.enlarged.proj), MorphismProperty.comp_mem
      (W := SSet.leftHornInclusions.rlp) _ _
      (MorphismProperty.pullback_snd (P := SSet.leftHornInclusions.rlp) _ _ hr)
      E.enlarged.property⟩
  have ht : pullback.fst (Prestack.Hom.points r) (Prestack.Hom.points E.tgt) ≫
      (ranSections X q hq).proj = pullback.snd _ _ ≫ E.enlarged.proj := by
    rw [← Prestack.Hom.points_proj r, ← Prestack.Hom.points_proj E.tgt, ← Category.assoc,
      ← Category.assoc, pullback.condition]
  have hχ : χ₀.left ≫ Prestack.Hom.points r =
      pullback.snd (Prestack.Hom.points r) (Prestack.Hom.points E.tgt) ≫
        Prestack.Hom.points E.src :=
    Over.w χ₀
  have hχ' : χ₀.left ≫ (ranSections X q hq).proj = pullback.snd _ _ ≫ E.enlarged.proj := by
    refine (congrArg (χ₀.left ≫ ·) (Prestack.Hom.points_proj r).symm).trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hχ).trans ?_)
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Prestack.Hom.points_proj E.src))
  have he : Prestack.Hom.points E.trivial ≫ Prestack.Hom.points E.tgt = 𝟙 _ :=
    congrArg Prestack.Hom.points E.trivial_tgt
  have he' : Prestack.Hom.points E.trivial ≫ Prestack.Hom.points E.src = 𝟙 _ :=
    congrArg Prestack.Hom.points E.trivial_src
  let t : ZM ⟶ ranSections X q hq := ObjectProperty.homMk (Over.homMk (pullback.fst _ _) ht)
  let rM : ZM ⟶ E.enlarged := ObjectProperty.homMk (Over.homMk (pullback.snd _ _) rfl)
  let χ : ZM ⟶ ranSections X q hq := ObjectProperty.homMk (Over.homMk χ₀.left hχ')
  let s₀ : (ranSections X q hq).points ⟶ pullback (Prestack.Hom.points r)
      (Prestack.Hom.points E.tgt) := pullback.lift (𝟙 _) (Prestack.Hom.points r ≫
        Prestack.Hom.points E.trivial)
          (by rw [Category.assoc, he, Category.id_comp, Category.comp_id])
  let s : ranSections X q hq ⟶ ZM := ObjectProperty.homMk (Over.homMk s₀ (by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ E.enlarged.proj)
      (pullback.lift_snd _ _ _)).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (Prestack.Hom.points_proj E.trivial)).trans ?_)))
    exact Prestack.Hom.points_proj r))
  refine isExtendableSheaf_pushforward E r hr ha (t := t) (χ := χ) (rM := rM)
    (IsPullback.of_hasPullback _ _) ?_ (s := s) ?_ ?_ ?_ adj
  · exact ObjectProperty.hom_ext _ (Over.OverMorphism.ext hχ)
  · exact ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.lift_snd _ _ _))
  · exact ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.lift_fst _ _ _))
  · exact ObjectProperty.hom_ext _ (Over.OverMorphism.ext (relativeSections.section_change
      (p := Prestack.Hom.points q) (isDiscreteLeftFibration_timesFamily X S (subsetSrc A))
      (incidenceEnlarge X S (subsetSrc A) (subsetTgt A) hle) (incidenceEnlarge_base X S _ _ hle)
      (incidenceEnlarge_times X S _ _ hle) (Prestack.Hom.points E.trivial) he' he
      (section_incidenceEnlarge X S (subsetSrc A) (subsetTgt A) hle (subsetTrivial A) rfl rfl _)))

end MainEquivalence

end
