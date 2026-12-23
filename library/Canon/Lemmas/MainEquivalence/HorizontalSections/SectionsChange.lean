import Canon.Lemmas.LanglandsSpectral.SL.RelativeSections
import Canon.Lemmas.LanglandsSpectral.SL.SectionsChange

/-!
# Restriction of relative sections along enlargements

Let `z : Γ ⟶ K` be a family over `K` and `s`, `t` two maps to `K`, `s` with unique lifts from the
first vertex, with a map of the family at `s` into the one at `t` that keeps the points of `Y`.
Sections at `t` of a left fibration over `Y` then restrict to sections at `s`, trivially where the
two maps agree.

## Main definitions and results

* `LanglandsSpectral.relativeSections.change`: restriction.
* `LanglandsSpectral.relativeSections.section_change`: it is trivial on trivial enlargements.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open InfinityCat SSet.ArrowRetraction

noncomputable section

namespace LanglandsSpectral.relativeSections

variable {K K' Γ Y P : SSet.{u}} {z : Γ ⟶ K} {g : Γ ⟶ Y} {p : P ⟶ Y} {s t : K' ⟶ K}
  (hs : IsDiscreteLeftFibration s) (j : pullback z s ⟶ Γ) (hj : j ≫ z = pullback.snd _ _ ≫ t)
  (hg : j ≫ g = pullback.fst _ _ ≫ g)

/-- The triples at `s` as triples at `t`. -/
abbrev changeTriples {T : SSet.{u}} (σ : T ⟶ K') :
    arrowTriples (σ ≫ s) z ⟶ arrowTriples (σ ≫ t) z :=
  mappingFibration.changeTriples (N := Over.mk z) hs j hj σ

include hg in
/-- The values at `t` lie over those at `s`. -/
theorem changeTriples_value {T : SSet.{u}} (σ : T ⟶ K')
    (f : Over.mk (σ ≫ t) ⟶ relativeSections z g p) :
    (changeTriples hs j hj σ ≫ value (T := Over.mk (σ ≫ t)) f) ≫ p =
      tripleEnd (σ ≫ s) z ≫ g := by
  have h : changeTriples hs j hj σ ≫ tripleEnd (σ ≫ t) z = _ := triplesLift_end _ _ _ _ _ _ _
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (value_comp f)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g) h).trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hg).trans (pullback.lift_fst_assoc _ _ _ _))

/-- The sections at `t`, as a family of sections. -/
abbrev sectionsAlong (t : K' ⟶ K) : Over.mk (pullback.snd (relativeSections z g p).hom t ≫ t) ⟶
    relativeSections z g p :=
  Over.homMk (pullback.fst _ _) pullback.condition

/-- Restriction of sections at `t` to sections at `s`. -/
def change : Over.mk (pullback.snd (relativeSections z g p).hom t ≫ s) ⟶ relativeSections z g p :=
  lift (Over.mk (pullback.snd (relativeSections z g p).hom t ≫ s))
    (changeTriples hs j hj (pullback.snd (relativeSections z g p).hom t) ≫
      value (T := Over.mk (pullback.snd (relativeSections z g p).hom t ≫ t)) (sectionsAlong t))
    (changeTriples_value hs j hj hg (pullback.snd (relativeSections z g p).hom t)
      (sectionsAlong t))

/-- Along a common section of the two maps triples do not change. -/
theorem arrowTriplesMap_changeTriples_section {T : SSet.{u}} (τ : T ⟶ K) (e : K ⟶ K')
    (hes : e ≫ s = 𝟙 K) (het : e ≫ t = 𝟙 K)
    (hje : pullback.lift (𝟙 Γ) (z ≫ e)
      (by rw [Category.assoc, hes, Category.comp_id, Category.id_comp]) ≫ j = 𝟙 _)
    (hs' : 𝟙 T ≫ (τ ≫ e) ≫ s = τ) (ht' : 𝟙 T ≫ (τ ≫ e) ≫ t = τ) :
    arrowTriplesMap (𝟙 T) hs' z ≫ changeTriples hs j hj (τ ≫ e) =
      arrowTriplesMap (𝟙 T) ht' z := by
  have ha : arrowTriplesMap (𝟙 T) hs' z ≫ mappingFibration.changeArrow (N := Over.mk z) hs (τ ≫ e) =
      tripleArrow τ z ≫ (ihom (Δ[1] : SSet.{u})).map e := by
    refine hs.arrows_hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (mappingFibration.changeArrow_source hs (τ ≫ e))).trans ?_)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ τ ≫ e)
        (arrowTriplesMap_point _ _ _)).trans ?_)
      rw [Category.comp_id]
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans
        (congrArg (tripleArrow τ z ≫ ·) (InfinityCat.mappingFibration.map_arrowSource e))).symm
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e)
        (triplePoint_comp τ z)).trans (Category.assoc _ _ _))
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (mappingFibration.changeArrow_map hs (τ ≫ e))).trans ?_)
      refine (arrowTriplesMap_arrow _ _ _).trans ?_
      rw [Category.assoc, ← Functor.map_comp, hes]
      exact ((congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)).symm
  refine triples_ext ?_ ?_ ?_
  · refine (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (triplesLift_point _ _ _ _ _ _ _)).trans ?_)
    exact (arrowTriplesMap_point _ _ _).trans (arrowTriplesMap_point _ _ _).symm
  · refine (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (triplesLift_arrow _ _ _ _ _ _ _)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ha).trans ?_)
    rw [Category.assoc, ← Functor.map_comp, het, arrowTriplesMap_arrow]
    exact (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)
  · refine (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (triplesLift_end _ _ _ _ _ _ _)).trans ?_)
    rw [arrowTriplesMap_end, ← Category.assoc]
    refine Eq.trans ?_ ((congrArg (tripleEnd τ z ≫ ·) hje).trans (Category.comp_id _))
    rw [← Category.assoc]
    refine congrArg (· ≫ j) (pullback.hom_ext ?_ ?_)
    · refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))).trans
        ((arrowTriplesMap_end _ _ _).trans ?_)
      exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
        (Category.comp_id _))).symm
    · refine (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _))).trans
        (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ arrowTarget K') ha)).trans
          ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
            (InfinityCat.mappingFibration.map_arrowTarget e)).trans
              (Category.assoc _ _ _).symm)))).trans ?_
      exact ((congrArg (· ≫ e) (tripleArrow_comp τ z)).trans (Category.assoc _ _ _)).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _))).symm

/-- **Restriction is trivial along a common section of the two maps.** -/
theorem section_change (e : K ⟶ K') (hes : e ≫ s = 𝟙 K) (het : e ≫ t = 𝟙 K)
    (hje : pullback.lift (𝟙 Γ) (z ≫ e)
      (by rw [Category.assoc, hes, Category.comp_id, Category.id_comp]) ≫ j = 𝟙 _) :
    pullback.lift (𝟙 _) ((relativeSections z g p).hom ≫ e)
        (by rw [Category.assoc, het, Category.comp_id, Category.id_comp]) ≫
      (change hs j hj hg).left = 𝟙 (relativeSections z g p).left := by
  let M := relativeSections z g p
  have hes' : (M.hom ≫ e) ≫ s = M.hom := by rw [Category.assoc, hes, Category.comp_id]
  have het' : (M.hom ≫ e) ≫ t = M.hom := by rw [Category.assoc, het, Category.comp_id]
  let m : M.left ⟶ pullback M.hom t :=
    pullback.lift (𝟙 _) (M.hom ≫ e) (by rw [het', Category.id_comp])
  have hm : m ≫ pullback.snd M.hom t = M.hom ≫ e := pullback.lift_snd _ _ _
  let is : M ⟶ Over.mk ((M.hom ≫ e) ≫ s) := Over.homMk (𝟙 _) ((Category.id_comp _).trans hes')
  let it : M ⟶ Over.mk ((M.hom ≫ e) ≫ t) := Over.homMk (𝟙 _) ((Category.id_comp _).trans het')
  let ks : Over.mk ((M.hom ≫ e) ≫ s) ⟶ Over.mk (pullback.snd M.hom t ≫ s) :=
    Over.homMk m ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ s) hm))
  let kt : Over.mk ((M.hom ≫ e) ≫ t) ⟶ Over.mk (pullback.snd M.hom t ≫ t) :=
    Over.homMk m ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ t) hm))
  have h₀ : it ≫ kt ≫ sectionsAlong t = 𝟙 M :=
    Over.OverMorphism.ext ((Category.id_comp _).trans (pullback.lift_fst _ _ _))
  suffices h : is ≫ ks ≫ change hs j hj hg = it ≫ kt ≫ sectionsAlong t by
    have h' := congrArg CommaMorphism.left (h.trans h₀)
    exact (Category.id_comp _).symm.trans h'
  refine hom_ext ?_
  rw [value_naturality, value_naturality, value_naturality, value_naturality, change, value_lift]
  have h₁ := mappingFibration.arrowTriplesMap_changeTriples (N := Over.mk z) hs j hj
    (pullback.snd M.hom t) m hm
  have h₂ := arrowTriplesMap_changeTriples_section hs j hj M.hom e hes het hje
    ((Category.id_comp _).trans hes') ((Category.id_comp _).trans het')
  refine (congrArg (arrowTriplesMap _ _ z ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) h₁).trans (Category.assoc _ _ _)))).trans ?_
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₂)

end LanglandsSpectral.relativeSections

end
