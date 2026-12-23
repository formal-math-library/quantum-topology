import Canon.Lemmas.LanglandsTheory.Tori.FamilyTransform.SectionTensor
import Canon.Lemmas.SatakeTheory.Existence.SectionTensor
import Canon.Lemmas.SatakeTheory.TupleFibre.Positions
import Canon.Lemmas.SatakeTheory.TupleFibre.SpaceSections

/-!
# Tensor products of families over a tuple

In a family on correspondences the tensor product of two families of sections over one tuple of
colours is the family of the tensor products of their values.  At a position of the tuple it is the
tensor product of the sections there.

## Main results

* `SatakeTheory.lift_toFamily_tensor`
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat InfinityCat.MarkedPair LanglandsSpectral LanglandsTheory LanglandsTheory.FamilyTransform
open LanglandsTheory.Sections (positionPoints toParts)

noncomputable section

namespace SatakeTheory

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W L : SSet.{w}}
  [Quasicategory B] {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}
  {σ₀ : ComposableArrows O 0} (τ : PointwiseTensor p) (hp : IsCoCartesianFibration p)

omit [Quasicategory B] in
/-- The families of two maps to the sections over a tuple. -/
def familyPair (s t : L ⟶ vertexSections ω β p σ₀) :
    partPoints ω (constantChain σ₀ 0) ⊗ L ⟶ Limits.pullback p p :=
  pullback.lift (partPoints ω (constantChain σ₀ 0) ◁ s ≫ vertexFamily ω β p σ₀)
    (partPoints ω (constantChain σ₀ 0) ◁ t ≫ vertexFamily ω β p σ₀)
    ((whiskerLeft_vertexFamily_comp ω β p σ₀ s).trans
      (whiskerLeft_vertexFamily_comp ω β p σ₀ t).symm)

include hp in
/-- The tensor product of two families of sections over a tuple. -/
theorem exists_familyPair_map (s t : L ⟶ vertexSections ω β p σ₀) :
    ∃ u : L ⟶ vertexSections ω β p σ₀, familyPair s t ≫ τ.map =
      partPoints ω (constantChain σ₀ 0) ◁ u ≫ vertexFamily ω β p σ₀ := by
  have h₀ : familyPair s t ≫ pullback.fst p p = _ := pullback.lift_fst _ _ _
  have h₁ : familyPair s t ≫ pullback.snd p p = _ := pullback.lift_snd _ _ _
  obtain ⟨u, hu⟩ := exists_hom_sectionsAt (q := p)
    (g := fst (partPoints ω (constantChain σ₀ 0)) Δ[0] ≫ vertexBase ω β σ₀)
    (t := stdSimplex.obj₀Equiv.symm 0) (familyPair s t ≫ τ.map)
    (by
      rw [Category.assoc, τ.map_comp, reassoc_of% h₀]
      exact (whiskerLeft_sectionFamily_spec s).1)
    fun e y => τ.isCoCartesianEdge_map hp _ (isCoCartesianEdge_app_of_sectionFamily h₀ e y)
      (isCoCartesianEdge_app_of_sectionFamily h₁ e y)
  exact ⟨u, hu.symm⟩

variable {s t u : L ⟶ vertexSections ω β p σ₀} (hu : familyPair s t ≫ τ.map =
  partPoints ω (constantChain σ₀ 0) ◁ u ≫ vertexFamily ω β p σ₀)

include hu in
/-- **The tensor product of families over a tuple** has the tensor products of the values. -/
theorem lift_toFamily_tensor (h : (s ≫ toFamily ω β p σ₀) ≫ correspondenceFamily.proj ω β p =
      (t ≫ toFamily ω β p σ₀) ≫ correspondenceFamily.proj ω β p) :
    pullback.lift (s ≫ toFamily ω β p σ₀) (t ≫ toFamily ω β p σ₀) h ≫ tensor ω β τ hp =
      u ≫ toFamily ω β p σ₀ := by
  have key : ∀ {d : SimplexCategoryᵒᵖ} (l : L.obj d) (x y : CorrespondenceSimplex ω β p d)
      (e : x.1 = y.1), x = (toFamily ω β p σ₀).app d (s.app d l) →
        y = (toFamily ω β p σ₀).app d (t.app d l) →
        (postcomp ω β τ.map τ.map_comp (isCoCartesianEdge_map_pair τ hp)).app _
          (pairSimplex ω β (IsPullback.of_hasPullback p p) rfl (fun _ h h' =>
            isCoCartesianEdge_comp_of_isPullback (IsPullback.of_hasPullback p p) h h') x y e) =
          (toFamily ω β p σ₀).app d (u.app d l) := by
    rintro d l _ _ e rfl rfl
    refine CorrespondenceSimplex.ext ω β p rfl ?_
    let ρ := toLevel ω σ₀ _ ≫ partPoints ω (constantChain σ₀ 0) ◁ SSet.yonedaEquiv.symm l
    have e : ∀ s : L ⟶ vertexSections ω β p σ₀, ((toFamily ω β p σ₀).app d (s.app d l)).2.1 =
        ρ ≫ partPoints ω (constantChain σ₀ 0) ◁ s ≫ vertexFamily ω β p σ₀ := fun s => by
      rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
      refine congrArg (fun x => toLevel ω σ₀ _ ≫ partPoints ω (constantChain σ₀ 0) ◁ x ≫
        vertexFamily ω β p σ₀) (SSet.yonedaEquiv_symm_comp l s).symm
    refine Eq.trans ?_ (Category.id_comp _).symm
    refine Eq.trans (congrArg (· ≫ τ.map) ?_) ((Category.assoc _ _ _).trans (Eq.trans
      (congrArg (ρ ≫ ·) hu) (e u).symm))
    refine (IsPullback.of_hasPullback p p).hom_ext ?_ ?_
    · refine ((IsPullback.of_hasPullback p p).lift_fst _ _ _).trans ((e s).trans ?_)
      exact (congrArg (ρ ≫ ·) (pullback.lift_fst _ _ _)).symm.trans (Category.assoc _ _ _).symm
    · refine ((IsPullback.of_hasPullback p p).lift_snd _ _ _).trans
        ((Category.id_comp _).trans ((e t).trans ?_))
      exact (congrArg (ρ ≫ ·) (pullback.lift_snd _ _ _)).symm.trans (Category.assoc _ _ _).symm
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun l => ?_)
  exact key l _ _ (pairChain ω β _) (ConcreteCategory.congr_hom
    (NatTrans.congr_app (pullback.lift_fst _ _ h) d) l) (ConcreteCategory.congr_hom
      (NatTrans.congr_app (pullback.lift_snd _ _ h) d) l)

section Position

variable {K : SSet.{w}} {a : K ⟶ B} {r : Fin (π.obj (σ₀.obj 0)).card}
  (j : positionPoints ω σ₀ r ⟶ K) [IsIso j] (hj : j ≫ a = pullback.snd _ _ ≫ β)

omit [Quasicategory B] in
/-- The family of the sections at a position. -/
theorem whiskerRight_toParts_eq_familyOf {s : L ⟶ vertexSections ω β p σ₀}
    {s' : L ⟶ (underlying (coCartesianSectionsProj p (a ▷ NFin.{w})) : SSet.{w})}
    (h : s ≫ valueAt ω β p σ₀ r = s' ≫ positionSections p j hj) :
    (inv j ≫ toParts ω σ₀ r) ▷ L ≫ partPoints ω (constantChain σ₀ 0) ◁ s ≫
      vertexFamily ω β p σ₀ = familyOf s' := by
  rw [comp_whiskerRight_assoc, ← whisker_exchange_assoc, ← valueAt_family,
    ← MonoidalCategory.whiskerLeft_comp_assoc, h, MonoidalCategory.whiskerLeft_comp_assoc,
    positionSections_family, whisker_exchange_assoc, ← comp_whiskerRight_assoc, IsIso.inv_hom_id,
    id_whiskerRight, Category.id_comp]

include hp hu in
/-- **At a position** the tensor product of families over a tuple is that of the sections. -/
theorem exists_isPointwiseTensorOf_position
    {s' t' u' : L ⟶ (underlying (coCartesianSectionsProj p (a ▷ NFin.{w})) : SSet.{w})}
    (hs : s ≫ valueAt ω β p σ₀ r = s' ≫ positionSections p j hj)
    (ht : t ≫ valueAt ω β p σ₀ r = t' ≫ positionSections p j hj)
    (hu' : u ≫ valueAt ω β p σ₀ r = u' ≫ positionSections p j hj) : ∃ x pr v,
      IsPointwiseTensorOf (coCartesianSectionsProj p (a ▷ NFin.{w})) ![s', t'] x pr u' v := by
  refine exists_isPointwiseTensorOf_map hp τ
    (z := (inv j ≫ toParts ω σ₀ r) ▷ L ≫ familyPair s t) ?_ ?_ ?_
  · rw [Category.assoc, familyPair, pullback.lift_fst, whiskerRight_toParts_eq_familyOf j hj hs]
  · rw [Category.assoc, familyPair, pullback.lift_snd, whiskerRight_toParts_eq_familyOf j hj ht]
  · rw [Category.assoc, hu, whiskerRight_toParts_eq_familyOf j hj hu']

end Position

end SatakeTheory

end
