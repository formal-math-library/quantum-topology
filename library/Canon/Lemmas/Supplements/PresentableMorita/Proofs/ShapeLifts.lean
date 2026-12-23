/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Supplements.PresentableMorita.ConstantPoints
import Canon.Lemmas.Supplements.PresentableMorita.MovedChains
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.LastDirection
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.MovedFamilies

/-!
# Moving the points at the start of a shape

Let `w` be a coCartesian fibration over `V`.  A shape over `V` with a start, from which all its
points are reached, moves the fibre at the start along the shape.  So the chains in this fibre give
lifts of the shape to chains in the fibres, and at another point of the shape these are the chains
moved by a functor.

## Main definitions

* `Supplements.shapeLifts w S`: the spaces of lifts of a family of shapes to chains.
* `Supplements.atPoint`: the chains at a point of a shape.
* `Supplements.fromStart`: the lifts that the chains at the start give.

## Main results

* `Supplements.exists_movedFibre`: the fibre at the start moves along the shape.
* `Supplements.fromStart_atPoint`: the lifts at other points.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits HigherCat
  InfinityCat InfinityCat.Straightening
open MonoidalClosed (curry uncurry)

noncomputable section

namespace Supplements

variable {V W : SSet.{u}} {w : W ⟶ V}

/-- Constant diagrams of points have coCartesian members. -/
theorem range_curry_fst_le (hw : IsCoCartesianFibration w) {A : SSet.{u}} (i : A ⟶ W) :
    SSet.Subcomplex.range (curry (fst A Δ[0] ≫ i)) ≤ leftDiagrams w A := by
  rintro n _ ⟨y, rfl⟩
  refine mem_leftDiagrams.2 fun k e => ?_
  have h : curry (fst A Δ[0] ≫ i) ≫ SSet.evalAt W k = SSet.const (i.app _ k) := by
    refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun t => ?_
    exact NatTrans.naturality_apply i _ k
  have h' := ConcreteCategory.congr_hom (NatTrans.congr_app h n) y
  refine (congrArg (IsCoCartesianEdge w) ?_).mp (isCoCartesianEdge_degenerateEdge hw (i.app _ k))
  refine Eq.trans ?_ (congrArg (W.map e.op) h'.symm)
  refine Eq.trans ?_ (W.map_comp_apply _ e.op _)
  exact congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => W.map r.op _) (Subsingleton.elim _ _)

/-- **The fibre at the start of a shape moves along the shape.** -/
theorem exists_movedFibre [SSet.Quasicategory V] (hw : IsCoCartesianFibration w) (s : Over V)
    {p : s.left _⦋0⦌} (hp : SSet.leftAnodyne (SSet.const p : Δ[0] ⟶ s.left)) {v : V _⦋0⦌}
    (hv : s.hom.app _ p = v) :
    ∃ σ : s.left ⊗ (fibre w v : SSet.{u}) ⟶ W, σ ≫ w = fst _ _ ≫ s.hom ∧
      lift (SSet.const p) (𝟙 _) ≫ σ = (fibre w v).ι ∧
        ∀ a x, InfinityCat.IsInvertibleEdge (SSet.Edge.mk' x) →
          IsCoCartesianEdge w (σ.app _ (a, x)) := by
  let A : SSet.{u} := fibre w v
  let t : Δ[0] ⟶ (leftDiagrams w A : SSet.{u}) :=
    SSet.Subcomplex.lift _ (range_curry_fst_le hw (fibre w v).ι)
  have ht : t ≫ (leftDiagrams w A).ι = curry (fst A Δ[0] ≫ (fibre w v).ι) := rfl
  have sq : CommSq t (SSet.const p : Δ[0] ⟶ s.left) ((leftDiagrams w A).ι ≫ (ihom A).map w)
      (s.hom ≫ curry (snd A V)) := ⟨by
    rw [← Category.assoc, ht, ← MonoidalClosed.curry_natural_right, Category.assoc, fibre_ι_comp,
      ← Category.assoc, SSet.const_comp, hv, ← MonoidalClosed.curry_natural_left, whiskerLeft_snd,
      SSet.comp_const, SSet.comp_const]⟩
  have := hp _ (leftFibrations_leftDiagrams hw (K := A))
  let l := sq.lift ≫ (leftDiagrams w A).ι
  have hl₀ : SSet.const p ≫ l = curry (fst A Δ[0] ≫ (fibre w v).ι) := by
    rw [← ht, ← sq.fac_left, Category.assoc]
  have hl : l ≫ (ihom A).map w = s.hom ≫ curry (snd A V) := by
    rw [Category.assoc, sq.fac_right]
  let σ : s.left ⊗ A ⟶ W := (β_ _ _).hom ≫ uncurry l
  have hσ : σ ≫ w = fst _ _ ≫ s.hom := by
    rw [Category.assoc, ← MonoidalClosed.uncurry_natural_right, hl,
      MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, whiskerLeft_snd,
      ← Category.assoc, braiding_hom_snd]
  have hc (a : s.left _⦋1⦌) (k : A _⦋0⦌) : IsCoCartesianEdge w (σ.app _ (a, A.σ 0 k)) := by
    have h := isCoCartesianEdge_of_mem (mem_leftDiagrams.1 (sq.lift.app _ a).2 k)
    rwa [evalAt_app_edge] at h
  refine ⟨σ, hσ, ?_, fun a x hx => isCoCartesianEdge_of_sides hw σ a x ?_ (hc _ _)⟩
  · have e : lift (SSet.const p) (𝟙 A) ≫ (β_ s.left A).hom =
        lift (𝟙 A) (SSet.stdSimplex.isTerminalObj₀.from _) ≫ A ◁ SSet.const p :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [SSet.comp_const])
    rw [← Category.assoc, e, Category.assoc, ← MonoidalClosed.uncurry_natural_left, hl₀,
      MonoidalClosed.uncurry_curry, lift_fst_assoc, Category.id_comp]
  · let φ : A ⟶ W := lift (SSet.const (s.left.δ 1 a)) (𝟙 A) ≫ σ
    have hφ : φ ≫ w = SSet.const (s.hom.app _ (s.left.δ 1 a)) := by
      rw [Category.assoc, hσ, lift_fst_assoc, SSet.const_comp]
    have h := isCoCartesianEdge_of_vertical_invertible hw _ (hx.map φ)
      (s := s.hom.app _ (s.left.δ 1 a))
      ((ConcreteCategory.congr_hom (NatTrans.congr_app hφ (op ⦋1⦌)) x).trans
        (congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => V.map r.op _) (Subsingleton.elim _ _)))
    refine (congrArg (fun t => IsCoCartesianEdge w (σ.app _ (t, x))) ?_).mp h
    exact congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => s.left.map r.op _) (Subsingleton.elim _ _)

variable (w) in
/-- The spaces of lifts of a family of shapes to chains in the fibres. -/
def shapeLifts (S : SimplexCategoryᵒᵖ ⥤ (Over V)ᵒᵖ) :
    SimplicialObject (SimplicialObject SSet.{u}) :=
  Functor.curry.obj (S.prod (fibreChainsOver w) ⋙ spacesOver)

variable [SSet.Quasicategory V] (hw : IsCoCartesianFibration w)
  {S : SimplexCategoryᵒᵖ ⥤ (Over V)ᵒᵖ} {b : SimplexCategoryᵒᵖ}

/-- The chain at a point of a shape. -/
def atPointApp (s : Over V) {p : s.left _⦋0⦌} {v : V _⦋0⦌} (hv : s.hom.app _ p = v)
    (l : SimplexCategory) : mapOver s.hom ((fibreChains w l).ι ≫ snd _ _) ⟶
      core ((ihom (SSet.stdSimplex.{u}.obj l)).obj (fibre w v : SSet.{u})) :=
  (isPullback_coreToChains l hw v).lift (lift (SSet.const p) (𝟙 _) ≫ mapOver.ev _ _)
    (SSet.stdSimplex.isTerminalObj₀.from _) (by
      rw [Category.assoc, mapOver.ev_comp, lift_fst_assoc, SSet.const_comp, hv, SSet.comp_const])

/-- The chain at a point of a shape, among all chains. -/
theorem atPointApp_comp (s : Over V) {p : s.left _⦋0⦌} {v : V _⦋0⦌} (hv : s.hom.app _ p = v)
    (l : SimplexCategory) : atPointApp hw s hv l ≫ coreToChains l hw v =
      lift (SSet.const p) (𝟙 _) ≫ mapOver.ev _ _ :=
  (isPullback_coreToChains l hw v).lift_fst _ _ _

omit [SSet.Quasicategory V] in
/-- Restriction of chains in one fibre. -/
theorem classifyingDiagram_map_coreToChains (v : V _⦋0⦌) {l l' : SimplexCategoryᵒᵖ} (f : l ⟶ l') :
    (classifyingDiagram (fibre w v : SSet.{u})).map f ≫ coreToChains l'.unop hw v =
      coreToChains l.unop hw v ≫ ((fibreChainsOver w).map f).left :=
  (cancel_mono (fibreChains w l'.unop).ι).1 (CartesianMonoidalCategory.hom_ext _ _ rfl rfl)

/-- Restricted and extended lifts, at a point. -/
theorem spacesOver_map_atPoint {B : SSet.{u}} {x y : (Over B)ᵒᵖ × Over B} (f : x ⟶ y)
    (q : y.1.unop.left _⦋0⦌) {q' : x.1.unop.left _⦋0⦌} (hq : f.1.unop.left.app _ q = q') :
    (show mapOver x.1.unop.hom x.2.hom ⟶ mapOver y.1.unop.hom y.2.hom from spacesOver.map f) ≫
        lift (SSet.const q) (𝟙 _) ≫ mapOver.ev y.1.unop.hom y.2.hom =
      (lift (SSet.const q') (𝟙 _) ≫ mapOver.ev x.1.unop.hom x.2.hom) ≫ f.2.left := by
  let s : mapOver x.1.unop.hom x.2.hom ⟶ mapOver y.1.unop.hom y.2.hom := spacesOver.map f
  have h : y.1.unop.left ◁ s ≫ mapOver.ev y.1.unop.hom y.2.hom =
    f.1.unop.left ▷ _ ≫ mapOver.ev x.1.unop.hom x.2.hom ≫ f.2.left := whiskerLeft_spacesOver_ev f
  change s ≫ _ = _
  have e : s ≫ lift (SSet.const q) (𝟙 _) = lift (SSet.const q) (𝟙 _) ≫ y.1.unop.left ◁ s := by
    rw [comp_lift, lift_whiskerLeft, Category.comp_id, SSet.comp_const, Category.id_comp]
  rw [← Category.assoc, e, Category.assoc, h, ← Category.assoc, lift_whiskerRight, SSet.const_comp,
    hq, Category.assoc]

variable (S) in
/-- The chains at a point of a shape. -/
def atPoint {p : (S.obj b).unop.left _⦋0⦌} {v : V _⦋0⦌} (hv : (S.obj b).unop.hom.app _ p = v) :
    (shapeLifts w S).obj b ⟶ classifyingDiagram (fibre w v : SSet.{u}) where
  app l := atPointApp hw (S.obj b).unop hv l.unop
  naturality l l' f := by
    refine (cancel_mono (coreToChains l'.unop hw v)).1 ?_
    have hq : (S.map (𝟙 b)).unop.left.app _ p = p := by
      rw [S.map_id]
      rfl
    have h := spacesOver_map_atPoint ((S.prod (fibreChainsOver w)).map
      ((𝟙 b, f) : ((b, l) : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ) ⟶ (b, l'))) p hq
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (atPointApp_comp hw _ hv _)).trans
      (h.trans ?_))
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (classifyingDiagram_map_coreToChains hw v f).symm)
    refine Eq.trans ?_ (Category.assoc _ _ _)
    exact congrArg (· ≫ _) (atPointApp_comp hw (S.obj b).unop hv l.unop).symm

/-- The chains at a point of a restricted shape. -/
theorem map_atPoint {b' : SimplexCategoryᵒᵖ} (g : b ⟶ b') {p : (S.obj b').unop.left _⦋0⦌}
    {v : V _⦋0⦌} (hv : (S.obj b').unop.hom.app _ p = v) {q : (S.obj b).unop.left _⦋0⦌}
    (hq : (S.map g).unop.left.app _ p = q) (hv' : (S.obj b).unop.hom.app _ q = v) :
    (shapeLifts w S).map g ≫ atPoint hw S hv = atPoint hw S hv' := by
  refine NatTrans.ext (funext fun l => (cancel_mono (coreToChains l.unop hw v)).1 ?_)
  have h := spacesOver_map_atPoint ((S.prod (fibreChainsOver w)).map
    ((g, 𝟙 l) : ((b, l) : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ) ⟶ (b', l))) p hq
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (atPointApp_comp hw _ hv _)).trans
    (h.trans ?_))
  refine Eq.trans ?_ (atPointApp_comp hw (S.obj b).unop hv' l.unop).symm
  have e : ((S.prod (fibreChainsOver w)).map
    ((g, 𝟙 l) : ((b, l) : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ) ⟶ (b', l))).2.left = 𝟙 _ :=
    congrArg CommaMorphism.left ((fibreChainsOver w).map_id l)
  exact (congrArg (_ ≫ ·) e).trans (Category.comp_id _)

/-- **A lift to chains is determined by the chain at the start** of the shape. -/
theorem isWeakEquivalence_atPoint {p : (S.obj b).unop.left _⦋0⦌}
    (hp : SSet.leftAnodyne (SSet.const p : Δ[0] ⟶ (S.obj b).unop.left)) {v : V _⦋0⦌}
    (hv : (S.obj b).unop.hom.app _ p = v) (l : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence ((atPoint hw S hv).app l) := by
  have h : SSet.const p ≫ (S.obj b).unop.hom = (SSet.const v : Δ[0] ⟶ V) := by
    rw [SSet.const_comp, hv]
  let P := isPullback_coreToChains l.unop hw v
  have e : (atPoint hw S hv).app l = mapOver.precomp _ h _ ≫
      (mapOver.pointIso ((fibreChains w l.unop).ι ≫ snd _ _) v).hom ≫ P.isoPullback.inv := by
    refine (cancel_mono (coreToChains l.unop hw v)).1 ((atPointApp_comp hw _ hv _).trans ?_)
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (mapOver.precomp _ h _ ≫ ·)
      ((Category.assoc _ _ _).trans ((congrArg ((mapOver.pointIso _ v).hom ≫ ·)
        P.isoPullback_inv_fst).trans (pullback.lift_fst _ _ _))))).symm
    refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun h => ?_
    rfl
  rw [e]
  exact ((leftFibrations_fibreChains hw _).isWeakEquivalence_precomp _ hp h).comp
    ((isWeakEquivalence_of_isIso _).comp (isWeakEquivalence_of_isIso P.isoPullback.symm.hom))

section FromStart

variable {v : V _⦋0⦌} (σ : (S.obj b).unop.left ⊗ (fibre w v : SSet.{u}) ⟶ W)
  (hσ : σ ≫ w = fst _ _ ≫ (S.obj b).unop.hom)
  (hc : ∀ a x, InfinityCat.IsInvertibleEdge (SSet.Edge.mk' x) →
    IsCoCartesianEdge w (σ.app _ (a, x)))

omit [SSet.Quasicategory V] in
/-- The chains in the fibre at the start of a shape, moved along the shape. -/
def fromStart : classifyingDiagram (fibre w v : SSet.{u}) ⟶ (shapeLifts w S).obj b where
  app l := mapOver.curry _ _ (movedChains σ hσ hc l.unop) (movedChains_proj _ _ _ _)
  naturality l l' f := by
    have hs : (S.map (𝟙 b)).unop.left = 𝟙 _ := by
      rw [S.map_id]
      rfl
    refine curry_comp_spacesOver ((S.prod (fibreChainsOver w)).map
      ((𝟙 b, f) : ((b, l) : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ) ⟶ (b, l'))) _
        (movedChains_proj _ _ _ _) (movedChains_proj _ _ _ _) ?_
    have h := movedChains_natural σ hσ hc hσ hc (s := (S.map (𝟙 b)).unop.left)
      (Over.w (S.map (𝟙 b)).unop) (c := 𝟙 _) (by
        rw [hs, MonoidalCategory.whiskerLeft_id, id_whiskerRight]) f.unop
    rw [CategoryTheory.Functor.map_id, coreMap_id, Category.id_comp] at h
    exact h

/-- **The moved chains at another point of the shape** are those moved by a functor. -/
theorem fromStart_atPoint {q : (S.obj b).unop.left _⦋0⦌} {v' : V _⦋0⦌}
    (hv : (S.obj b).unop.hom.app _ q = v')
    {g : (fibre w v : SSet.{u}) ⟶ (fibre w v' : SSet.{u})}
    (hg : g ≫ (fibre w v').ι = lift (SSet.const q) (𝟙 _) ≫ σ) :
    fromStart σ hσ hc ≫ atPoint hw S hv = classifyingDiagramMap g := by
  refine NatTrans.ext (funext fun l => (cancel_mono (coreToChains l.unop hw v')).1 ?_)
  let m := mapOver.curry _ _ (movedChains σ hσ hc l.unop) (movedChains_proj _ _ _ _)
  have e : m ≫ lift (SSet.const q) (𝟙 _) = lift (SSet.const q) (𝟙 _) ≫ _ ◁ m := by
    rw [comp_lift, lift_whiskerLeft, Category.comp_id, SSet.comp_const, Category.id_comp]
  have h₁ : (m ≫ atPointApp hw (S.obj b).unop hv l.unop) ≫ coreToChains l.unop hw v' =
      lift (SSet.const q) (𝟙 _) ≫ movedChains σ hσ hc l.unop := by
    rw [Category.assoc, atPointApp_comp, ← Category.assoc, e, Category.assoc,
      mapOver.whiskerLeft_curry_ev]
  refine h₁.trans ((cancel_mono (fibreChains w l.unop).ι).1 ((Category.assoc _ _ _).trans
    ((congrArg (lift (SSet.const q) (𝟙 _) ≫ ·) (movedChains_ι _ _ _ _)).trans ?_)))
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (lift (SSet.const q) (𝟙 _) ≫ ·)
      (lift_fst _ _)).trans ?_)
    have h₂ : (core _).ι ≫ (ihom (SSet.stdSimplex.obj l.unop)).map g ≫
        (ihom _).map (fibre w v').ι =
          lift (SSet.const q) (𝟙 _) ≫ _ ◁ (core _).ι ≫ movedDiagrams _ σ := by
      rw [← Functor.map_comp, hg, ← const_movedDiagrams, lift_whiskerLeft_assoc, comp_lift_assoc,
        Category.id_comp, Category.comp_id, SSet.comp_const]
    exact h₂.symm
  · refine (Category.assoc _ _ _).trans ((congrArg (lift (SSet.const q) (𝟙 _) ≫ ·)
      (lift_snd _ _)).trans ?_)
    rw [lift_fst_assoc, SSet.const_comp, hv]
    rfl

end FromStart

end Supplements

end
