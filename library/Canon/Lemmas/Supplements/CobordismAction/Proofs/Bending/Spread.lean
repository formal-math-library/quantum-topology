import Canon.Lemmas.Supplements.CobordismAction.Proofs.Bending.Reading

/-!
# Diagrams spread from shapes

A shape in a diagram of spaces may determine the maps out of the diagram: when each element of the
diagram comes from one of the shape by a map of indices that depends naturally on it. Corepresented
diagrams are spread from corepresented ones.

## Main definitions

* `Supplements.corepAlong φ k`: a corepresented diagram read at other indices.

## Main results

* `Supplements.isIso_readAlong`, `Supplements.isIso_readAlong_corepAlong`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open Canon (mapSpace)

noncomputable section

namespace Supplements

variable {I J : Type} [SmallCategory I] [SmallCategory J] {φ : I ⥤ J} {R : J ⥤ I}
  {X : I ⥤ SSet.{0}} {D : J ⥤ SSet.{0}} {x : X ⟶ φ ⋙ D}

/-- **Diagrams spread from a shape.**  Every element `z` of `D` is the value at a map `a z` of an
element of the shape `X`, which depends naturally on `z`.  Then the maps out of `D` are those out of
the shape. -/
theorem isIso_readAlong (y : D ⟶ R ⋙ X)
    (a : ∀ {d : J} {l : SimplexCategoryᵒᵖ} (_ : (D.obj d).obj l), φ.obj (R.obj d) ⟶ d)
    (ha : ∀ {d d' : J} {l : SimplexCategoryᵒᵖ} (b : d ⟶ d') (z : (D.obj d).obj l),
      φ.map (R.map b) ≫ a ((D.map b).app l z) = a z ≫ b)
    (hl : ∀ {d : J} {l l' : SimplexCategoryᵒᵖ} (g : l ⟶ l') (z : (D.obj d).obj l),
      a ((D.obj d).map g z) = a z)
    (h₁ : ∀ (d : J) (l : SimplexCategoryᵒᵖ) (z : (D.obj d).obj l),
      (D.map (a z)).app l ((x.app (R.obj d)).app l ((y.app d).app l z)) = z)
    (e : ∀ k, k ⟶ R.obj (φ.obj k))
    (h₂ : ∀ (k : I) (l : SimplexCategoryᵒᵖ) (w : (X.obj k).obj l),
      (y.app (φ.obj k)).app l ((x.app k).app l w) = (X.map (e k)).app l w)
    (h₃ : ∀ (k : I) (l : SimplexCategoryᵒᵖ) (w : (X.obj k).obj l),
      φ.map (e k) ≫ a ((x.app k).app l w) = 𝟙 _) (M : J ⥤ SSet.{0}) :
    IsIso (readAlong (𝟙 (φ ⋙ M)) x) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro n
  let Δn : SSet.{0} := SSet.stdSimplex.obj n.unop
  let pr {A : SSet.{0}} {l : SimplexCategoryᵒᵖ} (z : A.obj l) (t : Δn.obj l) : (A ⊗ Δn).obj l :=
    (z, t)
  have key (f : D ⋙ tensorRight Δn ⟶ M) {d : J} {l : SimplexCategoryᵒᵖ} (z : (D.obj d).obj l)
      (t : Δn.obj l) : (f.app d).app l (pr z t) = (M.map (a z)).app l
        ((f.app (φ.obj (R.obj d))).app l (pr ((x.app (R.obj d)).app l ((y.app d).app l z)) t)) :=
    (congrArg (fun z => (f.app d).app l (pr z t)) (h₁ d l z).symm).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (f.naturality (a z)) l)
        (pr ((x.app (R.obj d)).app l ((y.app d).app l z)) t))
  refine (isIso_iff_bijective _).2 ⟨fun f f' hff => ?_, fun (g : X ⋙ tensorRight Δn ⟶ φ ⋙ M) => ?_⟩
  · refine NatTrans.ext (funext fun d => SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _
      fun zt => ?_)
    refine (key f zt.1 zt.2).trans (Eq.trans ?_ (key f' zt.1 zt.2).symm)
    exact congrArg ((M.map (a zt.1)).app l) (ConcreteCategory.congr_hom (NatTrans.congr_app
      (NatTrans.congr_app hff (R.obj d)) l) (pr ((y.app d).app l zt.1) zt.2))
  · refine ⟨{
      app := fun d =>
        { app := fun l => ↾fun zt : (D.obj d).obj l × Δn.obj l => (M.map (a zt.1)).app l
            ((g.app (R.obj d)).app l (pr ((y.app d).app l zt.1) zt.2))
          naturality := fun l l' b => ConcreteCategory.hom_ext _ _ fun zt => ?_ }
      naturality := fun d d' b => SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _
        fun zt => ?_ }, NatTrans.ext (funext fun k => SSet.hom_ext fun l =>
          ConcreteCategory.hom_ext _ _ fun wt => ?_)⟩
    · change (M.map (a ((D.obj d).map b zt.1))).app l' ((g.app (R.obj d)).app l'
        (pr ((y.app d).app l' ((D.obj d).map b zt.1)) (Δn.map b zt.2))) =
          (M.obj d).map b ((M.map (a zt.1)).app l ((g.app (R.obj d)).app l
            (pr ((y.app d).app l zt.1) zt.2)))
      rw [hl, NatTrans.naturality_apply (y.app d)]
      exact (congrArg ((M.map (a zt.1)).app l') (NatTrans.naturality_apply (g.app (R.obj d)) b
        (pr ((y.app d).app l zt.1) zt.2))).trans (NatTrans.naturality_apply (M.map (a zt.1)) b _)
    · change (M.map (a ((D.map b).app l zt.1))).app l ((g.app (R.obj d')).app l
        (pr ((y.app d').app l ((D.map b).app l zt.1)) zt.2)) =
          (M.map b).app l ((M.map (a zt.1)).app l ((g.app (R.obj d)).app l
            (pr ((y.app d).app l zt.1) zt.2)))
      have hy : (y.app d').app l ((D.map b).app l zt.1) = (X.map (R.map b)).app l
          ((y.app d).app l zt.1) :=
        ConcreteCategory.congr_hom (NatTrans.congr_app (y.naturality b) l) zt.1
      have hM : M.map (φ.map (R.map b)) ≫ M.map (a ((D.map b).app l zt.1)) =
          M.map (a zt.1) ≫ M.map b := by rw [← M.map_comp, ha, M.map_comp]
      rw [hy]
      exact (congrArg ((M.map (a ((D.map b).app l zt.1))).app l) (ConcreteCategory.congr_hom
        (NatTrans.congr_app (g.naturality (R.map b)) l) (pr ((y.app d).app l zt.1) zt.2))).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app hM l) _)
    · change (M.map (a ((x.app k).app l wt.1))).app l ((g.app (R.obj (φ.obj k))).app l
        (pr ((y.app (φ.obj k)).app l ((x.app k).app l wt.1)) wt.2)) = (g.app k).app l wt
      rw [h₂]
      refine (congrArg ((M.map (a ((x.app k).app l wt.1))).app l) (ConcreteCategory.congr_hom
        (NatTrans.congr_app (g.naturality (e k)) l) (pr wt.1 wt.2))).trans ?_
      change (M.map (a ((x.app k).app l wt.1))).app l ((M.map (φ.map (e k))).app l
        ((g.app k).app l wt)) = _
      rw [← NatTrans.comp_app_apply, ← M.map_comp, h₃, M.map_id]
      rfl

variable (φ) (k : I)

/-- A corepresented diagram read at other indices. -/
def corepAlong : mapSpace.corep k ⟶ φ ⋙ mapSpace.corep (φ.obj k) where
  app d :=
    { app := fun l => ↾fun f => φ.map f
      naturality := fun _ _ _ => rfl }
  naturality d d' a := by
    ext l f
    exact φ.map_comp f a

/-- Maps out of a corepresented diagram are values at its index, and so are their readings. -/
theorem readAlong_corepAlong {M : J ⥤ SSet.{0}} {Y : I ⥤ SSet.{0}} (η : φ ⋙ M ⟶ Y) :
    readAlong η (corepAlong φ k) ≫ (mapSpace.evalCorep k Y).hom =
      (mapSpace.evalCorep (φ.obj k) M).hom ≫ η.app k := by
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _
    fun (f : mapSpace.corep (φ.obj k) ⋙ tensorRight (SSet.stdSimplex.obj l.unop) ⟶ M) => ?_
  exact congrArg (fun g : φ.obj k ⟶ φ.obj k => (η.app k).app l ((f.app (φ.obj k)).app l
    ((g, mapSpace.idSimplex l) : ((mapSpace.corep (φ.obj k)).obj (φ.obj k)).obj l ×
      (SSet.stdSimplex.obj l.unop).obj l))) (φ.map_id k)

/-- Maps out of a corepresented diagram are values at its index. -/
theorem isIso_readAlong_corepAlong (M : J ⥤ SSet.{0}) :
    IsIso (readAlong (𝟙 (φ ⋙ M)) (corepAlong φ k)) :=
  IsIso.of_isIso_fac_right ((readAlong_corepAlong φ k (𝟙 (φ ⋙ M))).trans (Category.comp_id _))

end Supplements
