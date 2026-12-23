import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Additivity.CollageStage
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Additivity.InertEdge
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.PartCell
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeNerve.CocartesianEdge

/-!
# Cells over a vertex of discs

The values of a cell over a vertex of the collage, known to lie over the pointed sets on a right
anodyne part of the slice, do so on all of it. Over a set of discs, they are coCartesian at all
inert legs as soon as they are at those lifted from the inert pointed maps.

## Main results

* `Canon.PartialGrid.IsStage.base_fill`
* `Canon.PartialGrid.IsStage.isCocartesianEdge_fill`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd)

universe u

namespace Canon

namespace RelativeJoin

/-- The join with a point is the collapse of a cylinder along its retraction onto the left
part. -/
theorem exists_collapse_eq_id (a : SimplexCategory) : ∃ (g : joinObj 0 a ⟶ a)
    (t : joinObj 0 a ⟶ ⦋1⦌),
    collapse (n := 0) (SimplexCategory.const _ ⦋0⦌ 0) t ≫ joinMap 0 g = 𝟙 _ := by
  refine ⟨SimplexCategory.Hom.mk ⟨fun j : Fin (a.len + 0 + 1 + 1) ↦
      (⟨min (j : ℕ) a.len, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (a.len + 1)),
      fun i j h ↦ Fin.le_def.2 (min_le_min_right _ (Fin.le_def.1 h))⟩,
    SimplexCategory.Hom.mk ⟨fun j : Fin (a.len + 0 + 1 + 1) ↦
      if (j : ℕ) ≤ a.len then (0 : Fin 2) else 1, fun i j h ↦ by
        have := Fin.le_def.1 h
        dsimp only
        split_ifs with h₁ h₂ h₂
        exacts [le_rfl, Fin.zero_le _, absurd (this.trans h₂) h₁, le_rfl]⟩,
    hom_ext fun j ↦ ?_⟩
  obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := exists_left_or_right (m := a.len) (n := 0) j
  · show joinFun _ (if (if (i : ℕ) ≤ a.len then (0 : Fin 2) else 1) = 0 then left (left i)
      else right _) = left i
    rw [if_pos (Nat.le_of_lt_succ i.isLt), if_pos rfl]
    exact (joinFun_left _ _).trans (congrArg left (Fin.ext (min_eq_left
      (Nat.le_of_lt_succ i.isLt))))
  · show joinFun _ (if (if a.len + 1 + (i : ℕ) ≤ a.len then (0 : Fin 2) else 1) = 0 then
      left (right i) else right _) = right i
    rw [if_neg (show ¬ a.len + 1 + (i : ℕ) ≤ a.len by omega),
      if_neg (show ¬ (1 : Fin 2) = 0 by decide)]
    exact (joinFun_right _ _).trans (congrArg right (Subsingleton.elim (α := Fin 1) _ _))

/-- Maps into the joins with a point in a nerve which agree on the left, have one value on the
right and agree on a right anodyne part are equal. -/
theorem joinShift_nerve_ext {D : Type} [SmallCategory D] {A K : SSet.{u}} (i : A ⟶ K)
    (hi : SSet.rightAnodyne i)
    (h h' : K ⟶ joinShift 0 (SSet.uliftFunctor.{u, 0}.obj (nerve D)))
    (z : (SSet.uliftFunctor.{u, 0}.obj (nerve D)) _⦋0⦌)
    (hleft : ∀ {a : SimplexCategory} (κ : K.obj (op a)),
      (SSet.uliftFunctor.{u, 0}.obj (nerve D)).map (leftIncl 0 a).op (h.app (op a) κ) =
        (SSet.uliftFunctor.{u, 0}.obj (nerve D)).map (leftIncl 0 a).op (h'.app (op a) κ))
    (hright : ∀ {a : SimplexCategory} (κ : K.obj (op a)),
      (SSet.uliftFunctor.{u, 0}.obj (nerve D)).map (rightIncl 0 a).op (h.app (op a) κ) = z)
    (hright' : ∀ {a : SimplexCategory} (κ : K.obj (op a)),
      (SSet.uliftFunctor.{u, 0}.obj (nerve D)).map (rightIncl 0 a).op (h'.app (op a) κ) = z)
    (hA : i ≫ h = i ≫ h') : h = h' := by
  let N := SSet.uliftFunctor.{u, 0}.obj (nerve D)
  have hend : ∀ k : K ⟶ joinShift 0 N, (∀ {a : SimplexCategory} (κ : K.obj (op a)),
      N.map (rightIncl 0 a).op (k.app (op a) κ) = z) →
        SSet.ι₁ ≫ pointCollapse k = SSet.const z := fun k hk ↦
    SSet.hom_ext fun b ↦ ConcreteCategory.hom_ext _ _ fun κ ↦ by
      show N.map (collapse (n := 0) (SimplexCategory.const b.unop ⦋0⦌ 0)
        (SimplexCategory.const b.unop ⦋1⦌ 1)).op (k.app b κ) = _
      rw [collapse_one]
      exact (N.map_comp_apply (rightIncl 0 b.unop).op (SimplexCategory.const b.unop ⦋0⦌ 0).op
        (k.app b κ)).trans (congrArg (N.map _) (hk (a := b.unop) κ))
  have key : pointCollapse h = pointCollapse h' := by
    refine cylinder_nerve_ext i hi _ _ z ?_ (hend h hright) (hend h' hright') ?_
    · refine SSet.hom_ext fun b ↦ ConcreteCategory.hom_ext _ _ fun κ ↦ ?_
      show N.map (collapse (n := 0) _ (SimplexCategory.const b.unop ⦋1⦌ 0)).op (h.app b κ) =
        N.map (collapse (n := 0) _ (SimplexCategory.const b.unop ⦋1⦌ 0)).op (h'.app b κ)
      rw [collapse_zero]
      exact hleft (a := b.unop) κ
    · exact SSet.hom_ext fun b ↦ ConcreteCategory.hom_ext _ _ fun κ ↦
        congrArg (N.map _) (ConcreteCategory.congr_hom (NatTrans.congr_app hA b) κ.1)
  refine SSet.hom_ext fun a ↦ ConcreteCategory.hom_ext _ _ fun κ ↦ ?_
  obtain ⟨g, t, hgt⟩ := exists_collapse_eq_id a.unop
  have hk : ∀ k : K ⟶ joinShift 0 N,
      N.map (collapse (n := 0) (SimplexCategory.const _ ⦋0⦌ 0) t).op
        (k.app _ (K.map g.op κ)) = k.app a κ := fun k ↦ by
    refine (congrArg (N.map _) (NatTrans.naturality_apply k g.op κ)).trans ?_
    refine (N.map_comp_apply (joinMap 0 g).op _ _).symm.trans ?_
    rw [← op_comp, hgt]
    exact N.map_id_apply _ _
  refine (hk h).symm.trans (Eq.trans ?_ (hk h'))
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app key (op (joinObj 0 a.unop)))
    ((K.map g.op κ, SSet.stdSimplex.objEquiv.symm t) : (K ⊗ Δ[1]).obj (op (joinObj 0 a.unop)))
  exact e

end RelativeJoin

namespace PartialGrid

open RelativeExtension RelativeJoin

variable {n : ℕ} {S : SymmetricMonoidalQuasicategory.{u}}
  {Ψ : SSet.uliftFunctor.{u, 0}.obj (nerve (PartialGrid n)ᵒᵖ) ⟶ valueSpace S}
  {Φ : Stage n S 0}

/-- **A cell over a vertex lies over the pointed sets** if it does on a right anodyne part. -/
theorem IsStage.base_fill (hΦ : IsStage Ψ Φ) {x : (upCollage.{u} n) _⦋0⦌} (C : Cell Φ x)
    {A : SSet.{u}} (i : A ⟶ overSimplex (IsUpGrid.{u} n) x) (hi : SSet.rightAnodyne i)
    (hA : ∀ {a : SimplexCategory} (κ : A.obj (op a)),
      (RelativeNerve.reversedBase S.diagram).app _ (C.fill.app (op a) (i.app (op a) κ)) =
        ⟨(collageBase n).app _ (i.app (op a) κ).1.down⟩)
    (hx : (RelativeNerve.reversedBase S.diagram).app _ C.apex = ⟨(collageBase n).app _ x.down⟩)
    {a : SimplexCategory} (κ : (overSimplex (IsUpGrid.{u} n) x : SSet.{u}).obj (op a)) :
    (RelativeNerve.reversedBase S.diagram).app _ (C.fill.app (op a) κ) =
      ⟨(collageBase n).app _ κ.1.down⟩ := by
  let B := RelativeNerve.reversedBase S.diagram
  let β := SSet.uliftFunctor.{u, 0}.map (collageBase n)
  have key : C.fill ≫ Functor.whiskerLeft _ B =
      (overSimplex (IsUpGrid.{u} n) x).ι ≫ Functor.whiskerLeft _ β := by
    refine joinShift_nerve_ext i hi _ _ ⟨(collageBase n).app _ x.down⟩ (fun {b} z ↦ ?_)
      (fun {b} z ↦ ?_) (fun {b} z ↦ ?_)
      (SSet.hom_ext fun b ↦ ConcreteCategory.hom_ext _ _ fun z ↦ hA (a := b.unop) z)
    · refine (NatTrans.naturality_apply B _ (C.fill.app (op b) z)).symm.trans ?_
      refine Eq.trans ?_ (NatTrans.naturality_apply β _ z.1)
      exact (congrArg (B.app _) (C.fill_boundary z _ (missesRight_leftIncl _))).trans
        (hΦ.base_cellBoundary z _ (missesRight_leftIncl _))
    · exact (NatTrans.naturality_apply B _ (C.fill.app (op b) z)).symm.trans
        ((congrArg (B.app _) (C.fill_right z)).trans hx)
    · exact (NatTrans.naturality_apply β _ z.1).symm.trans (congrArg (β.app _) z.2.1)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app key (op a)) κ

/-- Before the discs a simplex of the slice over a vertex of discs is its chain of grids. -/
theorem map_leftIncl_joinSimplex {m : SegalGamma} {a : SimplexCategoryᵒᵖ}
    (x : (gridSlice n m : SSet.{0}).obj a) :
    (collage n : SSet.{0}).map (leftIncl 0 a.unop).op (joinSimplex n m x) =
      (gridsIncl n).app a x.1.2 := by
  have e : leftIncl 0 a.unop = SSet.overVertex.initialFace a.unop := hom_ext fun _ ↦ rfl
  rw [e]
  exact Subtype.ext (Prod.ext x.2 (initialFace_appendStar x.1.2))

variable {m : SegalGamma}

/-- The arrows over an inert leg are inert. -/
theorem mem_inertSlice_of_isInertLeg (x : (gridSlice n m : SSet.{0}) _⦋0⦌)
    (h : IsInertLeg (joinSimplex n m x)) : x ∈ (inertSlice n m).obj (op ⦋0⦌) := by
  refine (mem_inertSlice_iff x).2 fun i ↦ ?_
  obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
  have key : ∀ {A B A' B' : SegalGamma} (p : B ⟶ A) (q : B' ⟶ A'), A = A' → B = B' → p ≍ q →
      SegalGamma.IsInert p → SegalGamma.IsInert q := by
    rintro A B _ _ p q rfl rfl e hp
    rwa [← eq_of_heq e]
  have heq : ∀ {A A' B B' : SegalGammaᵒᵖ} (_ : A = A') (_ : B = B') (p : A ⟶ B) (q : A' ⟶ B'),
      p ≍ q → p.unop ≍ q.unop := by
    rintro A _ B _ rfl rfl p q e
    rw [eq_of_heq e]
  refine key _ _ ?_ ?_ ?_ h.2.2
  · exact congrArg unop (gammaChain_castSucc x 0)
  · exact congrArg unop (gammaChain_last x)
  · exact heq (gammaChain_castSucc x 0) (gammaChain_last x) _ _
      ((comp_eqToHom_heq _ _).symm.trans (eqToHom_comp_heq _ _).symm)

/-- Before the discs a cell takes the values on partial grids. -/
theorem IsStage.fill_leftIncl (hΦ : IsStage Ψ Φ) {x : (upCollage.{u} n) _⦋0⦌} (C : Cell Φ x)
    {a : SimplexCategory} (κ : (overSimplex (IsUpGrid.{u} n) x : SSet.{u}).obj (op a))
    (τ : (nerve (PartialGrid n)ᵒᵖ).obj (op a))
    (e : (upCollage.{u} n).map (leftIncl 0 a).op κ.1 = ⟨(gridsIncl n).app (op a) τ⟩) :
    (valueSpace S).map (leftIncl 0 a).op (C.fill.app (op a) κ) = Ψ.app (op a) ⟨τ⟩ := by
  have hshort : Short (IsUpGrid.{u} n) 0
      (⟨(gridsIncl n).app (op a) τ⟩ : (upCollage.{u} n).obj _) :=
    fun i _ e ↦ nomatch e
  have hshort' : Short (IsUpGrid.{u} n) 0 ((upCollage.{u} n).map (leftIncl 0 a).op κ.1) := by
    rw [e]
    exact hshort
  have hm : Missed 0 (leftIncl 0 a) := missed_of_missesRight (missesRight_leftIncl a)
  have h₁ := missValue_of_short (Φ := Φ) (x := joinEl (toPoint.{u} n) (IsUpGrid.{u} n) x κ)
    (hx := short_join κ) hm hshort'
  refine (C.fill_boundary κ _ (missesRight_leftIncl a)).trans (h₁.trans ?_)
  let y : (over (toPoint.{u} n) ⟨PUnit.unit⟩ : SSet.{u}).obj (op a) :=
    (over (toPoint.{u} n) (lastObj (toPoint.{u} n) x) : SSet.{u}).map (leftIncl 0 a).op
      (joinEl (toPoint.{u} n) (IsUpGrid.{u} n) x κ)
  have h₂ := (Φ.val_eq_valAt y hshort').trans
    ((Φ.valAt_congr (σ := under y) e hshort' hshort).trans (hΦ.onGrids τ hshort))
  exact h₂

/-- **A cell over discs is coCartesian at all inert legs** if it is at the lifted ones. -/
theorem IsStage.isCocartesianEdge_fill (hΦ : IsStage Ψ Φ) (C : Cell Φ (discsPoint.{u} n m))
    (s : nerve (InertArrows n m)ᵒᵖ ⟶ (inertSlice n m : SSet.{0}))
    (hs : s ≫ (inertSlice n m).ι ≫ toPointedMaps n m = nerveMap (ObjectProperty.ι _).op)
    (hU : ∀ U, RelativeNerve.IsCocartesianEdge (SSet.opObjEquiv (C.fill.app (op ⦋0⦌)
      ((SSet.uliftFunctor.{u, 0}.map (s ≫ (inertSlice n m).ι) ≫ fromGridSlice.{u} n m).app _ U))))
    (κ : (overSimplex (IsUpGrid.{u} n) (discsPoint.{u} n m) : SSet.{u}) _⦋0⦌)
    (hκ : IsInertLeg κ.1.down) :
    RelativeNerve.IsCocartesianEdge (SSet.opObjEquiv (C.fill.app (op ⦋0⦌) κ)) := by
  obtain ⟨⟨x⟩, rfl⟩ : ∃ x, (fromGridSlice.{u} n m).app (op ⦋0⦌) x = κ :=
    ⟨(inv (fromGridSlice.{u} n m)).app _ κ, ConcreteCategory.congr_hom
      (NatTrans.congr_app (IsIso.inv_hom_id (fromGridSlice.{u} n m)) (op ⦋0⦌)) κ⟩
  obtain ⟨U, u, hu⟩ := exists_edge_lift s hs ⟨x, mem_inertSlice_of_isInertLeg x hκ⟩
  let E := (fromGridSlice.{u} n m).app (op ⦋1⦌) ⟨u.edge.1⟩
  let c : (valueSpace S) _⦋2⦌ := C.fill.app (op ⦋1⦌) E
  have hend : ∀ (j : Fin 2) (y : (gridSlice n m : SSet.{0}) _⦋0⦌),
      (gridSlice n m : SSet.{0}).map (SimplexCategory.δ j).op u.edge.1 = y →
        (valueSpace S).map (SimplexCategory.δ j.castSucc).op c =
          C.fill.app (op ⦋0⦌) ((fromGridSlice.{u} n m).app _ ⟨y⟩) := fun j y hy ↦ by
    have hj : joinMap 0 (SimplexCategory.δ j) = SimplexCategory.δ j.castSucc :=
      hom_ext fun l ↦ by fin_cases j <;> fin_cases l <;> rfl
    have e : (overSimplex (IsUpGrid.{u} n) (discsPoint.{u} n m) : SSet.{u}).map
        (SimplexCategory.δ j).op E = (fromGridSlice.{u} n m).app _ ⟨y⟩ :=
      (NatTrans.naturality_apply (fromGridSlice.{u} n m) (SimplexCategory.δ j).op
        ⟨u.edge.1⟩).symm.trans (congrArg ((fromGridSlice.{u} n m).app _) (congrArg ULift.up hy))
    rw [← e]
    refine Eq.trans ?_ (NatTrans.naturality_apply C.fill (SimplexCategory.δ j).op E).symm
    exact congrArg (fun θ : ⦋1⦌ ⟶ ⦋2⦌ ↦ (valueSpace S).map θ.op c) hj.symm
  -- the side between the grids is degenerate
  have hgrid : (valueSpace S).map (SimplexCategory.δ (2 : Fin 3)).op c =
      (valueSpace S).σ 0 (Ψ.app (op ⦋0⦌) ⟨(s.app _ U).1.1.2⟩) := by
    have h₂ : SimplexCategory.δ (2 : Fin 3) = leftIncl 0 ⦋1⦌ :=
      hom_ext fun l ↦ by fin_cases l <;> rfl
    rw [h₂]
    have hleft : (upCollage.{u} n).map (leftIncl 0 ⦋1⦌).op E.1 =
        ⟨(gridsIncl n).app (op ⦋1⦌) u.edge.1.1.2⟩ :=
      congrArg ULift.up (map_leftIncl_joinSimplex (a := op ⦋1⦌) u.edge.1)
    refine (hΦ.fill_leftIncl C E _ hleft).trans ?_
    exact (congrArg (fun τ ↦ Ψ.app (op ⦋1⦌) ⟨τ⟩) hu).trans (SSet.σ_naturality_apply Ψ 0 _)
  have hmap : ∀ (j j' : Fin 3), SimplexCategory.rev.map (SimplexCategory.δ j) =
      SimplexCategory.δ j' →
      SSet.opObjEquiv ((valueSpace S).map (SimplexCategory.δ j).op c) =
        (relativeNerve S.diagram).δ j' (SSet.opObjEquiv c) := fun j j' e ↦ by
    exact (Equiv.apply_symm_apply _ _).trans
      (congrArg (fun θ : ⦋1⦌ ⟶ ⦋2⦌ ↦ (relativeNerve S.diagram).map θ.op (SSet.opObjEquiv c)) e)
  have r₂ : SimplexCategory.rev.map (SimplexCategory.δ (2 : Fin 3)) = SimplexCategory.δ 0 :=
    hom_ext fun l ↦ by fin_cases l <;> rfl
  have r₁ : SimplexCategory.rev.map (SimplexCategory.δ (1 : Fin 3)) = SimplexCategory.δ 1 :=
    hom_ext fun l ↦ by fin_cases l <;> rfl
  have r₀ : SimplexCategory.rev.map (SimplexCategory.δ (0 : Fin 3)) = SimplexCategory.δ 2 :=
    hom_ext fun l ↦ by fin_cases l <;> rfl
  have hq : ∀ c', SSet.Quasicategory (S.diagram.obj c') := S.isQuasicategory
  have := RelativeNerve.isCocartesianEdge_triangle_of_degenerate (SSet.opObjEquiv c)
    (SSet.opObjEquiv (Ψ.app (op ⦋0⦌) ⟨(s.app _ U).1.1.2⟩)) (by
      rw [← hmap 2 0 r₂, hgrid]
      exact (Equiv.apply_symm_apply _ _).trans
        (congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ ↦ (relativeNerve S.diagram).map θ.op _)
          (Subsingleton.elim _ _)))
  rw [← hmap 1 1 r₁, ← hmap 0 2 r₀] at this
  rw [show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl, hend 1 _ (congrArg Subtype.val u.src_eq),
    show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl,
    hend 0 _ (congrArg Subtype.val u.tgt_eq)] at this
  exact this.1 (hU ⟨U⟩)

end PartialGrid

end Canon
