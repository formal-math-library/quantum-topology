import Canon.HigherFusion.Condensation.Completeness
import Canon.Lemmas.HigherCat.FirstDirection
import Canon.Lemmas.HigherFusion.Condensation.MonadExtension
import Canon.Lemmas.FurtherTheory.Condensation.UnitRetraction

/-!
# A 2-condensation monad whose arrow is not idempotent splits

The condensation of the delooping of monotone partial bijections with arrows `g = 0` and `f = 1`
extends to the walking 2-condensation.  Its monad has the arrow `e = 1`, the composite of `f`
with `g`: it is no identity and `e ≫ e = 2` is not `e`, so this monad is of a kind that no
category with identity 2-arrows has.  It splits.

## Main results

* `FurtherTheory.Condensation.exists_monad_arrow`: the arrow of the monad of a free model.
* `FurtherTheory.Condensation.exists_splits_unitRetraction`
-/

universe u

open CategoryTheory Limits Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherFusion

namespace FurtherTheory.Condensation

variable {W : NUpleSimplicialSpace.{u} 2}

/-- The two short edges of a simplex `(2, 0)`. -/
abbrev shortEdge (W : NUpleSimplicialSpace.{u} 2) (v : Fin 3)
    (t : (W.obj (op (firstIndex 1 ⦋2⦌))) _⦋0⦌) : (W.obj (op (firstIndex 1 ⦋1⦌))) _⦋0⦌ :=
  (W.map (firstHom 1 (SimplexCategory.δ v)).op).app (op ⦋0⦌) t

/-- The ends of a side of a simplex `(2, 0)` are its vertices. -/
theorem map_firstVertex_shortEdge (v : Fin 3) (w : Fin 2)
    (t : (W.obj (op (firstIndex 1 ⦋2⦌))) _⦋0⦌) :
    (W.map (firstVertex 1 (a := ⦋1⦌) w).op).app (op ⦋0⦌) (shortEdge W v t) =
      (W.map (firstVertex 1 (a := ⦋2⦌) (v.succAbove w)).op).app (op ⦋0⦌) t := by
  rw [← NatTrans.comp_app_apply, ← W.map_comp, ← op_comp, firstVertex_comp_firstHom]
  rfl

/-- An arrow whose two ends lie in the component of `X` is an arrow of the monad. -/
theorem exists_monad_edge (i : condensationPresentation.{u} 2 ⟶ W)
    (e : (W.obj (op (firstIndex 1 ⦋1⦌))) _⦋0⦌)
    (h : ∀ v : Fin 2, SSet.π₀.mk ((W.map (firstVertex 1 (a := ⦋1⦌) v).op).app (op ⦋0⦌) e) =
      SSet.π₀.mk (objMap i (condensationPresentationX 2))) :
    ∃ e' : ((modelMonad i).obj (op (firstIndex 1 ⦋1⦌))) _⦋0⦌,
      ((modelMonadι i).app (op (firstIndex 1 ⦋1⦌))).app (op ⦋0⦌) e' = e := by
  refine ⟨⟨e, fun v => mem_componentsSubcomplex_zero.2 (Set.mem_singleton_iff.2 ?_)⟩, rfl⟩
  obtain ⟨w, rfl⟩ : ∃ w, v = firstVertex 1 (a := ⦋1⦌) w := by
    refine ⟨(v 0).toOrderHom 0, funext fun j => ?_⟩
    induction j using Fin.cases with
    | zero => exact SimplexCategory.eq_const_of_zero _
    | succ j => exact Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _
  exact h w

/-- **The arrow of a 2-condensation monad.** In a free model the condensation monad has an arrow
that is the long side of a simplex whose short sides are, up to paths, the arrows `f` and `g` of
the condensation. -/
theorem exists_monad_arrow (i : condensationPresentation.{u} 2 ⟶ W) (hi : IsFreeOn i) :
    ∃ (s : (W.obj (op (firstIndex 1 ⦋2⦌))) _⦋0⦌)
      (e : ((modelMonad i).obj (op (firstIndex 1 ⦋1⦌))) _⦋0⦌),
      SSet.π₀.mk (shortEdge W 2 s) = SSet.π₀.mk (shortEdge W 0
          ((i.app (op (firstIndex 1 ⦋2⦌))).app (op ⦋0⦌) (Condensation.shapeTriangle 1))) ∧
        SSet.π₀.mk (shortEdge W 0 s) = SSet.π₀.mk (shortEdge W 2
          ((i.app (op (firstIndex 1 ⦋2⦌))).app (op ⦋0⦌) (Condensation.shapeTriangle 1))) ∧
        ((modelMonadι i).app (op (firstIndex 1 ⦋1⦌))).app (op ⦋0⦌) e = shortEdge W 1 s := by
  let T := (i.app (op (firstIndex 1 ⦋2⦌))).app (op ⦋0⦌) (Condensation.shapeTriangle 1)
  have hv : ∀ v : Fin 3, (W.map (firstVertex 1 (a := ⦋2⦌) v).op).app (op ⦋0⦌) T =
      objMap i (((condensationPresentation.{u} 2).map (firstVertex 1 (a := ⦋2⦌) v).op).app (op ⦋0⦌)
        (Condensation.shapeTriangle 1)) := fun v =>
    (congrArg (fun f => f.app (op ⦋0⦌) (Condensation.shapeTriangle 1))
      (i.naturality (firstVertex 1 (a := ⦋2⦌) v).op)).symm
  have h₀ := (hv 0).trans (congrArg (objMap i) (Condensation.map_firstVertex_zero_shapeTriangle 1))
  have h₁ := (hv 1).trans (congrArg (objMap i) (Condensation.map_firstVertex_one_shapeTriangle 1))
  have h₂ := (hv 2).trans (congrArg (objMap i) (Condensation.map_firstVertex_two_shapeTriangle 1))
  -- a degeneracy of an object of the first direction
  let up : W.Obj → (W.obj (op (firstIndex 1 ⦋0⦌))) _⦋0⦌ := fun z =>
    (W.map (toZero (firstIndex 1 ⦋0⦌)).op).app (op ⦋0⦌) z
  have face : ∀ (w : Fin 2) (a : (W.obj (op (firstIndex 1 ⦋1⦌))) _⦋0⦌),
      (W.map (firstHom 1 (SimplexCategory.δ w)).op).app (op ⦋0⦌) a =
        up ((W.map (firstVertex 1 (a := ⦋1⦌) w.rev).op).app (op ⦋0⦌) a) := by
    intro w a
    dsimp only [up]
    rw [← NatTrans.comp_app_apply, ← W.map_comp, ← op_comp]
    refine congrArg (fun q => (W.map (Quiver.Hom.op q)).app (op ⦋0⦌) a) ?_
    funext j
    induction j using Fin.cases with
    | zero =>
      apply SimplexCategory.Hom.ext
      ext x
      fin_cases w <;> fin_cases x <;> rfl
    | succ j => exact Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _
  obtain ⟨s₀, hs₂', hs₀'⟩ := Condensation.exists_segalTriangle
    (Y := W.curry ⋙ (evaluation _ _).obj (op (zeroIndex 1)))
    (IsNUpleSegal.isSegalSpace_curry_comp_evaluation hi.1.1.1 (zeroIndex 1))
    (shortEdge W 0 T) (shortEdge W 2 T) (by
      refine (face 0 _).trans (Eq.trans ?_ (face 1 _).symm)
      rw [map_firstVertex_shortEdge, map_firstVertex_shortEdge]
      exact congrArg up (h₂.trans h₀.symm))
  obtain ⟨s, hs₂, hs₀⟩ : ∃ s : (W.obj (op (firstIndex 1 ⦋2⦌))) _⦋0⦌,
      SSet.π₀.mk (shortEdge W 2 s) = SSet.π₀.mk (shortEdge W 0 T) ∧
        SSet.π₀.mk (shortEdge W 0 s) = SSet.π₀.mk (shortEdge W 2 T) := ⟨s₀, hs₂', hs₀'⟩
  have hend : ∀ (v : Fin 3) (w : Fin 2) (s : (W.obj (op (firstIndex 1 ⦋2⦌))) _⦋0⦌)
      (a : (W.obj (op (firstIndex 1 ⦋1⦌))) _⦋0⦌), SSet.π₀.mk (shortEdge W v s) = SSet.π₀.mk a →
      SSet.π₀.mk ((W.map (firstVertex 1 (a := ⦋2⦌) (v.succAbove w)).op).app (op ⦋0⦌) s) =
        SSet.π₀.mk ((W.map (firstVertex 1 (a := ⦋1⦌) w).op).app (op ⦋0⦌) a) := fun v w s a h => by
    have h' := congrArg (SSet.mapπ₀ (W.map (firstVertex 1 (a := ⦋1⦌) w).op)) h
    erw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h'
    rw [← map_firstVertex_shortEdge v w s]
    exact h'
  obtain ⟨e, he⟩ := exists_monad_edge i (shortEdge W 1 s) (fun v => by
    rw [map_firstVertex_shortEdge]
    fin_cases v
    · refine (hend 2 0 s _ hs₂).trans ?_
      rw [map_firstVertex_shortEdge]
      exact congrArg SSet.π₀.mk h₁
    · refine (hend 0 1 s _ hs₀).trans ?_
      rw [map_firstVertex_shortEdge]
      exact congrArg SSet.π₀.mk h₁)
  exact ⟨s, e, hs₂, hs₀, he⟩

/-- A map of a free model over the condensation `g = 0`, `f = 1` sends the arrow of the monad to
`1`. -/
theorem app_monad_arrow_eq (i : condensationPresentation.{u} 2 ⟶ W)
    (G : W ⟶ juxtapositionDeloop.{u}) (hG : i ≫ G = unitRetraction)
    (s : (W.obj (op (firstIndex 1 ⦋2⦌))) _⦋0⦌)
    (h₂ : SSet.π₀.mk (shortEdge W 2 s) = SSet.π₀.mk (shortEdge W 0
      ((i.app (op (firstIndex 1 ⦋2⦌))).app (op ⦋0⦌) (Condensation.shapeTriangle 1))))
    (h₀ : SSet.π₀.mk (shortEdge W 0 s) = SSet.π₀.mk (shortEdge W 2
      ((i.app (op (firstIndex 1 ⦋2⦌))).app (op ⦋0⦌) (Condensation.shapeTriangle 1)))) :
    (G.app (op (firstIndex 1 ⦋1⦌))).app (op ⦋0⦌) (shortEdge W 1 s) = oneEdge := by
  have nat : ∀ (v : Fin 3) (t : (W.obj (op (firstIndex 1 ⦋2⦌))) _⦋0⦌),
      (G.app (op (firstIndex 1 ⦋1⦌))).app (op ⦋0⦌) (shortEdge W v t) =
        shortEdge juxtapositionDeloop.{u} v ((G.app (op (firstIndex 1 ⦋2⦌))).app (op ⦋0⦌) t) :=
    fun v t => congrArg (fun f => f.app (op ⦋0⦌) t)
      (G.naturality (firstHom 1 (SimplexCategory.δ v)).op)
  have hT : (G.app (op (firstIndex 1 ⦋2⦌))).app (op ⦋0⦌)
      ((i.app (op (firstIndex 1 ⦋2⦌))).app (op ⦋0⦌) (Condensation.shapeTriangle 1)) =
        unitChain := by
    change generatorValue ((pushout.inl _ _ ≫ pushout.inl _ _) ≫ i ≫ G) = _
    erw [hG]
    simp only [unitRetraction, Category.assoc]
    erw [pushout.inl_desc, pushout.inl_desc, generatorValue_desc]
  have val : ∀ {a b : (W.obj (op (firstIndex 1 ⦋1⦌))) _⦋0⦌}, SSet.π₀.mk a = SSet.π₀.mk b →
      (G.app (op (firstIndex 1 ⦋1⦌))).app (op ⦋0⦌) a =
        (G.app (op (firstIndex 1 ⦋1⦌))).app (op ⦋0⦌) b := fun h => by
    have := congrArg (discreteHomEquiv (G.app (op (firstIndex 1 ⦋1⦌)))) h
    erw [discreteHomEquiv_mk, discreteHomEquiv_mk] at this
    exact this
  let c : ComposableArrows (JuxtapositionRow.{u} ⦋0⦌) 2 :=
    (G.app (op (firstIndex 1 ⦋2⦌))).app (op ⦋0⦌) s
  have e₂ : shortEdge juxtapositionDeloop.{u} 2 c = shortEdge juxtapositionDeloop.{u} 0 unitChain :=
    ((nat 2 s).symm.trans (val h₂)).trans ((nat 0 _).trans (congrArg _ hT))
  have e₀ : shortEdge juxtapositionDeloop.{u} 0 c = shortEdge juxtapositionDeloop.{u} 2 unitChain :=
    ((nat 0 s).symm.trans (val h₀)).trans ((nat 2 _).trans (congrArg _ hT))
  have hc : c = ComposableArrows.mk₂ (X₀ := ⟨⟩) (X₁ := ⟨⟩) (X₂ := ⟨⟩) oneString
      (JuxtapositionRow.zeroString 0) := by
    refine ComposableArrows.ext₂_of_arrow ?_ ?_
    · exact congrArg (fun q : ComposableArrows (JuxtapositionRow.{u} ⦋0⦌) 1 =>
        Arrow.mk (q.map' 0 1)) e₂
    · exact congrArg (fun q : ComposableArrows (JuxtapositionRow.{u} ⦋0⦌) 1 =>
        Arrow.mk (q.map' 0 1)) e₀
  refine (nat 1 s).trans ?_
  change shortEdge juxtapositionDeloop.{u} 1 c = _
  rw [hc]
  refine ComposableArrows.ext₁ rfl rfl ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact Category.comp_id oneArrow.{u}

/-- **A monad with a non-idempotent arrow splits.** In a complete 2-fold Segal space some
condensation monad has as its arrow an arrow `e` with `e ≠ 𝟙` and `e ≫ e ≠ e`, and splits. -/
theorem exists_splits_unitRetraction :
    ∃ (φ : walkingCondensationMonad.{u} 2 ⟶ juxtapositionDeloop.{u})
      (e : ((walkingCondensationMonad.{u} 2).obj (op (firstIndex 1 ⦋1⦌))) _⦋0⦌),
      (φ.app (op (firstIndex 1 ⦋1⦌))).app (op ⦋0⦌) e = oneEdge ∧
        Splits (coherentNat.ofNatTrans φ) := by
  have hi := isFreeOn_condensationShapeUnit.{u} 2
  obtain ⟨c, hc⟩ := (hi.2 _ isCompleteNFoldSegal_juxtapositionDeloop).bijective_mapπ₀.2
    (SSet.π₀.mk (coherentNat.ofNatTrans unitRetraction.{u}))
  obtain ⟨ψ, rfl⟩ := c.mk_surjective
  obtain ⟨G, rfl⟩ := exists_natTrans_eq_of_discrete (V := catDoubleNerve juxtapositionCat.{u}) ψ
  have hG : condensationShapeUnit 2 ≫ G = unitRetraction := natTrans_eq_of_π₀_mk_eq
    (((SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk (coherentNat.precomp_ofNatTrans
      (condensationShapeUnit.{u} 2) G))).symm.trans hc)
  obtain ⟨s, e, h₂, h₀, he⟩ := exists_monad_arrow _ hi
  refine ⟨walkingCondensationMonadι 2 ≫ G, e, ?_, coherentNat.ofNatTrans G,
    congrArg SSet.π₀.mk (coherentNat.precomp_ofNatTrans _ _)⟩
  exact (congrArg ((G.app _).app (op ⦋0⦌)) he).trans (app_monad_arrow_eq _ G hG s h₂ h₀)

end FurtherTheory.Condensation
