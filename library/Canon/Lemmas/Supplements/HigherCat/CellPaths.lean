/-
Paths of closed cells.
-/
import Canon.Lemmas.HigherCat.ClosedCellsLift
import Canon.Lemmas.HigherCat.LoopingComponentwise
import Canon.Lemmas.Supplements.HigherCat.ArrowPaths
import Canon.Lemmas.FurtherNotions.ClosedCells

/-!
# Paths of closed cells

A closed cell of a functor `A` out of Segal's category is a cell of `A⟨1⟩` with the faces of a unit.
When the unit part of `A` is a union of components, a path of cells between closed ones is a path of
closed cells.  So an arrow of closed cells is an isomorphism as soon as a path of cells joins it to
a degenerate one.

* `Supplements.exists_lift_closedCells`: families of closed cells.
* `Supplements.isIso_homOfEdge_cell_of_path`: the isomorphism.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace FurtherNotions

namespace Supplements

variable {n k : ℕ} {F : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)} {K : Fin n → SimplexCategory}

/-- When the unit part is a componentwise inclusion, a family of cells all of whose vertices are
closed is a family of closed cells. -/
theorem exists_lift_closedCells
    (hF : ∀ M, IsComponentwiseMono ((F.map (SegalGamma.unitHom (1 : ℕ))).app M)) {W : SSet.{u}}
    (γ : W ⟶ (F.obj (1 : ℕ)).obj (op (loopIndex k K)))
    (hγ : ∀ w, closedCells.HasUnitFaces k F K (γ.app (op ⦋0⦌) w)) :
    ∃ q : W ⟶ (closedCells k F).obj (op K), q ≫ closedCells.toCell k F K = γ ∧
      ∀ w, q.app (op ⦋0⦌) w = closedCells.ofCell k F K (γ.app (op ⦋0⦌) w) (hγ w) := by
  obtain ⟨q, hq, hq'⟩ := relLooping.exists_lift k (F.map (SegalGamma.unitHom (1 : ℕ))) K γ
    (γ ≫ (F.map (SegalGamma.zeroHom (1 : ℕ))).app _) fun L φ i hi hφ => by
      obtain ⟨e, he⟩ := (hF (op L)).exists_lift (γ ≫ (F.obj (1 : ℕ)).map φ.op) fun w => by
        refine ⟨((F.obj (0 : ℕ)).map φ.op).app (op ⦋0⦌)
          (closedCells.unitCell F _ (γ.app (op ⦋0⦌) w)), Eq.trans ?_ (hγ w L φ i hi hφ).symm⟩
        exact congrArg (fun t => t.app (op ⦋0⦌) (closedCells.unitCell F _ (γ.app (op ⦋0⦌) w)))
          ((F.map (SegalGamma.unitHom (1 : ℕ))).naturality φ.op)
      have h₁ : (F.map (SegalGamma.unitHom (1 : ℕ))).app (op L) ≫
          (F.map (SegalGamma.zeroHom (1 : ℕ))).app (op L) = 𝟙 _ := by
        rw [← NatTrans.comp_app, ← F.map_comp, SegalGamma.unitHom_comp_zeroHom, F.map_id,
          NatTrans.id_app]
      rw [Category.assoc, Category.assoc, ← NatTrans.naturality, ← NatTrans.naturality_assoc,
        ← Category.assoc, ← he, Category.assoc, reassoc_of% h₁]
  refine ⟨q, hq, fun w => (hq' w _ _ rfl rfl (hγ w)).trans
    (closedCells.ofCell_eq_ofParallel k F K _ (hγ w)).symm⟩

section Arrows

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + k)}

/-- An arrow of closed cells that a path of cells joins to a degenerate one is an isomorphism. -/
theorem isIso_homOfEdge_cell_of_path
    (hA : ∀ M, IsComponentwiseMono ((A.map (SegalGamma.unitHom (1 : ℕ))).app M))
    {q : ((A.obj (1 : ℕ)).obj (op (ClosedCells.index k ⦋1⦌))) _⦋0⦌} (h : ClosedCells.IsClosed k A q)
    {z : ((A.obj (1 : ℕ)).obj (op (loopIndex k (zeroIndex 1)))) _⦋0⦌}
    (hz : closedCells.HasUnitFaces k A (zeroIndex 1) z)
    (e : ((A.obj (1 : ℕ)).obj (op (ClosedCells.index k ⦋1⦌))) _⦋1⦌)
    (h₀ : ((A.obj (1 : ℕ)).obj _).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e = q)
    (h₁ : ((A.obj (1 : ℕ)).obj _).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e =
      ((A.obj (1 : ℕ)).map (loopIndexMap k (toZero ((consFunctor 0).obj
        (⦋1⦌, zeroIndex 0)))).op).app (op ⦋0⦌) z)
    {x y : (closedCells k (n := 1) A).Obj}
    (hs : edgeSource (ClosedCells.space k A) (ClosedCells.cell h) =
      (closedCells k (n := 1) A).objZero x)
    (ht : edgeTarget (ClosedCells.space k A) (ClosedCells.cell h) =
      (closedCells k (n := 1) A).objZero y) :
    IsIso (hoCat.homOfEdge (ClosedCells.cell h) hs ht) := by
  let X := closedCells k (n := 1) A
  let c : (A.obj (1 : ℕ)).obj (op (ClosedCells.index k ⦋1⦌)) _⦋0⦌ := ((A.obj (1 : ℕ)).map
      (loopIndexMap k (toZero ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)))).op).app (op ⦋0⦌) z
  have hc : ClosedCells.IsClosed k A c := ClosedCells.hasUnitFaces_map _ hz
  obtain ⟨T, -, hT⟩ := exists_lift_closedCells hA (SSet.yonedaEquiv.symm e) fun w => by
    obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective w
    fin_cases i
    · exact h₀.symm ▸ h
    · exact h₁.symm ▸ hc
  have hT' : ∀ {i : Fin 2} {r} (hr : ClosedCells.IsClosed k A r),
      ((A.obj (1 : ℕ)).obj _).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op e = r →
      intervalVertex i ≫ T = SSet.const (ClosedCells.cell hr) := fun {i r} hr h => by
    refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans
      (Eq.trans ?_ (SSet.yonedaEquiv_const _).symm))
    have e : SSet.yonedaEquiv (intervalVertex i) = SSet.stdSimplex.obj₀Equiv.symm i :=
      SSet.yonedaEquiv_const _
    exact (congrArg (T.app (op ⦋0⦌)) e).trans ((hT _).trans (ClosedCells.cell_congr _ hr h))
  -- the degenerate arrow is an identity
  have hσ : ClosedCells.cell hc =
      (X.zeroSlice.σ 0).app (op ⦋0⦌) (X.objZero (ClosedCells.obj hz)) := by
    refine (ClosedCells.map_ofCell _ z hz).symm.trans ?_
    refine Eq.trans ?_ (congrArg (fun t => t.app (op ⦋0⦌) (ClosedCells.obj hz)) (X.map_comp _ _))
    exact congrArg (fun t => (X.map t).app (op ⦋0⦌) (ClosedCells.obj hz))
      (Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _))
  have hs' : edgeSource X.zeroSlice (ClosedCells.cell hc) = X.objZero (ClosedCells.obj hz) :=
    hσ ▸ mapSpace.edgeSource_σ _ _
  have ht' : edgeTarget X.zeroSlice (ClosedCells.cell hc) = X.objZero (ClosedCells.obj hz) :=
    hσ ▸ mapSpace.edgeTarget_σ _ _
  have : IsIso (hoCat.homOfEdge (ClosedCells.cell hc) hs' ht') := by
    rw [hoCat.homOfEdge_congr _ hσ hs' ht' (hσ ▸ hs') (hσ ▸ ht'), hoCat.homOfEdge_σ]
    infer_instance
  exact isIso_homOfEdge_of_path T (hT' h h₀) (hT' hc h₁) hs ht hs' ht'

end Arrows

end Supplements
