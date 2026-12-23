import Canon.Lemmas.StatementNotions.Supercohomology.CellMaps

/-!
# Maps of cells that are weak equivalences

A map of cells gives a weak equivalence between the objects with cells if cells extend from the
boundary, relative to their images.

## Main definitions

* `HigherFusion.SimplicialCells.Map.ExtendFromBoundary`: cells extend relative to their images.

## Main results

* `HigherFusion.SimplicialCells.Map.ExtendFromBoundary.isWeakEquivalence`: this statement.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat Limits
open FurtherProofs.MultifusionClassification (InvolutiveCat)

namespace HigherFusion.SimplicialCells.Map

variable {W : SimplexCategoryᵒᵖ ⥤ InvolutiveCat.{u}} {C D : SimplicialCells W} (π : C.Map D)

/-- The map on objects with cells. -/
def totalObjects : objects C.total ⟶ objects D.total where
  app n := ↾fun X => ⟨X.base, π.app X.cells⟩
  naturality m n φ := by
    ext X
    exact congrArg (Total.mk _) (π.pull φ X.cells)

/-- Strings of objects with cells are strings of the images with cells on the first object. -/
theorem isPullback_firstVertex (r : SimplexCategoryᵒᵖ) :
    IsPullback (((flipFunctor _ _ _).map
      (Functor.whiskerRight π.total (InvolutiveCat.superspace ⋙ Mod.forget _))).app r)
      (firstVertex C.total r) (firstVertex D.total r) π.totalObjects :=
  .of_right (C.isPullback_firstVertex r) rfl (D.isPullback_firstVertex r)

/-- Cells *extend from the boundary* relative to their images if compatible cells on the proper
faces of an object whose images come from one cell on it are the restrictions of a cell with this
image. -/
def ExtendFromBoundary : Prop :=
  ∀ (n : ℕ) (X : (W.obj (op ⦋n⦌)).carrier) (d : D.cells X)
    (c : ∀ {m} (φ : op ⦋n⦌ ⟶ m), ¬ Function.Surjective φ.unop.toOrderHom →
      C.cells ((W.map φ).1.obj X)),
    (∀ {l m} (φ : op ⦋n⦌ ⟶ l) (ψ : l ⟶ m) (h) (h'), C.pull ψ (c φ h) ≍ c (φ ≫ ψ) h') →
    (∀ {m} (φ : op ⦋n⦌ ⟶ m) (h), π.app (c φ h) = D.pull φ d) →
      ∃ c₀ : C.cells X, π.app c₀ = d ∧ ∀ {m} (φ : op ⦋n⦌ ⟶ m) (h), C.pull φ c₀ = c φ h

variable {π}

theorem ExtendFromBoundary.rlp_totalObjects (h : π.ExtendFromBoundary) :
    SSet.modelCategoryQuillen.I.rlp π.totalObjects := by
  intro A B i hi
  obtain ⟨n⟩ := hi
  refine ⟨fun {a b} sq => ?_⟩
  let X : D.Total (op ⦋n⦌) := SSet.yonedaEquiv b
  let y {m : SimplexCategoryᵒᵖ} (φ : op ⦋n⦌ ⟶ m) (h : ¬ Function.Surjective φ.unop.toOrderHom) :
      C.Total m := a.app m ⟨SSet.stdSimplex.objEquiv.symm φ.unop, h⟩
  have hb {m : SimplexCategoryᵒᵖ} (φ : op ⦋n⦌ ⟶ m) :
      b.app m (SSet.stdSimplex.objEquiv.symm φ.unop) = (D.total.map φ).1.obj X := by
    refine Eq.trans ?_ (NatTrans.naturality_apply b φ (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)))
    rw [SSet.stdSimplex.map_objEquiv_symm, Category.comp_id]
  have hy {m : SimplexCategoryᵒᵖ} (φ : op ⦋n⦌ ⟶ m) (h) :
      (⟨(y φ h).base, π.app (y φ h).cells⟩ : D.Total m) = (D.total.map φ).1.obj X :=
    (congrArg (fun f => f.app m ⟨SSet.stdSimplex.objEquiv.symm φ.unop, h⟩) sq.w).trans (hb φ)
  have hy' {l m : SimplexCategoryᵒᵖ} (φ : op ⦋n⦌ ⟶ l) (ψ : l ⟶ m) (h) (h') :
      (C.total.map ψ).1.obj (y φ h) = y (φ ≫ ψ) h' :=
    (NatTrans.naturality_apply a ψ _).symm
  have hz {m : SimplexCategoryᵒᵖ} (φ : op ⦋n⦌ ⟶ m) (h) : ∃ c : C.cells ((W.map φ).1.obj X.base),
      y φ h = ⟨(W.map φ).1.obj X.base, c⟩ ∧ π.app c = D.pull φ X.cells := by
    have h₁ := hy φ h
    generalize y φ h = Y at h₁ ⊢
    obtain ⟨Y, c⟩ := Y
    obtain ⟨h₁, h₂⟩ := Total.mk.inj h₁
    subst h₁
    exact ⟨c, rfl, eq_of_heq h₂⟩
  choose c hc hd using @hz
  obtain ⟨c₀, h₀, hc₀⟩ := h n X.base X.cells c (fun φ ψ h h' => by
    have h₁ := hy' φ ψ h h'
    rw [hc, hc] at h₁
    exact (Total.mk.inj h₁).2) hd
  refine ⟨⟨⟨SSet.yonedaEquiv.symm (⟨X.base, c₀⟩ : C.Total _), ?_, ?_⟩⟩⟩
  · ext m ⟨s, hs⟩
    obtain ⟨φ, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective s
    exact (congrArg (Total.mk _) (hc₀ φ.op hs)).trans (hc φ.op hs).symm
  · refine SSet.yonedaEquiv.injective ?_
    refine (SSet.yonedaEquiv_comp _ _).trans ?_
    refine (congrArg (π.totalObjects.app _) (SSet.yonedaEquiv.apply_symm_apply _)).trans ?_
    exact congrArg (Total.mk X.base) h₀

/-- **Maps of cells are weak equivalences** if cells extend from the boundary relative to their
images. -/
theorem ExtendFromBoundary.isWeakEquivalence (h : π.ExtendFromBoundary) :
    IsWeakEquivalence (spaceMap π.total) := by
  refine SatakeTheory.AnimatedEquivalence.isWeakEquivalence_diag_map_of_flip _ fun r => ?_
  refine isWeakEquivalence_of_rlp_monomorphisms ?_
  rw [SSet.rlp_monomorphisms]
  exact MorphismProperty.of_isPullback (π.isPullback_firstVertex r).flip h.rlp_totalObjects

end HigherFusion.SimplicialCells.Map
