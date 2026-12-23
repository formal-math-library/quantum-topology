import Canon.Other.Proofs.Lemmas.HigherCategory.Discrete.Homotopy

/-!
# Spaces deformed to constant simplices

A space with an endomorphism which is homotopic to the identity and turns every simplex into one
degenerate at its first vertex is homotopy discrete: the endomorphism factors through the set of
components.

## Main results

* `Canon.isHomotopyDiscrete_of_isHomotopic_id`: such a space is homotopy discrete.
-/

open CategoryTheory Simplicial Opposite

namespace Canon

/-- A space with an endomorphism homotopic to the identity whose values are all degenerate at
their first vertex is homotopy discrete. -/
theorem isHomotopyDiscrete_of_isHomotopic_id {S : SSet.{0}} {E : S ⟶ S}
    (hE : IsHomotopic E (𝟙 S))
    (hc : ∀ {L : SimplexCategoryᵒᵖ} (x : S.obj L),
      S.map (SimplexCategory.const L.unop L.unop 0).op (E.app L x) = E.app L x) :
    IsHomotopyDiscrete S := by
  have hφ : ∀ (x y : S _⦋0⦌) (_ : SSet.Edge x y), E.app _ x = E.app _ y := by
    intro x y e
    have hδ : ∀ i, E.app _ (S.δ i e.edge) =
        S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op (E.app _ e.edge) := fun i ↦ by
      rw [SimplicialObject.δ_def, NatTrans.naturality_apply]
      conv_lhs => rw [← hc e.edge]
      rw [← Functor.map_comp_apply, ← op_comp]
      refine congrArg (fun g : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ ↦ S.map g.op _) ?_
      ext k
      rfl
    exact (congrArg (fun z ↦ E.app _ z) e.src_eq).symm.trans
      ((hδ 1).trans ((hδ 0).symm.trans (congrArg (fun z ↦ E.app _ z) e.tgt_eq)))
  let φ : SSet.π₀ S → S _⦋0⦌ := SSet.π₀.lift (fun x ↦ E.app _ x) hφ
  let ι : discreteSSet (SSet.π₀ S) ⟶ S :=
    { app := fun L ↦ ↾fun c ↦ S.map (SimplexCategory.const L.unop ⦋0⦌ 0).op (φ c)
      naturality := fun L L' g ↦ ConcreteCategory.hom_ext _ _ fun c ↦ by
        show S.map (SimplexCategory.const L'.unop ⦋0⦌ 0).op (φ c) =
          S.map g (S.map (SimplexCategory.const L.unop ⦋0⦌ 0).op (φ c))
        rw [← Functor.map_comp_apply]
        exact congrArg (fun h : L'.unop ⟶ ⦋0⦌ ↦ S.map h.op (φ c)) (Subsingleton.elim _ _) }
  refine ⟨SSet.π₀ S, toDiscrete id, IsWeakEquivalence.of_isHomotopic (g := ι) ?_ ?_⟩
  · refine (IsHomotopic.of_eq ?_).trans hE
    refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    show S.map _ (φ (SSet.π₀.mk (firstVertex x))) = E.app L x
    rw [show φ (SSet.π₀.mk (firstVertex x)) = E.app _ (firstVertex x) from SSet.π₀.lift_mk _ _ _,
      firstVertex, NatTrans.naturality_apply, ← Functor.map_comp_apply, ← op_comp]
    refine Eq.trans ?_ (hc x)
    refine congrArg (fun g : L.unop ⟶ L.unop ↦ S.map g.op _) ?_
    ext k
    rfl
  · refine IsHomotopic.of_eq (discreteSSet_hom_ext fun c ↦ ?_)
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective (X := S) c
    show id (SSet.π₀.mk (firstVertex (S.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
      (φ (SSet.π₀.mk x))))) = SSet.π₀.mk x
    rw [show φ (SSet.π₀.mk x) = E.app _ x from SSet.π₀.lift_mk _ _ _, id, firstVertex,
      ← Functor.map_comp_apply, ← op_comp]
    have h := congrArg (SSet.mapπ₀ (evalVertex x S)) hE
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, evalVertex_ihomVertex, evalVertex_ihomVertex] at h
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 =
      𝟙 (⦋0⦌ : SimplexCategory) from Subsingleton.elim _ _]
    simpa using h

end Canon
