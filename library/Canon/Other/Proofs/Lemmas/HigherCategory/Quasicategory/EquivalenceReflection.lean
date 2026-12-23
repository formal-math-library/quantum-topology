import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.HomotopyLifts

/-!
# Categorical equivalences reflect equivalences

Maps joined by an invertible homotopy send an edge to equivalences together: the square of the
edge and of the homotopy has two equivalences as opposite sides. So a categorical equivalence of
quasicategories reflects equivalences.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

universe u

namespace SSet

variable {X Y : SSet.{u}}

/-- The source of an invertible homotopy sends an edge to an equivalence when the target does. -/
theorem Homotopy.IsInvertible.isEquivalenceEdge_of_target [Quasicategory X] {f g : Y ⟶ X}
    {H : Homotopy f g} (hH : H.IsInvertible) (e : Y _⦋1⦌)
    (he : IsEquivalenceEdge_o (Edge.mk' (g.app _ e))) :
    IsEquivalenceEdge_o (Edge.mk' (f.app _ e)) := by
  let t : (Δ[1] : SSet.{u}) _⦋1⦌ := stdSimplex.objMk₁ 1
  let x₀ : (Y ⊗ (Δ[1] : SSet.{u})) _⦋2⦌ := (Y.σ 0 e, (Δ[1] : SSet.{u}).σ 1 t)
  let x₁ : (Y ⊗ (Δ[1] : SSet.{u})) _⦋2⦌ := (Y.σ 1 e, (Δ[1] : SSet.{u}).σ 0 t)
  have face : ∀ (x : (Y ⊗ (Δ[1] : SSet.{u})) _⦋2⦌) (i : Fin 3), X.δ i (H.h.app _ x) =
      H.h.app _ (Y.δ i x.1, (Δ[1] : SSet.{u}).δ i x.2) := fun x i ↦
    (NatTrans.naturality_apply H.h _ _).symm
  have hd₀ : X.δ 0 (H.h.app _ x₀) = g.app _ e := by
    refine (face x₀ 0).trans (Eq.trans (congrArg (H.h.app _) (Prod.ext
      (y := ((ι₁ : Y ⟶ Y ⊗ Δ[1]).app _ e))
      (Y.δ_comp_σ_self_apply (i := 0) e) (stdSimplex.objEquiv.injective ?_)))
      (ConcreteCategory.congr_hom (NatTrans.congr_app H.h₁ _) e))
    ext i
    fin_cases i <;> rfl
  have hd₁ : X.δ 1 (H.h.app _ x₀) = H.h.app _ (e, t) := by
    refine (face x₀ 1).trans (congrArg (H.h.app _) (Prod.ext
      (Y.δ_comp_σ_succ_apply (i := 0) e) (stdSimplex.objEquiv.injective ?_)))
    ext i
    fin_cases i <;> rfl
  have hd₂ : X.δ 2 (H.h.app _ x₀) = (H.track (Y.δ 1 e)).edge := by
    refine (face x₀ 2).trans (congrArg (H.h.app _) (Prod.ext ?_
      (stdSimplex.objEquiv.injective ?_)))
    · refine (Y.δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) e).trans ?_
      exact (Edge.id_edge _).symm
    · ext i
      fin_cases i <;> rfl
  have hdiag : IsEquivalenceEdge_o (Edge.mk' (H.h.app _ (e, t))) := by
    rw [← hd₁]
    refine ((Canon.isEquivalenceEdge_triangle (H.h.app _ x₀) ?_).1 ?_)
    · rw [hd₀]; exact he
    · exact isEquivalenceEdge_of_edge_eq hd₂.symm (hH (Y.δ 1 e))
  have h₀ : X.δ 0 (H.h.app _ x₁) = (H.track (Y.δ 0 e)).edge := by
    refine (face x₁ 0).trans (congrArg (H.h.app _) (Prod.ext ?_
      (stdSimplex.objEquiv.injective ?_)))
    · refine (Y.δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl e).trans ?_
      exact (Edge.id_edge _).symm
    · ext i
      fin_cases i <;> rfl
  have h₁ : X.δ 1 (H.h.app _ x₁) = H.h.app _ (e, t) := by
    refine (face x₁ 1).trans (congrArg (H.h.app _) (Prod.ext
      (Y.δ_comp_σ_self_apply (i := 1) e) (stdSimplex.objEquiv.injective ?_)))
    ext i
    fin_cases i <;> rfl
  have h₂ : X.δ 2 (H.h.app _ x₁) = f.app _ e := by
    refine (face x₁ 2).trans (Eq.trans (congrArg (H.h.app _) (Prod.ext
      (y := ((ι₀ : Y ⟶ Y ⊗ Δ[1]).app _ e))
      (Y.δ_comp_σ_succ_apply (i := 1) e) (stdSimplex.objEquiv.injective ?_)))
      (ConcreteCategory.congr_hom (NatTrans.congr_app H.h₀ _) e))
    ext i
    fin_cases i <;> rfl
  rw [← h₂]
  refine (Canon.isEquivalenceEdge_triangle (H.h.app _ x₁) ?_).2 ?_
  · exact isEquivalenceEdge_of_edge_eq h₀.symm (hH (Y.δ 0 e))
  · rw [h₁]; exact hdiag

/-- A categorical equivalence of quasicategories reflects equivalences. -/
theorem IsCategoricalEquivalence_o.isEquivalenceEdge_of_app [Quasicategory X] {f : X ⟶ Y}
    (hf : IsCategoricalEquivalence_o f) (e : X _⦋1⦌)
    (he : IsEquivalenceEdge_o (Edge.mk' (f.app _ e))) : IsEquivalenceEdge_o (Edge.mk' e) := by
  obtain ⟨g, ⟨η, hη⟩, -⟩ := hf
  exact hη.isEquivalenceEdge_of_target e (isEquivalenceEdge_mk'_app he g)

end SSet
