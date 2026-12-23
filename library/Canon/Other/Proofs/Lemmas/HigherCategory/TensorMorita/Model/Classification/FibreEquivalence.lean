import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoreKan
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.InvertibleHomotopy
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# Equivalences in the fibres of an inner fibration

In a fibre of an inner fibration which lifts horns of index `0` with invertible first edge, an
edge is an equivalence as soon as it is one in the total space: inverses are found by lifting
horns over a degenerate triangle.
-/

open CategoryTheory Simplicial Opposite

universe u

namespace SSet

variable {V V' W : SSet.{u}} [Quasicategory V] {F : V ⟶ V'} (hF : HasEquivalenceHornLifts F)
  {j : W ⟶ V} [Mono j] {o : V' _⦋0⦌} (hj : j ≫ F = const o)
  (hl : ∀ u : (Δ[2] : SSet.{u}) ⟶ V, u ≫ F = const o → ∃ w, w ≫ j = u)

include hF hj hl

omit [Quasicategory V] in
/-- An edge of the fibre which is an equivalence in the total space is the first edge of a triangle
of the fibre with degenerate long edge. -/
theorem exists_triangle_of_fibre (e : W _⦋1⦌)
    (he : IsEquivalenceEdge_o (Edge.mk' (j.app _ e))) :
    ∃ t : W _⦋2⦌, W.δ 2 t = e ∧ W.δ 1 t = W.σ 0 (W.δ 1 e) := by
  have hw : stdSimplex.{u}.δ (1 : Fin 2) ≫ yonedaEquiv.symm e =
      stdSimplex.{u}.δ (1 : Fin 2) ≫ yonedaEquiv.symm (W.σ 0 (W.δ 1 e)) := by
    refine (yonedaEquiv_symm_naturality_left _ e).trans
      (Eq.trans ?_ (yonedaEquiv_symm_naturality_left _ _).symm)
    exact congrArg yonedaEquiv.symm (W.δ_comp_σ_succ_apply 0 (W.δ 1 e)).symm
  let φ : (Λ[2, 0] : SSet.{u}) ⟶ W :=
    horn₂₀.isPushout.desc (yonedaEquiv.symm e) (yonedaEquiv.symm (W.σ 0 (W.δ 1 e))) hw
  have hfirst : φ.app _ (hornFirstEdge 0) = e := by
    have h' : hornFirstEdge 0 = yonedaEquiv horn₂₀.ι₀₁.{u} := by
      refine Subtype.ext ?_
      refine Eq.trans ?_ (congrArg yonedaEquiv (horn.ι_ι (0 : Fin 3) 2 (by decide))).symm
      exact stdSimplex.objEquiv.injective (by ext k; fin_cases k <;> rfl)
    rw [h', ← yonedaEquiv_comp, horn₂₀.isPushout.inl_desc, Equiv.apply_symm_apply]
  obtain ⟨τ, hτ, hτF⟩ := hF (φ ≫ j) (const o)
    (by rw [Category.assoc, hj, comp_const, comp_const])
    (by rw [show (φ ≫ j).app _ (hornFirstEdge 0) = j.app _ e from congrArg (j.app _) hfirst]
        exact he)
  obtain ⟨w, rfl⟩ := hl τ hτF
  have hface : ∀ (i : Fin 3) (hi : i ≠ 0),
      W.δ i (yonedaEquiv w) = yonedaEquiv (horn.ι 0 i hi ≫ φ) := fun i hi ↦ by
    refine (yonedaEquiv.symm.injective ?_)
    rw [Equiv.symm_apply_apply]
    refine (yonedaEquiv_symm_naturality_left _ _).symm.trans ?_
    rw [Equiv.symm_apply_apply]
    refine (cancel_mono j).1 ?_
    rw [Category.assoc, Category.assoc, ← hτ]
    exact (horn.ι_ι_assoc 0 i hi _).symm
  refine ⟨yonedaEquiv w, (hface 2 (by decide)).trans ?_, (hface 1 (by decide)).trans ?_⟩
  · exact (congrArg yonedaEquiv (horn₂₀.isPushout.inl_desc _ _ hw)).trans
      (Equiv.apply_symm_apply _ _)
  · exact (congrArg yonedaEquiv (horn₂₀.isPushout.inr_desc _ _ hw)).trans
      (Equiv.apply_symm_apply _ _)

/-- An edge of the fibre which is an equivalence in the total space is one in the fibre. -/
theorem isEquivalenceEdge_of_fibre [Quasicategory W] (e : W _⦋1⦌)
    (he : IsEquivalenceEdge_o (Edge.mk' (j.app _ e))) : IsEquivalenceEdge_o (Edge.mk' e) := by
  have hσ : ∀ x : W _⦋0⦌, IsEquivalenceEdge_o (Edge.mk' (W.σ 0 x)) := isEquivalenceEdge_σ
  obtain ⟨t, ht₂, ht₁⟩ := exists_triangle_of_fibre hF hj hl e he
  have hδ : ∀ i, V.δ i (j.app _ t) = j.app _ (W.δ i t) := fun i ↦
    (NatTrans.naturality_apply j _ t).symm
  have hg : IsEquivalenceEdge_o (Edge.mk' (j.app _ (W.δ 0 t))) := by
    rw [← hδ]
    refine (Canon.isEquivalenceEdge_triangle_left _ ?_).2 ?_
    · rw [hδ, ht₂]
      exact he
    · rw [hδ, ht₁]
      exact isEquivalenceEdge_mk'_app (hσ _) j
  obtain ⟨t', ht'₂, ht'₁⟩ := exists_triangle_of_fibre hF hj hl (W.δ 0 t) hg
  have hinv : IsEquivalenceEdge_o (Edge.mk' (W.δ 0 t)) := by
    rw [← ht'₂]
    exact isEquivalenceEdge_of_triangles t' t ht'₂ (by rw [ht'₁]; exact hσ _)
      (by rw [ht₁]; exact hσ _)
  rw [← ht₂]
  exact (Canon.isEquivalenceEdge_triangle t hinv).2 (by rw [ht₁]; exact hσ _)

/-- Simplices of the fibre with image in the core lie in the core. -/
theorem preimage_core_le_of_fibre [Quasicategory W] : (core V).preimage j ≤ core W :=
  fun _ s hs f ↦ isEquivalenceEdge_of_fibre hF hj hl _ (by
    rw [NatTrans.naturality_apply j f.op s]
    exact hs f)

end SSet
