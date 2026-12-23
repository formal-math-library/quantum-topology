import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.LeafDetection

/-!
# CoCartesian edges of a family and their components

In a coCartesian family of symmetric monoidal infinity-categories an edge is coCartesian when its
components at the single positions of its end are.

See more: Lurie, *Higher algebra*, Remark 2.1.2.19.

## Main results

* `RefinedNotions.isCoCartesianEdge_of_components`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace RefinedNotions

variable {X S : SSet.{u}} [Quasicategory S] {p : X ⟶ S ⊗ NFin.{u}}

/-- **An edge is coCartesian when its composites with coCartesian projections to the positions
are**, whatever it does in the base. -/
theorem isCoCartesianEdge_of_components (hp : IsCoCartesianFamily p) {e : X _⦋1⦌} {s : S _⦋0⦌}
    {n : ℕ} (he : p.app _ (X.δ 0 e) = (s, NFin.pt n))
    (h : ∀ i : Fin n, ∃ t : X _⦋2⦌, X.δ 2 t = e ∧
      p.app _ (X.δ 0 t) = (S.σ 0 s, (NFin.rho n i).edge) ∧
        IsCoCartesianEdge p (X.δ 0 t) ∧ IsCoCartesianEdge p (X.δ 1 t)) :
    IsCoCartesianEdge p e := by
  have := quasicategory_tensor_NFin S
  obtain ⟨c, hc₁, hcp, hc⟩ := hp.1.2 (X.δ 1 e) (p.app _ e) (δ_naturality_apply p 1 e).symm
  obtain ⟨a, ha₂, ha₁, hap⟩ := hc.exists_two_simplex e hc₁.symm ((S ⊗ NFin.{u}).σ 1 (p.app _ e))
    ((δ_comp_σ_succ_apply 1 _).trans hcp.symm) (δ_comp_σ_self_apply 1 _)
  have hu : p.app _ (X.δ 0 a) = (S ⊗ NFin.{u}).σ 0 (s, NFin.pt n) := by
    rw [δ_naturality_apply, hap, ← he, δ_naturality_apply]
    exact δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl _
  rw [← ha₁]
  refine IsCoCartesianEdge.long_of_triangle hp.1.1 a (ha₂.symm ▸ hc)
    (LanglandsTheory.isCoCartesianEdge_of_positions hp (n := n) (b := s) (congrArg Prod.fst hu) ?_
      fun i => ?_)
  · rw [δ_naturality_apply, hu]
    exact congrArg Prod.snd (δ_comp_σ_self_apply (S := S ⊗ NFin.{u}) (0 : Fin 1) (s, NFin.pt n))
  · obtain ⟨t, ht₂, htp, ht₀, ht₁⟩ := h i
    obtain ⟨b, hb₂, hb₁, hbp⟩ := hc.exists_two_simplex (X.δ 1 t) (by
        rw [hc₁, ← ht₂]
        exact (δ_comp_δ_apply (S := X) (i := (1 : Fin 2)) (j := (1 : Fin 2)) le_rfl t).symm)
      (p.app _ t)
      (by rw [← δ_naturality_apply, ht₂, hcp]) (δ_naturality_apply p 1 t).symm
    obtain ⟨r, hr₁, hr₂, hr₃, hrp⟩ := hc.exists_three_simplex t b a ha₂ (hb₂.trans ha₂.symm)
      (ht₂.trans ha₁.symm) hb₁.symm ((S ⊗ NFin.{u}).σ 1 (p.app _ t))
      (δ_comp_σ_self_apply (1 : Fin 3) _) ((δ_comp_σ_succ_apply (1 : Fin 3) _).trans hbp.symm) (by
        rw [hap, ← ht₂, δ_naturality_apply]
        exact δ_comp_σ_of_gt_apply (i := (2 : Fin 3)) (j := (1 : Fin 2)) (by decide) _)
    have h₀ : X.δ 0 (X.δ 0 r) = X.δ 0 t := by
      rw [← hr₁]
      exact (δ_comp_δ_apply (S := X) (i := (0 : Fin 3)) (j := (0 : Fin 3)) le_rfl r).symm
    have h₁ : X.δ 1 (X.δ 0 r) = X.δ 0 b := by
      rw [← hr₂]
      exact (δ_comp_δ_apply (S := X) (i := (0 : Fin 3)) (j := (1 : Fin 3)) (Fin.zero_le _) r).symm
    refine ⟨X.δ 0 r, ?_, ?_, h₀.symm ▸ ht₀, ?_, h₁.symm ▸ IsCoCartesianEdge.second_of_triangle
      hp.1.1 b (hb₂.symm ▸ hc) (hb₁.symm ▸ ht₁)⟩
    · rw [← hr₃]
      exact (δ_comp_δ_apply (S := X) (i := (0 : Fin 3)) (j := (2 : Fin 3)) (Fin.zero_le _) r).symm
    · have h : p.app _ (X.δ 0 r) = (S ⊗ NFin.{u}).σ 0 (S.σ 0 s, (NFin.rho n i).edge) := by
        rw [δ_naturality_apply, hrp, ← htp, δ_naturality_apply]
        exact δ_comp_σ_of_le_apply (i := (0 : Fin 3)) (j := (0 : Fin 2)) le_rfl _
      refine (congrArg Prod.fst h).trans (Eq.trans (b := S.σ 0 (S.σ 0 s)) rfl ?_)
      exact (S.map_comp_apply (SimplexCategory.σ 0).op (SimplexCategory.σ 0).op s).symm.trans
        (congrArg (fun φ : ⦋2⦌ ⟶ ⦋0⦌ => S.map φ.op s) (Subsingleton.elim _ _))
    · rw [h₀, htp]

end RefinedNotions
