/-
Webs that contain no local picture killed by a state sum.
-/
import Canon.Lemmas.WebCategory.StateSum

/-!
# Local pictures killed by a state sum

When a strand model respects planar isotopy, a web with non-zero operator on some state contains
no picture whose operator vanishes on all states.
-/

universe u v

open PresentedBicategory

namespace Skein.PlanarWebSignature

variable {K : Type u} [CommRing K] {S : PlanarWebSignature} {Λ : Type v}

/-- In a strand model that respects isotopy, a web with non-zero operator contains no picture
whose operator is zero. -/
theorem not_contains_of_stateOp_eq_zero (M : StrandModel K Piece.dom (Piece.cod (S := S)) Λ)
    (hM : ∀ x y ρ, ρ ∈ S.isotopyRelations K x y → ρ ∈ webSpan K x y →
      ∀ s ∈ M.states x, stateOp M.loc ρ (Finsupp.single s 1) = 0)
    {s t s' t' : List S.Colour} {d : S.Web s t} {w : S.Web s' t'} {σ : List Λ}
    (hσ : σ ∈ M.states s) (hd : stateOp M.loc (layerProd K d.1) (Finsupp.single σ 1) ≠ 0)
    (hw : ∀ τ ∈ M.states s', stateOp M.loc (layerProd K w.1) (Finsupp.single τ 1) = 0) :
    ¬ Contains d w := by
  rintro ⟨l, r, below, above, d', hb, -, e, hi⟩
  refine hd ?_
  rw [PlanarWebCategory.stateOp_eq_of_homMk_eq (rel := fun _ _ => (∅ : Set (S.Diagram K))) M
    (fun x y ρ hρ hc τ hτ => hρ.elim (fun h => hM x y ρ h hc τ hτ) False.elim)
    (PlanarWebCategory.homMk_eq_of_isotopic (K := K)
      (s := (⟨s⟩ : PlanarWebCategory S fun _ _ => (∅ : Set (S.Diagram K)))) (t := ⟨t⟩) hi) hσ]
  have hsup : stateOp M.loc (layerProd K below) (Finsupp.single σ 1) ∈
      Finsupp.supported K K (M.states (l ++ s' ++ r)) :=
    M.stateOp_mem (prod_mem_cells hb) (Finsupp.single_mem_supported K 1 hσ)
  have hmid : stateOp M.loc (layerProd K (whiskLayers l r w.1))
      (stateOp M.loc (layerProd K below) (Finsupp.single σ 1)) ∈ (⊥ : Submodule K (List Λ →₀ K)) :=
    map_mem_of_forall_single _ (fun τ hτ => by
      obtain ⟨pre, mid, post, rfl, h₁, h₂, h₃⟩ := M.exists_context hτ
      have := LinearMap.congr_fun (stateOp_whisk_comp_embed M.loc l r
        (M.length_eq h₁) (M.length_eq h₃) (layerProd K w.1)) (Finsupp.single mid 1)
      rw [LinearMap.comp_apply, LinearMap.comp_apply, embed_single, hw mid h₂, map_zero,
        show whisk K l r (layerProd K w.1) = layerProd K (whiskLayers l r w.1) from
          whisk_prod l r w.1] at this
      exact (Submodule.mem_bot K).2 this) hsup
  rw [e, layerProd, List.map_append, List.map_append, List.prod_append, List.prod_append,
    stateOp_mul, stateOp_mul, LinearMap.comp_apply, LinearMap.comp_apply]
  exact (congrArg _ ((Submodule.mem_bot K).1 hmid)).trans (map_zero _)

end Skein.PlanarWebSignature
