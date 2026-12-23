import Canon.Other.Proofs.CharacterVariety.AssociatedSurface
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.Labelling

/-!
# Labels give stabilisers

In a surface labelled by edges of the tree, with complement labelled by vertices, the image of the
fundamental group of a component fixes the label of the component.
-/

noncomputable section

open Set
open scoped MatrixGroups

namespace Canon

variable {M : Type*} [TopologicalSpace M] {x₀ : M}

/-- The image of a component fixes its label. -/
theorem Labelling.act_eq_of_mem_pi1Image {V : Type*}
    {act : FundamentalGroup M x₀ → V → V} {W : Set M} (L : Labelling act W) {w : M} (hw : w ∈ W)
    {C : Set M} (hC : C ⊆ W) (hwC : w ∈ C) (γ : Path x₀ w) {g : FundamentalGroup M x₀}
    (hg : g ∈ CharacterVariety.pi1Image C ⟨w, hwC⟩ γ) :
    act g (L.toFun w hw (.mk γ)) = L.toFun w hw (.mk γ) := by
  obtain ⟨l, hl⟩ := inv_mem hg
  induction l using Path.Homotopic.Quotient.ind with
  | _ η =>
    have h : g⁻¹.toPath = (Path.Homotopic.Quotient.mk γ).trans
        ((Path.Homotopic.Quotient.mk (η.map continuous_subtype_val)).trans
          (Path.Homotopic.Quotient.symm (.mk γ))) := by
      rw [← hl]
      rfl
    have e := L.map_loop w hw g⁻¹ (.mk γ)
    rw [inv_inv, h, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl] at e
    rw [← e]
    exact L.map_path w w hw hw _ _ fun t => hC (η t).2

end Canon

namespace Canon.CharacterVariety

variable {M : Type*} [TopologicalSpace M] {x₀ : M} {F : Type*} [Field F] {O : ValuationSubring F}

/-- A surface with a labelling of its complement by vertices and one of itself by adjacent pairs
of vertices has pieces that fix vertices and edges. -/
theorem piecesFixVerticesAndEdges_of_labelling {ρ : FundamentalGroup M x₀ →* SL(2, F)}
    {S : Set M} (Lc : Labelling (fun g (v : BassSerreTree.Vertex O) => ρ g • v) Sᶜ) {E : Type*}
    {actE : FundamentalGroup M x₀ → E → E} (Ls : Labelling actE S)
    (ends : E → BassSerreTree.Vertex O × BassSerreTree.Vertex O)
    (hadj : ∀ e, (BassSerreTree.graph O).Adj (ends e).1 (ends e).2)
    (hact : ∀ g e, ends (actE g e) = (ρ g • (ends e).1, ρ g • (ends e).2)) :
    PiecesFixVerticesAndEdges O ρ S where
  complement_fixesVertex w hw γ :=
    ⟨Lc.toFun w hw (.mk γ), fun _ hg =>
      Lc.act_eq_of_mem_pi1Image hw (connectedComponentIn_subset _ _) _ γ hg⟩
  surface_fixesEdge w hw γ := by
    refine ⟨_, _, hadj (Ls.toFun w hw (.mk γ)), fun g hg => ?_⟩
    have h := congrArg ends
      (Ls.act_eq_of_mem_pi1Image hw (connectedComponentIn_subset _ _) _ γ hg)
    rw [hact] at h
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

end Canon.CharacterVariety
