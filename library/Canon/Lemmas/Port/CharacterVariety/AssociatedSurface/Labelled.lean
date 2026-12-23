import Canon.Lemmas.Port.Notions.CharacterVariety.AssociatedSurface
import Canon.Lemmas.Port.Manifold.ThreeSurface.Labelling

/-!
# Labels give stabilisers

In a surface labelled by edges of the tree, with complement labelled by vertices, the image of the
fundamental group of a component fixes the label of the component.
-/

noncomputable section

open Set
open scoped MatrixGroups

namespace Port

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

end Port
