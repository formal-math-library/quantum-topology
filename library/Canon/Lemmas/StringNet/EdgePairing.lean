import Canon.Lemmas.StringNet.EdgeContract
import Canon.Lemmas.StringNet.NegConvRotation

/-!
# The pairing of the two legs of a strand between loops

After loops have been added around the vertices of a cell decomposition, the two legs of the
strand across an edge are dressed by the strands of the loops around the two ends of the edge.
The pairing of the two dressed legs contracts the three pairs of strands from the inside to the
outside.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous

section Pairing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

private theorem pairing_pos {u w u' w' Z Z' Y Y' : C} (hu : u' = u) (hw : w' = w) (hZ : Z' = Z)
    (hY : ((uᘁ : C) ⊗ Z) ⊗ w = Y) (hY' : Y' = Y)
    (e₁ : ((((u'ᘁ : C) ⊗ Z') ⊗ w')ᘁ : C) = (Y'ᘁ : C)) (e₃ : (Y'ᘁ : C) ⊗ Y = (Yᘁ : C) ⊗ Y)
    (e₄ : u' ⊗ (uᘁ : C) = u ⊗ (uᘁ : C)) (e₅ : (Z'ᘁ : C) ⊗ Z = (Zᘁ : C) ⊗ Z)
    (e₆ : (w'ᘁ : C) ⊗ w = (wᘁ : C) ⊗ w) :
    ((negConv w' Z' u' ≫ eqToHom e₁) ⊗ₘ eqToHom hY) ≫ eqToHom e₃ ≫ ε_ Y (Yᘁ : C) =
      nestPairing (eqToHom e₄ ≫ pivotalEvaluation u) (eqToHom e₅ ≫ ε_ Z (Zᘁ : C))
        (eqToHom e₆ ≫ ε_ w (wᘁ : C)) := by
  subst hu hw hZ hY' hY
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp, tensorHom_id]
  exact negConv_whiskerRight_comp_evaluation w' Z' u'

private theorem pairing_neg {u w u' w' Z Z' Y Y' : C} (hu : u' = u) (hw : w' = w) (hZ : Z' = Z)
    (hY' : ((w'ᘁ : C) ⊗ Z') ⊗ u' = Y') (hY : Y' = Y)
    (e₂ : ((((wᘁ : C) ⊗ Z) ⊗ u)ᘁ : C) = (Yᘁ : C)) (e₃ : Y' ⊗ (Yᘁ : C) = Y ⊗ (Yᘁ : C))
    (e₄ : u' ⊗ (uᘁ : C) = u ⊗ (uᘁ : C)) (e₅ : Z' ⊗ (Zᘁ : C) = Z ⊗ (Zᘁ : C))
    (e₆ : (w'ᘁ : C) ⊗ w = (wᘁ : C) ⊗ w) :
    (eqToHom hY' ⊗ₘ (negConv u Z w ≫ eqToHom e₂)) ≫ eqToHom e₃ ≫ pivotalEvaluation Y =
      nestPairing (eqToHom e₄ ≫ pivotalEvaluation u) (eqToHom e₅ ≫ pivotalEvaluation Z)
        (eqToHom e₆ ≫ ε_ w (wᘁ : C)) := by
  subst hu hw hZ hY hY'
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp, id_tensorHom]
  exact negConv_whiskerLeft_comp_pivotalEvaluation u' Z' w'

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)

private theorem loopConvAux_pairing (a : V → C) (X : E → C) (d : D) :
    ∀ (b b' : Bool) (h : o.1 d = b) (h' : o.1 (M.flip d) = b')
      (e : signed b' (loopColour o a X (M.edge (M.flip d))) ⊗
          signed b (loopColour o a X (M.edge d)) =
        signed (!b) (loopColour o a X (M.edge d)) ⊗ signed b (loopColour o a X (M.edge d)))
      (e' : signed b' (X (M.edge (M.flip d))) ⊗ signed b (X (M.edge d)) =
        signed (!b) (X (M.edge d)) ⊗ signed b (X (M.edge d)))
      (e₄ : a (M.vert ((M.rot⁻¹ * M.flip) (M.flip d))) ⊗ ((a (M.vert d))ᘁ : C) =
        a (M.vert d) ⊗ ((a (M.vert d))ᘁ : C))
      (e₆ : ((a (M.vert (M.flip d)))ᘁ : C) ⊗ a (M.vert ((M.rot⁻¹ * M.flip) d)) =
        ((a (M.vert ((M.rot⁻¹ * M.flip) d)))ᘁ : C) ⊗ a (M.vert ((M.rot⁻¹ * M.flip) d))),
      (loopConvAux o a X (M.flip d) b' h' ⊗ₘ loopConvAux o a X d b h) ≫ eqToHom e ≫
          signedPairing b (loopColour o a X (M.edge d)) =
        nestPairing (eqToHom e₄ ≫ pivotalEvaluation (a (M.vert d)))
          (eqToHom e' ≫ signedPairing b (X (M.edge d)))
          (eqToHom e₆ ≫ ε_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _)
  | true, true, h, h' => fun _ _ _ _ => absurd (o.2 d) (by rw [h, h']; decide)
  | false, false, h, h' => fun _ _ _ _ => absurd (o.2 d) (by rw [h, h']; decide)
  | true, false, h, h' => fun e e' e₄ e₆ =>
      pairing_pos (congrArg a (vert_next_flip M d)) (congrArg a (vert_flip_eq_vert_next M d))
        (congrArg X (M.edge_flip_eq d))
        (by rw [loopColour, posDart_edge_of_pos M o h])
        (congrArg (loopColour o a X) (M.edge_flip_eq d)) _ e e₄ e' e₆
  | false, true, h, h' => fun e e' e₄ e₆ =>
      pairing_neg (congrArg a (vert_next_flip M d)) (congrArg a (vert_flip_eq_vert_next M d))
        (congrArg X (M.edge_flip_eq d))
        (by rw [loopColour, posDart_edge_of_pos M o h'])
        (congrArg (loopColour o a X) (M.edge_flip_eq d)) _ e e₄ e' e₆

/-- The pairing of the two legs of a strand after loops have been added around its two ends:
the two dressed legs are contracted from the inside to the outside, the strands of the loop
around the vertex where the dart starts, then the two legs of the strand, then the strands of
the loop around the other vertex. -/
theorem loopConv_tensorHom_loopConv_comp_legPairing (a : V → C) (X : E → C) (d : D) :
    (loopConv o a X (M.flip d) ⊗ₘ loopConv o a X d) ≫ legPairing o (loopColour o a X) d =
      nestPairing
        (eqToHom (by rw [vert_next_flip]) ≫ pivotalEvaluation (a (M.vert d)))
        (legPairing o X d)
        (eqToHom (by rw [vert_flip_eq_vert_next]) ≫
          ε_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _) :=
  loopConvAux_pairing o a X d (o.1 d) (o.1 (M.flip d)) rfl rfl _ _ _ _

end Pairing

end StringNet
