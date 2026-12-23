/-
The legs with loops in the decomposition with a tube.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TubeCorner
import Canon.Lemmas.StringNet.ExtendedCylinderCells

/-!
# The legs with loops in the decomposition with a tube

The legs of the old darts with the loops next to them are those of the old decomposition, and
those of the new edge stand between the loops around the two marked points.

## Main results

* `loopColour_tubeMap_inl`, `loopColour_tubeMap_inr`: the colours of the edges with loops.
* `loopConv_tubeMap_inl`: the identification of an old leg with loops.
* `loopConv_comp_signedMap_inl`, `loopConv_comp_signedMap_false`, `loopConv_comp_signedMap_true`:
  the legs with loops followed by the morphisms on the edges.
-/

universe v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous StringNet CombinatorialMapB

/-- An identification followed by its inverse between two morphisms. -/
theorem comp_eqToHom_comp_eqToHom {C : Type u} [Category.{v} C] {A B B' A' : C} (x : A ⟶ B)
    (p : B = B') (q : B' = B) (y : B ⟶ A') : (x ≫ eqToHom p) ≫ eqToHom q ≫ y = x ≫ y := by
  subst p
  simp

/-- An identification in three steps. -/
theorem eqToHom_eq_comp {C : Type u} [Category.{v} C] {A A₁ A₂ B : C} (p : A = B) (q : A = A₁) (r : A₁ = A₂) (s : A₂ = B) :
    eqToHom p = eqToHom q ≫ eqToHom r ≫ eqToHom s := by
  subst q r s
  simp

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A pair of morphisms after identifications of the colours. -/
theorem signedMap_eqToHom_comp (s : Bool) {X X' Y : C} (h : X = X') (β : X' ⟶ Y) (γ : Y ⟶ X') :
    signedMap s (eqToHom h ≫ β) (γ ≫ eqToHom h.symm) =
      eqToHom (congrArg (signed s) h) ≫ signedMap s β γ := by
  subst h
  simp

variable [PivotalCategoryB C] {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {f g : F} (o : Orientation M) (h : f ≠ g)

/-- The identification of a leg of the new edge seen from its end, for equal objects. -/
theorem negConv_comp_eqToHom_comp_rightAdjointMate {T T₀ H H₀ K W J : C} (hT : T = T₀)
    (hH : H = H₀) (hW : W = ((H₀ᘁ : C) ⊗ K) ⊗ T₀) (e : ((((Hᘁ : C) ⊗ K) ⊗ T)ᘁ : C) = (Wᘁ : C))
    (γ : J ⟶ ((H₀ᘁ : C) ⊗ K) ⊗ T₀) (γ' : J ⟶ W) (hγ : γ' = γ ≫ eqToHom hW.symm) :
    (negConv T K H ≫ eqToHom e) ≫ (γ'ᘁ : (Wᘁ : C) ⟶ (Jᘁ : C)) =
      eqToHom (by rw [hT, hH]) ≫ negConv T₀ K H₀ ≫
        (γᘁ : ((((H₀ᘁ : C) ⊗ K) ⊗ T₀)ᘁ : C) ⟶ (Jᘁ : C)) := by
  subst hT hH hW
  simp [hγ]

omit [PivotalCategoryB C] in
include h in
/-- The colour of an old edge with loops is that in the old decomposition. -/
theorem loopColour_tubeMap_inl (a : V → C) (X : E ⊕ PUnit.{t + 1} → C) (e : E) :
    loopColour (tubeOrientation base o h) a X (Sum.inl e) =
      loopColour o a (fun e => X (Sum.inl e)) e := by
  obtain ⟨d, rfl, hd⟩ := exists_edge_eq_and_sign M o e true
  have h' : posDart (tubeMap M base h) (tubeOrientation base o h) (Sum.inl (M.edge d)) =
      Sum.inl d :=
    posDart_edge_of_pos (tubeMap M base h) (tubeOrientation base o h) (d := Sum.inl d) hd
  rw [loopColour, loopColour, h', posDart_edge_of_pos M o hd, vert_step_inl h d]
  rfl

omit [PivotalCategoryB C] in
include h in
/-- The colour of the new edge with loops. -/
theorem loopColour_tubeMap_inr (a : V → C) (X : E ⊕ PUnit.{t + 1} → C) :
    loopColour (tubeOrientation base o h) a X (Sum.inr PUnit.unit) =
      (((a (M.vert (base.1 f)))ᘁ : C) ⊗ X (Sum.inr PUnit.unit)) ⊗ a (M.vert (base.1 g)) := by
  have h' : posDart (tubeMap M base h) (tubeOrientation base o h) (Sum.inr PUnit.unit) =
      Sum.inr false :=
    posDart_edge_of_pos (tubeMap M base h) (tubeOrientation base o h) (d := Sum.inr false) rfl
  rw [loopColour, h', vert_step_inr_false h]
  rfl

/-- The identification of an old leg with loops is the old one. -/
theorem loopConvAux_tubeMap_inl (a : V → C) (X : E ⊕ PUnit.{t + 1} → C) (d : D) :
    ∀ (s : Bool) (hs : o.1 d = s),
      loopConvAux (tubeOrientation base o h) a X (Sum.inl d) s hs =
        eqToHom (by rw [vert_step_inl h d]; rfl) ≫
          loopConvAux o a (fun e => X (Sum.inl e)) d s hs ≫
          eqToHom (congrArg (signed s) (loopColour_tubeMap_inl o h a X (M.edge d)).symm)
  | true, hs => by
    simp only [loopConvAux]
    exact eqToHom_eq_comp _ _ _ _
  | false, hs => by
    refine (negConv_comp_eqToHom (T' := a (M.vert d)) (Z' := X (Sum.inl (M.edge d)))
      (H' := a (M.vert ((M.rot⁻¹ * M.flip) d))) rfl rfl (congrArg a (vert_step_inl h d))
      (by rw [vert_step_inl h d]) _ _
      (congrArg (signed false) (loopColour_tubeMap_inl o h a X (M.edge d)).symm)).trans rfl

/-- The identification of an old leg with loops is the old one. -/
theorem loopConv_tubeMap_inl (a : V → C) (X : E ⊕ PUnit.{t + 1} → C) (d : D) :
    loopConv (tubeOrientation base o h) a X (Sum.inl d) =
      eqToHom (by rw [vert_step_inl h d]; rfl) ≫ loopConv o a (fun e => X (Sum.inl e)) d ≫
        eqToHom (congrArg (signed (o.1 d)) (loopColour_tubeMap_inl o h a X (M.edge d)).symm) :=
  loopConvAux_tubeMap_inl o h a X d (o.1 d) rfl

variable (a : V → C) {X : E ⊕ PUnit.{t + 1} → C} {L : E ⊕ PUnit.{t + 1} → C}
  (β : ∀ e, loopColour (tubeOrientation base o h) a X e ⟶ L e)
  (γ : ∀ e, L e ⟶ loopColour (tubeOrientation base o h) a X e)

/-- An old leg with loops followed by the morphisms on its edge. -/
theorem loopConv_comp_signedMap_inl (b : ∀ e, loopColour o a (fun e => X (Sum.inl e)) e ⟶
      L (Sum.inl e)) (b' : ∀ e, L (Sum.inl e) ⟶ loopColour o a (fun e => X (Sum.inl e)) e)
    (hβ : ∀ e, β (Sum.inl e) = eqToHom (loopColour_tubeMap_inl o h a X e) ≫ b e)
    (hγ : ∀ e, γ (Sum.inl e) = b' e ≫ eqToHom (loopColour_tubeMap_inl o h a X e).symm) (d : D) :
    loopConv (tubeOrientation base o h) a X (Sum.inl d) ≫
        signedMap (o.1 d) (β (Sum.inl (M.edge d))) (γ (Sum.inl (M.edge d))) =
      eqToHom (by rw [vert_step_inl h d]; rfl) ≫
        loopConv o a (fun e => X (Sum.inl e)) d ≫
          signedMap (o.1 d) (b (M.edge d)) (b' (M.edge d)) := by
  rw [loopConv_tubeMap_inl, hβ, hγ]
  refine (congrArg (_ ≫ ·) (signedMap_eqToHom_comp (o.1 d)
    (loopColour_tubeMap_inl o h a X (M.edge d)) (b (M.edge d)) (b' (M.edge d)))).trans ?_
  exact (Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (comp_eqToHom_comp_eqToHom _ _ _ _))

/-- The first leg of the new edge with loops followed by the morphism on it. -/
theorem loopConv_comp_signedMap_false
    (θ : (((a (M.vert (base.1 f)))ᘁ : C) ⊗ X (Sum.inr PUnit.unit)) ⊗ a (M.vert (base.1 g)) ⟶
      L (Sum.inr PUnit.unit))
    (hθ : β (Sum.inr PUnit.unit) = eqToHom (loopColour_tubeMap_inr o h a X) ≫ θ) :
    loopConv (tubeOrientation base o h) a X (Sum.inr false) ≫
        signedMap true (β (Sum.inr PUnit.unit)) (γ (Sum.inr PUnit.unit)) =
      eqToHom (by rw [vert_step_inr_false h]; rfl) ≫ θ := by
  suffices key : ∀ (e : _ = loopColour (tubeOrientation base o h) a X (Sum.inr PUnit.unit))
      (e' : _ = _), eqToHom e ≫ β (Sum.inr PUnit.unit) = eqToHom e' ≫ θ from key
        (by rw [loopColour_tubeMap_inr o h a X, vert_step_inr_false h]; rfl) _
  intro e e'
  rw [hθ, eqToHom_trans_assoc]

/-- The second leg of the new edge with loops followed by the morphism on it. -/
theorem loopConv_comp_signedMap_true
    (γ₀ : L (Sum.inr PUnit.unit) ⟶
      (((a (M.vert (base.1 f)))ᘁ : C) ⊗ X (Sum.inr PUnit.unit)) ⊗ a (M.vert (base.1 g)))
    (hγ : γ (Sum.inr PUnit.unit) = γ₀ ≫ eqToHom (loopColour_tubeMap_inr o h a X).symm) :
    loopConv (tubeOrientation base o h) a X (Sum.inr true) ≫
        signedMap false (β (Sum.inr PUnit.unit)) (γ (Sum.inr PUnit.unit)) =
      eqToHom (by rw [vert_step_inr_true h]; rfl) ≫
        negConv (a (M.vert (base.1 g))) (X (Sum.inr PUnit.unit)) (a (M.vert (base.1 f))) ≫
          (γ₀ᘁ : ((((a (M.vert (base.1 f)))ᘁ : C) ⊗ X (Sum.inr PUnit.unit)) ⊗
            a (M.vert (base.1 g)))ᘁ ⟶ ((L (Sum.inr PUnit.unit))ᘁ : C)) :=
  negConv_comp_eqToHom_comp_rightAdjointMate rfl (congrArg a (vert_step_inr_true h))
    (loopColour_tubeMap_inr o h a X) _ γ₀ _ hγ

end ShortProofs.TuraevViroExtended
