import Canon.Other.Proofs.Knot.Diagram.Colouring

/-!
# Counting Fox colourings

A colouring is a colouring of the part with crossings and a free choice of colour on every free
circle, so the number of colourings is the product of the two numbers.
-/

namespace Canon.UnorientedDiagram

variable (D : UnorientedDiagram) (p : ℕ)

/-- A colouring is a colouring at the crossings together with colours of the free circles. -/
def foxColouringEquiv :
    {f // D.IsFoxColouring p f} ≃
      {f // D.IsCrossingColouring p f} × (Fin D.numFreeCircles → ZMod p) where
  toFun f := (⟨f.1 ∘ Sum.inl, f.2⟩, f.1 ∘ Sum.inr)
  invFun u := ⟨Sum.elim u.1.1 u.2, u.1.2⟩
  left_inv f := Subtype.ext (Sum.elim_comp_inl_inr f.1)
  right_inv _ := rfl

/-- The colourings at the crossings times one factor `p` for each free circle. -/
theorem numFoxColourings_eq :
    D.numFoxColourings p = Nat.card {f // D.IsCrossingColouring p f} * p ^ D.numFreeCircles := by
  rw [numFoxColourings, Nat.card_congr (D.foxColouringEquiv p), Nat.card_prod, Nat.card_fun,
    Nat.card_zmod, Nat.card_fin]

end Canon.UnorientedDiagram
