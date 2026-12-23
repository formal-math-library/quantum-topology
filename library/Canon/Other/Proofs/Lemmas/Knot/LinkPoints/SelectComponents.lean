import Canon.Other.Proofs.Knot.Framed.Basic

/-!
# Chosen components of a framed link

## Main definitions

* `Canon.SpatialFramedLink.selectComponents`: the framed link of some of the components.
-/

noncomputable section

namespace Canon.SpatialFramedLink

/-- The framed link of the components chosen by an injective numbering. -/
def selectComponents (L : SpatialFramedLink) {m : ℕ} (f : Fin m ↪ Fin L.numComponents) :
    SpatialFramedLink where
  numComponents := m
  curve k := L.curve (f k)
  smooth k := L.smooth (f k)
  periodic k := L.periodic (f k)
  deriv_ne_zero k := L.deriv_ne_zero (f k)
  eq_imp _ _ s t h := ⟨f.injective (L.eq_imp _ _ s t h).1, (L.eq_imp _ _ s t h).2⟩
  framing k := L.framing (f k)
  isFraming k := L.isFraming (f k)

variable (L : SpatialFramedLink) {m : ℕ} (f : Fin m ↪ Fin L.numComponents)

@[simp] theorem selectComponents_curve (k : Fin m) :
    (L.selectComponents f).curve k = L.curve (f k) := rfl

@[simp] theorem selectComponents_framing (k : Fin m) :
    (L.selectComponents f).framing k = L.framing (f k) := rfl

end Canon.SpatialFramedLink
