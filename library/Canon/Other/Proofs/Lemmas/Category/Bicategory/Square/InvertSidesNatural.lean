import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Rotate
import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.TransportNatural

/-!
# Squares on inverses are natural

When a square is natural along connecting squares and the inverses of two of its sides are
inverted naturally, the square on those inverses is natural.
-/

universe w v u

namespace Canon.BicatSquare

open CategoryTheory Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a a' b b' x x' y y' : B}
  {u : a ⟶ b} {v : a' ⟶ b'} {f : a ⟶ a'} {g : b ⟶ b'} {U : x ⟶ y} {V : x' ⟶ y'}
  {F : x ⟶ x'} {G : y ⟶ y'} {ha : a ⟶ x} {ha' : a' ⟶ x'} {hb : b ⟶ y} {hb' : b' ⟶ y'}

/-- A natural square inverted on two sides is natural. -/
theorem IsCompatible.invertSides {φ : BicatSquare f F ha ha'} {γ : BicatSquare g G hb hb'}
    {μ : BicatSquare u U ha hb} {ν : BicatSquare v V ha' hb'}
    {s : BicatSquare u v f g} {S : BicatSquare U V F G}
    {u₀ : b ⟶ a} {v₀ : b' ⟶ a'} {U₀ : y ⟶ x} {V₀ : y' ⟶ x'}
    {μ' : BicatSquare u₀ U₀ hb ha} {ν' : BicatSquare v₀ V₀ hb' ha'}
    {i : WeakInverse u u₀} {I : WeakInverse U U₀} {j : WeakInverse v v₀} {J : WeakInverse V V₀}
    (h : IsCompatible (BicatSquare.paste φ ν) (BicatSquare.paste μ γ) s S)
    (hi : IsCompatible (BicatSquare.paste μ μ') (id ha) i.unit.symm I.unit.symm)
    (hj : IsCompatible (BicatSquare.paste ν ν') (id ha') j.unit.symm J.unit.symm) :
    IsCompatible (BicatSquare.paste γ ν') (BicatSquare.paste μ' φ) (invertSides s i j)
      (invertSides S I J) := by
  refine IsCompatible.of_paste_left (μ := μ) i.counit ?_
  have k := (isCompatible_paste_assoc μ γ ν').symm.trans
    ((h.symm.pasteRight ν').trans ((isCompatible_paste_assoc φ ν ν').trans
      ((hj.pasteLeft φ).trans ((isCompatible_paste_id φ).trans
        ((isCompatible_id_paste φ).symm.trans
          ((hi.symm.pasteRight φ).trans (isCompatible_paste_assoc μ μ' φ)))))))
  simp only [BicatSquare.invertSides]
  convert k using 1
  all_goals
    ext
    simp [WeakInverse.whiskerLeft_whiskerLeftPreimage]

end Canon.BicatSquare
