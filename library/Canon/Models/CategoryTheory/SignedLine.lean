import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Signed lines

The symmetric monoidal groupoid of signed lines: two objects, the even and the odd line, each
with the automorphisms `1` and `-1`; tensoring adds parities and multiplies signs, and the
symmetry exchanging two odd lines is `-1`. The parity and the sign are both stored as a `Bool`,
`true` for odd and for `-1`.
-/

namespace CategoryTheory

open MonoidalCategory

/-- A signed line: the even line (`false`) or the odd line (`true`). -/
structure SignedLine where
  /-- The parity, `true` for the odd line. -/
  odd : Bool

namespace SignedLine

/-- The sign of the symmetry exchanging lines of parities `a` and `b`: `-1` (`true`) when both
are odd. -/
def sign (a b : Bool) : Bool :=
  a && b

/-- Lines of equal parity have the two isomorphisms `1` (`false`) and `-1` (`true`); lines of
different parity have no arrows. Composition multiplies the signs. -/
instance : Category SignedLine where
  Hom a b := {_u : Bool // a.odd = b.odd}
  id _ := ⟨false, rfl⟩
  comp f g := ⟨xor f.1 g.1, f.2.trans g.2⟩
  id_comp f := Subtype.ext (Bool.false_xor f.1)
  comp_id f := Subtype.ext (Bool.xor_false f.1)
  assoc f g h := Subtype.ext (Bool.xor_assoc f.1 g.1 h.1)

/-- The isomorphism with sign `u` between lines of equal parity. -/
def isoMk {a b : SignedLine} (u : Bool) (h : a.odd = b.odd) : a ≅ b where
  hom := ⟨u, h⟩
  inv := ⟨u, h.symm⟩
  hom_inv_id := Subtype.ext (Bool.xor_self u)
  inv_hom_id := Subtype.ext (Bool.xor_self u)

/-- Exchanging the two middle signs of a product of four. -/
theorem xor_xor_xor_comm (a b c d : Bool) : xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
  revert a b c d
  decide

/-- The tensor product adds the parities and multiplies the signs; the associator and the unitors
have sign `1`. -/
instance : MonoidalCategory SignedLine where
  tensorObj a b := ⟨xor a.odd b.odd⟩
  tensorHom f g := ⟨xor f.1 g.1, congrArg₂ xor f.2 g.2⟩
  whiskerLeft a _ _ f := ⟨f.1, congrArg (xor a.odd) f.2⟩
  whiskerRight f c := ⟨f.1, congrArg (xor · c.odd) f.2⟩
  tensorUnit := ⟨false⟩
  associator a b c := isoMk false (Bool.xor_assoc a.odd b.odd c.odd)
  leftUnitor a := isoMk false (Bool.false_xor a.odd)
  rightUnitor a := isoMk false (Bool.xor_false a.odd)
  tensorHom_def _ _ := rfl
  id_tensorHom_id _ _ := rfl
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := Subtype.ext (xor_xor_xor_comm f₁.1 f₂.1 g₁.1 g₂.1)
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality f₁ f₂ f₃ := Subtype.ext (by
    change xor (xor (xor f₁.1 f₂.1) f₃.1) false = xor false (xor f₁.1 (xor f₂.1 f₃.1))
    rw [Bool.xor_false, Bool.false_xor, Bool.xor_assoc])
  leftUnitor_naturality f := Subtype.ext (by
    change xor f.1 false = xor false f.1
    rw [Bool.xor_false, Bool.false_xor])
  rightUnitor_naturality f := Subtype.ext (by
    change xor f.1 false = xor false f.1
    rw [Bool.xor_false, Bool.false_xor])
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

/-- The sign of the symmetry is multiplicative in the second line. -/
theorem sign_xor_right (a b c : Bool) : sign a (xor b c) = xor (sign a b) (sign a c) := by
  revert a b c
  decide

/-- The sign of the symmetry is multiplicative in the first line. -/
theorem sign_xor_left (a b c : Bool) : sign (xor a b) c = xor (sign a c) (sign b c) := by
  revert a b c
  decide

/-- Exchanging two lines twice gives the sign `1`. -/
theorem sign_symm (a b : Bool) : xor (sign a b) (sign b a) = false := by
  revert a b
  decide

/-- The sign of the symmetry depends only on the parity of the second line. -/
theorem xor_sign_right_comm {p q : Bool} (h : p = q) (u a : Bool) :
    xor u (sign a q) = xor (sign a p) u := by
  subst h
  exact Bool.xor_comm _ _

/-- The sign of the symmetry depends only on the parity of the first line. -/
theorem xor_sign_left_comm {p q : Bool} (h : p = q) (u c : Bool) :
    xor u (sign q c) = xor (sign p c) u := by
  subst h
  exact Bool.xor_comm _ _

/-- The symmetry exchanging two lines has the sign `-1` when both are odd, `1` otherwise. -/
instance : SymmetricCategory SignedLine where
  braiding a b := isoMk (sign a.odd b.odd) (Bool.xor_comm a.odd b.odd)
  braiding_naturality_right a _ _ f := Subtype.ext (xor_sign_right_comm f.2 f.1 a.odd)
  braiding_naturality_left f c := Subtype.ext (xor_sign_left_comm f.2 f.1 c.odd)
  hexagon_forward a b c := Subtype.ext (by
    change xor false (xor (sign a.odd (xor b.odd c.odd)) false) =
      xor (sign a.odd b.odd) (xor false (sign a.odd c.odd))
    rw [sign_xor_right, Bool.xor_false, Bool.false_xor, Bool.false_xor])
  hexagon_reverse a b c := Subtype.ext (by
    change xor false (xor (sign (xor a.odd b.odd) c.odd) false) =
      xor (sign b.odd c.odd) (xor false (sign a.odd c.odd))
    rw [sign_xor_left, Bool.xor_false, Bool.false_xor, Bool.false_xor, Bool.xor_comm])
  symmetry a b := Subtype.ext (sign_symm a.odd b.odd)

end SignedLine

end CategoryTheory
