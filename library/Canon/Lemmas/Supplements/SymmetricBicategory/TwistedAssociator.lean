import Canon.Lemmas.Supplements.SymmetricBicategory.Skeletal

/-!
# Associators of any degree

In the skeletal bicategory `Skeletal G H A` the 1-cells from the threefold sum `x + y + z` to itself
are the elements of `H`. So the components of an associator can be chosen freely, and differ from
those of its inverse.
-/

open CategoryTheory Bicategory

namespace Supplements.Skeletal

variable {G H A : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup A]

/-- The sum as tensor product, with an associator whose component at `x`, `y`, `z` has the degree
`c x y z`; its other cells are zero. -/
def twistedAssociator (c : G → G → G → H) : TensorAssociator (Skeletal G H A) where
  tensor := tensor 0
  associator := equiv _ _ (fun x => c x.1.1.pt x.1.2.pt x.2.pt) (fun _ => 0) (fun _ => 0)
    (fun f => by rw [eq_of_hom f.1.1, eq_of_hom f.1.2, eq_of_hom f.2]) (fun _ => rfl)
    (fun x => Skeletal.ext (add_assoc x.1.1.pt x.1.2.pt x.2.pt))
    (fun f => add_assoc (deg f.1.1) (deg f.1.2) (deg f.2))
    (fun η => by
      change lbl η.1.1 + lbl η.1.2 + lbl η.2 + 0 = 0 + (lbl η.1.1 + (lbl η.1.2 + lbl η.2))
      abel)
    (fun _ => by
      change (0 : A) + ((0 + (0 + 0)) + ((0 + 0) + 0)) = (0 + 0) + 0
      simp)
    (fun _ _ => by
      change (0 : A) + ((0 + (0 + 0)) + ((0 + 0) + 0)) = ((0 + 0) + 0) + (0 + 0)
      simp)

/-- The 1-cell of an adjunction that is the left adjoint. -/
abbrev leftAdjoint {a b : Skeletal G H A} {f : a ⟶ b} {g : b ⟶ a} (_ : f ⊣ g) : a ⟶ b := f

end Supplements.Skeletal
