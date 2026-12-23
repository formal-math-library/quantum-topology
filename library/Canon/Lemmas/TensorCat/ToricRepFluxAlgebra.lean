import Canon.Lemmas.TensorCat.ToricRep

/-!
# Algebras of trivial charge in the toric code

In the toric code `TensorCat.ToricRep` the braiding of two objects is the exchange of factors
twisted by the charge of the first and the flux of the second.  So an object of trivial charge
braids with every object on its right by the plain exchange, and the algebra of functions on
two points that the charge operator fixes is commutative.  The case used is the algebra
`𝟙 ⊕ m` of the magnetic line, whose two points are exchanged by the flux operator alone.
-/

namespace TensorCat

namespace ToricRep

open CategoryTheory MonoidalCategory MonObj

/-- If the charge operator does not exchange the two points, the algebra of functions has
trivial charge. -/
theorem charge_permAlg (φ : ℤˣ × ℤˣ →* ℤˣ) (h : φ (-1, 1) = 1) :
    charge (permAlg φ) = 𝟙 (permAlg φ) :=
  applyAsHom_eq_id (Rep.of (permRep φ)) _ fun x => by
    rw [Rep.of_ρ, permRep_apply, if_pos h]

/-- The braiding with an object of trivial charge on the left is the exchange of factors. -/
theorem braiding_hom_of_charge_eq_id {X : ToricRep} (Y : ToricRep) (h : charge X = 𝟙 X) :
    (β_ X Y).hom = (swap X Y).hom := by
  rw [braiding_hom_eq, h, signTwist_id_left, Category.id_comp]

/-- If the charge operator does not exchange the two points, the algebra of functions is
commutative. -/
theorem isCommMonObj_permAlg_of_charge (φ : ℤˣ × ℤˣ →* ℤˣ) (h : φ (-1, 1) = 1) :
    IsCommMonObj (permAlg φ) where
  mul_comm := by
    rw [braiding_hom_of_charge_eq_id (permAlg φ) (charge_permAlg φ h)]
    exact braiding_comp_repMul (permRep φ) (permRep φ) (permRep φ) (permRep_mul φ)
      (permRep_mul φ)

end ToricRep

end TensorCat
