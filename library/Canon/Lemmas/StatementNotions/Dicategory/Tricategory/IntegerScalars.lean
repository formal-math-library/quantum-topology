/-
Companions and scalars of the dicategory object whose 3-cells are the integers.
-/
import Canon.Lemmas.FurtherNotions.TricategoryScalar
import Canon.Lemmas.StatementNotions.Dicategory.IntegerCells
import Canon.Lemmas.StatementNotions.Dicategory.Tricategory.Companionships

/-!
# Companions and scalars over the integers

The dicategory object of the integers has one 1-morphism `loop`. The companions of an isomorphism of
1-cells are integers, and so are its scalars.

## Main definitions

* `StatementNotions.IntegerCells.turn`, `StatementNotions.IntegerCells.shift`: the integer of a companion,
  and that of the companion chosen for the associator.

## Main results

* `StatementNotions.IntegerCells.exists_ne_one`, `StatementNotions.IntegerCells.integer_ne_zero`: there
  are scalars other than the trivial one, and their integers are not zero.
-/

noncomputable section

namespace StatementNotions.IntegerCells

open CategoryTheory Bicategory FieldTheoryResults HomBicategory ConcreteTwoCategory
open FurtherNotions.TricategoryScalar (Scalar)

variable {a b c : ZeroCell dicategory} {D E F : HomBicategory dicategory a b}
  {D' E' : HomBicategory dicategory b c}

/-- The only 0-cell. -/
abbrev base : ZeroCell dicategory := (⟨⟨⟩⟩ : Discrete PUnit)

/-- The only 1-morphism. -/
def loop : HomBicategory dicategory base base := ⟨(⟨⟨⟩⟩ : Discrete PUnit), rfl, rfl⟩

/-- The integer of a 3-morphism. -/
def integer {f g : D ⟶ E} (α : f ⟶ g) : ℤ := val α.1

theorem integer_ext {f g : D ⟶ E} {α β : f ⟶ g} (h : integer α = integer β) : α = β := Subtype.ext h

theorem integer_inv {f g : D ⟶ E} (e : f ≅ g) : integer e.inv = -integer e.hom :=
  eq_neg_of_add_eq_zero_right (congrArg integer e.hom_inv_id)

/-! ### Companions -/

section Companions

variable {φ φ' : Tight D E} {ψ : Tight E F} {θ : Tight D' E'} {f f' : D ⟶ E} {g : E ⟶ F}
  {h : D' ⟶ E'}

/-- The integer of a companion. -/
def turn (p : Companionship φ f) : ℤ := val p.1.hom

theorem turn_comp (p : Companionship φ f) (q : Companionship ψ g) :
    turn (p.comp q) = turn p + turn q := by
  change 0 + (turn p + (0 + turn q)) = _
  rw [zero_add, zero_add]

theorem turn_beside (p : Companionship φ f) (q : Companionship θ h) :
    turn (p.beside q) = turn p + turn q :=
  zero_add (turn p + turn q)

theorem integer_compare (p : Companionship φ f) (q : Companionship φ' f') (h : φ = φ') :
    integer (p.compare q h).hom = -turn p + turn q :=
  congrArg (· + turn q) (eq_neg_of_add_eq_zero_right p.1.hom_inv_id)

end Companions

/-- The integer of the associator. -/
def shift : ℤ := turn (.companion (assocTight loop loop loop))

/-! ### Scalars -/

/-- An integer as an automorphism of a 2-morphism. -/
def automorphism (n : ℤ) (x : D ⟶ E) : x ≅ x where
  hom := ⟨n, BraidedDicategory.isEqToHom_point _, BraidedDicategory.isEqToHom_point _⟩
  inv := ⟨-n, BraidedDicategory.isEqToHom_point _, BraidedDicategory.isEqToHom_point _⟩
  hom_inv_id := integer_ext (add_neg_cancel n)
  inv_hom_id := integer_ext (neg_add_cancel n)

/-- An integer as a scalar. -/
def scalar (n : ℤ) : Scalar (composition dicategory) where
  app := automorphism n
  naturality α := integer_ext (add_comm n (integer α))
  whiskerLeft _ _ := integer_ext (zero_add n)
  whiskerRight _ _ := integer_ext (add_zero n)
  comp_left _ _ := Iso.ext (integer_ext ((add_zero (n + 0)).trans (add_zero n)))
  comp_right _ _ := Iso.ext (integer_ext ((zero_add (0 + n)).trans (zero_add n)))

/-- **There is a scalar other than the trivial one.** -/
theorem exists_ne_one : ∃ s : Scalar (composition dicategory), s ≠ .one :=
  ⟨scalar 1, fun h => one_ne_zero (congrArg
    (fun s : Scalar (composition dicategory) => integer (s.app (𝟙 loop)).hom) h)⟩

/-- **The integer of a scalar other than the trivial one is not zero.** -/
theorem integer_ne_zero {s : Scalar (composition dicategory)} (h : s ≠ .one) (x : D ⟶ E) :
    integer (s.app x).hom ≠ 0 := fun hx => h (Scalar.ext (by
  funext a' b' D' E' y
  refine Iso.ext (integer_ext (Eq.trans ?_ hx))
  obtain ⟨⟨⟩⟩ := a
  obtain ⟨⟨⟩⟩ := b
  obtain ⟨⟨⟩⟩ := a'
  obtain ⟨⟨⟩⟩ := b'
  obtain ⟨⟨⟨⟩⟩, _⟩ := D
  obtain ⟨⟨⟨⟩⟩, _⟩ := E
  obtain ⟨⟨⟨⟩⟩, _⟩ := D'
  obtain ⟨⟨⟨⟩⟩, _⟩ := E'
  obtain ⟨⟨⟩, _⟩ := x
  obtain ⟨⟨⟩, _⟩ := y
  rfl))

/-- **Dividing a 3-morphism by a scalar other than the trivial one changes its integer.** -/
theorem integer_trans_symm_ne {s : Scalar (composition dicategory)} (h : s ≠ .one) {x y : D ⟶ E}
    (e : x ≅ y) : integer (e ≪≫ (s.app y).symm).hom ≠ integer e.hom := fun he =>
  integer_ne_zero h y (neg_eq_zero.1 ((integer_inv _).symm.trans (add_eq_left.1 he)))

end StatementNotions.IntegerCells

end
