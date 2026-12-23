/-
Two operators of a rational line that commute, or anticommute, up to coherent isomorphism.
-/
import Canon.Lemmas.TensorCat.SignTwistedAction
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Commuting and anticommuting actions of a free commutative monoid

The free commutative monoid on two generators acts on the category with one object whose
endomorphisms are `ℚ`, each element as the identity.  The two generators may commute or anticommute:
the structure isomorphism `(c ⊗ c') ⊙ d ≅ c ⊙ (c' ⊙ d)` is `1`, or `(-1) ^ (i j)` with `i` the
exponent of the second generator in `c` and `j` that of the first one in `c'`.  The identity functor
between the two module categories is lax linear and oplax linear, for an element other than the
unit may be sent to zero, and no functor between them is linear.

## Main results

* `TensorCat.Anticommuting.isEmpty_leftLinear`: no functor is linear.
* `TensorCat.Anticommuting.laxLeftLinear`, `TensorCat.Anticommuting.oplaxLeftLinear`: the identity
  is lax and oplax linear.
-/

noncomputable section

open CategoryTheory MonoidalCategory MonoidalLeftAction

namespace TensorCat

namespace Anticommuting

open SignTwistedAction (Line)

/-- The free commutative monoid on two generators as a monoidal category. -/
abbrev Exponents : Type := Discrete (ℕ × ℕ)

/-- The structure sign of a pair of exponents: `1` for generators that commute, and `-1` at the
second and the first generator for generators that anticommute. -/
def sign (t : Bool) (a b : ℕ × ℕ) : ℚ :=
  if t then (-1) ^ (a.2 * b.1) else 1

/-- Every sign squares to one. -/
theorem sign_mul_self (t : Bool) (a b : ℕ × ℕ) : sign t a b * sign t a b = 1 := by
  cases t <;> simp [sign, ← mul_pow]

/-- The sign is a two-cocycle. -/
theorem sign_cocycle (t : Bool) (a b c : ℕ × ℕ) :
    sign t a (b + c) * sign t b c = sign t (a + b) c * sign t a b := by
  cases t
  · simp [sign]
  · simp only [sign, if_true, ← pow_add, Prod.fst_add, Prod.snd_add]
    congr 1
    ring

/-- The isomorphism given by a sign. -/
def signIso (t : Bool) (a b : ℕ × ℕ) (d : Line t) : d ≅ d where
  hom := sign t a b
  inv := sign t a b
  hom_inv_id := sign_mul_self t a b
  inv_hom_id := sign_mul_self t a b

/-- Every element acts as the identity, with the signs as structure isomorphisms. -/
instance (t : Bool) : MonoidalLeftAction Exponents (Line t) where
  actionObj _ d := d
  actionHomLeft _ d := 𝟙 d
  actionHomRight _ _ _ g := g
  actionHom _ g := g
  actionAssocIso c c' d := signIso t c.as c'.as d
  actionUnitIso d := Iso.refl d
  actionHom_def _ g := (one_mul (M := ℚ) g).symm
  actionHomRight_id _ _ := rfl
  id_actionHomLeft _ _ := rfl
  actionHom_comp _ _ _ _ := rfl
  actionAssocIso_hom_naturality := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨e⟩ d d' ⟨⟨f⟩⟩ ⟨⟨g⟩⟩ h
    obtain rfl : a = b := f
    obtain rfl : c = e := g
    exact mul_comm (G := ℚ) h _
  actionUnitIso_hom_naturality g := (one_mul (M := ℚ) g).trans (mul_one (M := ℚ) g).symm
  whiskerLeft_actionHomLeft := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨⟨f⟩⟩ d
    obtain rfl : b = c := f
    exact (show sign t a b * (1 * sign t a b) = 1 by rw [one_mul, sign_mul_self]).symm
  whiskerRight_actionHomLeft := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨⟨f⟩⟩ d
    obtain rfl : a = b := f
    exact (show sign t a c * (1 * sign t a c) = 1 by rw [one_mul, sign_mul_self]).symm
  associator_actionHom c₁ c₂ c₃ d :=
    (congrArg (fun x : ℚ => x) (one_mul _)).trans (sign_cocycle t c₁.as c₂.as c₃.as)
  leftUnitor_actionHom c _ := by
    show (1 : ℚ) = sign t 0 c.as * 1
    simp [sign]
  rightUnitor_actionHom c _ := by
    show (1 : ℚ) = sign t c.as 0 * 1
    simp [sign]

/-- No functor between the lines on which the generators commute and anticommute is linear. -/
theorem isEmpty_leftLinear (F : Line false ⥤ Line true) : IsEmpty (F.LeftLinear Exponents) := by
  refine ⟨fun hF => ?_⟩
  let d : Line false := ⟨⟩
  let μ : Exponents → ℚ := fun c => Functor.LaxLeftLinear.μₗ F c d
  let δ : Exponents → ℚ := fun c => Functor.OplaxLeftLinear.δₗ F c d
  have hid : F.map (𝟙 d) = (1 : ℚ) := F.map_id d
  have hassoc (a b : ℕ × ℕ) : μ ⟨a + b⟩ = sign true a b * (μ ⟨b⟩ * μ ⟨a⟩) := by
    have h : μ (⟨a⟩ ⊗ ⟨b⟩) * F.map (signIso false a b d).hom = sign true a b * (μ ⟨b⟩ * μ ⟨a⟩) :=
      Functor.LaxLeftLinear.μₗ_associativity F (⟨a⟩ : Exponents) ⟨b⟩ d
    rwa [show (signIso false a b d).hom = 𝟙 d from rfl, hid, mul_one] at h
  have h := (hassoc (0, 1) (1, 0)).symm.trans (hassoc (1, 0) (0, 1))
  have hne (c : Exponents) : μ c ≠ 0 := fun h0 => by
    have := Functor.LeftLinear.μₗ_comp_δₗ F c d
    exact one_ne_zero (α := ℚ) (this.symm.trans (show μ c * δ c = 0 by rw [h0, zero_mul]))
  simp only [sign, if_true, mul_one, mul_zero, pow_one, pow_zero, one_mul, neg_mul] at h
  have h' := mul_ne_zero (hne ⟨(1, 0)⟩) (hne ⟨(0, 1)⟩)
  exact h' (by linarith [mul_comm (μ ⟨(1, 0)⟩) (μ ⟨(0, 1)⟩)])

/-- The functor between the two lines that keeps every morphism. -/
def same : Line false ⥤ Line true where
  obj _ := ⟨⟩
  map f := f

/-- The scalar of an element in the lax structure: `1` at the unit and `0` elsewhere. -/
def unitScalar (c : ℕ × ℕ) : ℚ :=
  if c = 0 then 1 else 0

/-- A product is the unit only if both factors are. -/
theorem unitScalar_add (s t : Bool) (a b : ℕ × ℕ) :
    unitScalar (a + b) * sign s a b = sign t a b * (unitScalar b * unitScalar a) := by
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · simp [ha, hb, unitScalar, sign]
    · simp [ha, hb, unitScalar]
  · have hab : a + b ≠ 0 := fun h => ha (add_eq_zero.1 h).1
    simp [ha, hab, unitScalar]

/-- The functor that keeps every morphism is lax linear. -/
@[implicit_reducible]
def laxLeftLinear : same.LaxLeftLinear Exponents where
  μₗ c _ := unitScalar c.as
  μₗ_naturality_left := by
    rintro ⟨a⟩ ⟨b⟩ ⟨⟨f⟩⟩ d
    obtain rfl : a = b := f
    exact mul_comm (G := ℚ) _ _
  μₗ_naturality_right _ _ _ f := mul_comm (G := ℚ) f _
  μₗ_associativity c c' _ := unitScalar_add false true c.as c'.as
  μₗ_unitality _ := (mul_one (M := ℚ) 1).symm

/-- The functor that keeps every morphism is oplax linear. -/
@[implicit_reducible]
def oplaxLeftLinear : same.OplaxLeftLinear Exponents where
  δₗ c _ := unitScalar c.as
  δₗ_naturality_left := by
    rintro ⟨a⟩ ⟨b⟩ ⟨⟨f⟩⟩ d
    obtain rfl : a = b := f
    exact mul_comm (G := ℚ) _ _
  δₗ_naturality_right _ _ _ f := mul_comm (G := ℚ) f _
  δₗ_associativity c c' _ := by
    have h := unitScalar_add true false c.as c'.as
    rw [mul_comm (unitScalar c'.as)] at h
    exact h
  δₗ_unitality_inv _ := (mul_one (M := ℚ) 1).symm

end Anticommuting

end TensorCat

end
