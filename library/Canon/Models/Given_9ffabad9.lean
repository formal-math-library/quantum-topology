import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

namespace Given_9ffabad9

namespace GivenExample

end GivenExample

namespace GivenExample
namespace Sol

open CategoryTheory MonoidalCategory

/-- Objects: a natural number `deg`, thought of as the `deg`-th tensor power of a line. -/
structure Obj : Type where
  /-- The degree of the object. -/
  deg : ℕ

/-- Morphisms: `Hom X Y` is `ℤ` when `X` and `Y` have the same degree, and is `0` otherwise. -/
@[ext]
structure Hom (X Y : Obj) : Type where
  /-- The scalar of the morphism. -/
  val : ℤ
  /-- The scalar vanishes unless the source and the target have the same degree. -/
  eq_zero : X.deg ≠ Y.deg → val = 0

namespace Hom

variable {X Y Z : Obj}

/-- The scalar `1`, between two objects of the same degree. -/
def one (h : X.deg = Y.deg) : Hom X Y :=
  ⟨1, fun h' => absurd h h'⟩

/-- Composition is multiplication of scalars. -/
def comp (f : Hom X Y) (g : Hom Y Z) : Hom X Z :=
  ⟨f.val * g.val, fun h => by
    by_cases h1 : X.deg = Y.deg
    · rw [g.eq_zero (fun h2 => h (h1.trans h2)), mul_zero]
    · rw [f.eq_zero h1, zero_mul]⟩

/-- A scalar `X ⟶ Y` is also a scalar `W ⊗ X ⟶ W ⊗ Y`. -/
def whiskerLeft (W : Obj) (f : Hom X Y) : Hom ⟨W.deg + X.deg⟩ ⟨W.deg + Y.deg⟩ :=
  ⟨f.val, fun h => f.eq_zero (fun h' => h (congrArg (W.deg + ·) h'))⟩

/-- A scalar `X ⟶ Y` is also a scalar `X ⊗ W ⟶ Y ⊗ W`. -/
def whiskerRight (f : Hom X Y) (W : Obj) : Hom ⟨X.deg + W.deg⟩ ⟨Y.deg + W.deg⟩ :=
  ⟨f.val, fun h => f.eq_zero (fun h' => h (congrArg (· + W.deg) h'))⟩

instance : Zero (Hom X Y) :=
  ⟨⟨0, fun _ => rfl⟩⟩

instance : Add (Hom X Y) :=
  ⟨fun f g => ⟨f.val + g.val, fun h => by rw [f.eq_zero h, g.eq_zero h, add_zero]⟩⟩

instance : Neg (Hom X Y) :=
  ⟨fun f => ⟨-f.val, fun h => by rw [f.eq_zero h, neg_zero]⟩⟩

/-- The hom-groups: scalars are added as integers. -/
instance : AddCommGroup (Hom X Y) where
  add_assoc f g h := Hom.ext (add_assoc f.val g.val h.val)
  zero_add f := Hom.ext (zero_add f.val)
  add_zero f := Hom.ext (add_zero f.val)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel f := Hom.ext (neg_add_cancel f.val)
  add_comm f g := Hom.ext (add_comm f.val g.val)

end Hom

instance : Category.{0, 0} Obj where
  Hom := Hom
  id _ := Hom.one rfl
  comp f g := Hom.comp f g
  id_comp f := Hom.ext (one_mul f.val)
  comp_id f := Hom.ext (mul_one f.val)
  assoc f g h := Hom.ext (mul_assoc f.val g.val h.val)

section

variable {X Y Z : Obj}

@[simp] theorem id_val (X : Obj) : Hom.val (𝟙 X) = 1 := rfl

@[simp] theorem comp_val (f : X ⟶ Y) (g : Y ⟶ Z) : Hom.val (f ≫ g) = Hom.val f * Hom.val g := rfl

/-- The isomorphism with both directions the scalar `1`, between two objects of the same degree. -/
def isoOfEq (h : X.deg = Y.deg) : X ≅ Y where
  hom := Hom.one h
  inv := Hom.one h.symm
  hom_inv_id := Hom.ext (mul_one 1)
  inv_hom_id := Hom.ext (mul_one 1)

end

instance : Preadditive Obj where
  homGroup X Y := inferInstanceAs (AddCommGroup (Hom X Y))
  add_comp _ _ _ f f' g := Hom.ext (add_mul f.val f'.val g.val)
  comp_add _ _ _ f g g' := Hom.ext (mul_add f.val g.val g'.val)

section

variable {X Y : Obj}

@[simp] theorem zero_val : Hom.val (0 : X ⟶ Y) = 0 := rfl

@[simp] theorem add_val (f g : X ⟶ Y) : Hom.val (f + g) = Hom.val f + Hom.val g := rfl

/-- Taking the scalar of a morphism, as an additive map. -/
def valHom (X Y : Obj) : (X ⟶ Y) →+ ℤ where
  toFun f := Hom.val f
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The scalar of a finite sum of morphisms is the sum of their scalars. -/
theorem sum_val {ι : Type} (s : Finset ι) (F : ι → (X ⟶ Y)) :
    Hom.val (∑ i ∈ s, F i) = ∑ i ∈ s, Hom.val (F i) :=
  map_sum (valHom X Y) F s

end

instance : MonoidalCategoryStruct Obj where
  tensorObj X Y := ⟨X.deg + Y.deg⟩
  whiskerLeft W _ _ f := Hom.whiskerLeft W f
  whiskerRight f W := Hom.whiskerRight f W
  tensorHom f g := Hom.comp (Hom.whiskerRight f _) (Hom.whiskerLeft _ g)
  tensorUnit := ⟨0⟩
  associator X Y Z := isoOfEq (Nat.add_assoc X.deg Y.deg Z.deg)
  leftUnitor X := isoOfEq (Nat.zero_add X.deg)
  rightUnitor X := isoOfEq (Nat.add_zero X.deg)

section

variable {X Y X' Y' : Obj}

@[simp] theorem tensorObj_deg (X Y : Obj) : (X ⊗ Y).deg = X.deg + Y.deg := rfl

@[simp] theorem whiskerLeft_val (W : Obj) (f : X ⟶ Y) : Hom.val (W ◁ f) = Hom.val f := rfl

@[simp] theorem whiskerRight_val (f : X ⟶ Y) (W : Obj) : Hom.val (f ▷ W) = Hom.val f := rfl

@[simp] theorem tensorHom_val (f : X ⟶ Y) (g : X' ⟶ Y') :
    Hom.val (f ⊗ₘ g) = Hom.val f * Hom.val g := rfl

@[simp] theorem associator_hom_val (X Y Z : Obj) : Hom.val (α_ X Y Z).hom = 1 := rfl

@[simp] theorem associator_inv_val (X Y Z : Obj) : Hom.val (α_ X Y Z).inv = 1 := rfl

@[simp] theorem leftUnitor_hom_val (X : Obj) : Hom.val (λ_ X).hom = 1 := rfl

@[simp] theorem rightUnitor_hom_val (X : Obj) : Hom.val (ρ_ X).hom = 1 := rfl

end

instance : MonoidalCategory Obj where
  tensorHom_def _ _ := rfl
  id_tensorHom_id _ _ := Hom.ext (mul_one 1)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ :=
    Hom.ext (mul_mul_mul_comm (Hom.val f₁) (Hom.val f₂) (Hom.val g₁) (Hom.val g₂))
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality f₁ f₂ f₃ := Hom.ext (by simp [mul_assoc])
  leftUnitor_naturality f := Hom.ext (by simp)
  rightUnitor_naturality f := Hom.ext (by simp)
  pentagon _ _ _ _ := Hom.ext (by simp)
  triangle _ _ := Hom.ext (by simp)

instance : MonoidalPreadditive Obj where
  whiskerLeft_zero := rfl
  zero_whiskerRight := rfl
  whiskerLeft_add _ _ := rfl
  add_whiskerRight _ _ := rfl

instance : SymmetricCategory Obj where
  braiding X Y := isoOfEq (Nat.add_comm X.deg Y.deg)
  braiding_naturality_right _ _ _ f :=
    Hom.ext ((mul_one (Hom.val f)).trans (one_mul (Hom.val f)).symm)
  braiding_naturality_left f _ :=
    Hom.ext ((mul_one (Hom.val f)).trans (one_mul (Hom.val f)).symm)
  hexagon_forward _ _ _ := rfl
  hexagon_reverse _ _ _ := rfl
  symmetry _ _ := Hom.ext (mul_one 1)

@[simp] theorem braiding_hom_val (X Y : Obj) : Hom.val (β_ X Y).hom = 1 := rfl

/-- Vandermonde's identity, with values in `ℤ`: the `ħᵏ`-coefficient of
`(1 + ħ)^(m + n) = (1 + ħ)^m * (1 + ħ)^n`. -/
theorem vandermonde (m n k : ℕ) :
    ((m + n).choose k : ℤ) =
      ∑ p ∈ Finset.antidiagonal k, (m.choose p.1 : ℤ) * (n.choose p.2 : ℤ) := by
  induction m generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Finset.Nat.antidiagonal_succ, Finset.sum_cons, Finset.sum_map]
      simp
  | succ m ih =>
    cases k with
    | zero => simp
    | succ k =>
      have h1 : m + 1 + n = (m + n) + 1 := by omega
      rw [h1, Nat.choose_succ_succ, Nat.cast_add, ih k, ih (k + 1)]
      rw [Finset.Nat.antidiagonal_succ, Finset.sum_cons, Finset.sum_map, Finset.sum_cons,
        Finset.sum_map]
      simp [Nat.choose_succ_succ, add_mul, Finset.sum_add_distrib]
      abel

/-- The `ħⁿ`-coefficient of the braiding `(1 + ħ)^(deg X * deg Y) • σ_{X,Y}`: the scalar
`(deg X * deg Y).choose n`. -/
def qCoeff (n : ℕ) (X Y : Obj) : X ⊗ Y ⟶ Y ⊗ X :=
  ⟨((X.deg * Y.deg).choose n : ℤ), fun h => absurd (Nat.add_comm X.deg Y.deg) h⟩

@[simp] theorem qCoeff_val (n : ℕ) (X Y : Obj) :
    Hom.val (qCoeff n X Y) = ((X.deg * Y.deg).choose n : ℤ) := rfl

/-- The hom-groups are not all zero: no identity morphism vanishes. -/
theorem id_ne_zero (X : Obj) : 𝟙 X ≠ 0 :=
  fun h => Int.one_ne_zero (congrArg Hom.val h)

/-- Only the zero morphism goes between objects of different degrees. -/
theorem eq_zero_of_deg_ne {X Y : Obj} (h : X.deg ≠ Y.deg) (f : X ⟶ Y) : f = 0 :=
  Hom.ext (Hom.eq_zero f h)

/-- Objects of different degrees are not isomorphic. -/
theorem isEmpty_iso_of_deg_ne {X Y : Obj} (h : X.deg ≠ Y.deg) : IsEmpty (X ≅ Y) :=
  ⟨fun e => id_ne_zero X (by
    rw [← e.hom_inv_id, eq_zero_of_deg_ne h e.hom, Limits.zero_comp])⟩

end Sol
end GivenExample

end Given_9ffabad9
