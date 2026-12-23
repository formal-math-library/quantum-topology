import Canon.CategoryTheory.Linear.DGSymmetricMonoidal
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Tactic.LinearCombination


namespace CategoryTheory.OddLineModel

open ChainDGCategory DGSymmetricMonoidalCategory

structure OddPow : Type where
  n : ℕ

def sgn (k : ℤ) : ℚ := ((k.negOnePow : ℤ) : ℚ)

theorem sgn_add (a b : ℤ) : sgn (a + b) = sgn a * sgn b := by
  simp only [sgn, Int.negOnePow_add, Units.val_mul, Int.cast_mul]

theorem sgn_zero : sgn 0 = 1 := by simp [sgn]

theorem sgn_of_eq_zero {k : ℤ} (h : k = 0) : sgn k = 1 := by rw [h, sgn_zero]

theorem sgn_two_mul (c : ℤ) : sgn (2 * c) = 1 := by
  rw [sgn, Int.negOnePow_even _ ⟨c, two_mul c⟩]
  rfl

theorem sgn_congr {a b : ℤ} (c : ℤ) (h : a = b + 2 * c) : sgn a = sgn b := by
  rw [h, sgn_add, sgn_two_mul, mul_one]

theorem sgn_mul_self (k : ℤ) : sgn k * sgn k = 1 := by
  rw [← sgn_add, ← two_mul, sgn_two_mul]

namespace OddPow

def shift (X Y : OddPow) : ℤ := (Y.n : ℤ) - X.n

scoped instance : Category OddPow where
  Hom _ _ := ℚ
  id _ := (1 : ℚ)
  comp f g := (f : ℚ) * g
  id_comp f := one_mul (f : ℚ)
  comp_id f := mul_one (f : ℚ)
  assoc f g h := mul_assoc (f : ℚ) g h

def q {X Y : OddPow} (f : X ⟶ Y) : ℚ := f

def ofQ {X Y : OddPow} (x : ℚ) : X ⟶ Y := x

theorem q_inj {X Y : OddPow} {f g : X ⟶ Y} (h : q f = q g) : f = g := h

theorem q_ofQ {X Y : OddPow} (x : ℚ) : q (ofQ x : X ⟶ Y) = x := rfl

theorem q_comp {X Y Z : OddPow} (f : X ⟶ Y) (g : Y ⟶ Z) : q (f ≫ g) = q f * q g := rfl

theorem q_id (X : OddPow) : q (𝟙 X) = 1 := rfl

scoped instance : Preadditive OddPow where
  homGroup _ _ := inferInstanceAs (AddCommGroup ℚ)
  add_comp _ _ _ f f' g := add_mul (q f) (q f') (q g)
  comp_add _ _ _ f g g' := mul_add (q f) (q g) (q g')

scoped instance : Linear ℚ OddPow where
  homModule _ _ := inferInstanceAs (Module ℚ ℚ)
  smul_comp _ _ _ r f g := smul_mul_assoc r (q f) (q g)
  comp_smul _ _ _ f r g := by
    change q f * (r * q g) = r * (q f * q g)
    ring

theorem q_zero {X Y : OddPow} : q (0 : X ⟶ Y) = 0 := rfl

theorem q_add {X Y : OddPow} (f g : X ⟶ Y) : q (f + g) = q f + q g := rfl

theorem q_smul {X Y : OddPow} (r : ℚ) (f : X ⟶ Y) : q (r • f) = r * q f := rfl

theorem q_units_smul {X Y : OddPow} (u : ℤˣ) (f : X ⟶ Y) :
    q (u • f) = ((u : ℤ) : ℚ) * q f := by
  rw [Units.smul_def]
  exact zsmul_eq_mul (q f) (u : ℤ)

def homDegSub (X Y : OddPow) (k : ℤ) : Submodule ℚ (X ⟶ Y) where
  carrier := {f | k ≠ shift X Y → q f = 0}
  add_mem' {a b} ha hb h := by
    change q a + q b = 0
    rw [ha h, hb h, add_zero]
  zero_mem' _ := rfl
  smul_mem' r a ha h := by
    change r * q a = 0
    rw [ha h, mul_zero]

theorem eq_or_zero {X Y : OddPow} {k : ℤ} {f : X ⟶ Y} (h : f ∈ homDegSub X Y k) :
    k = shift X Y ∨ q f = 0 := by
  by_cases hk : k = shift X Y
  · exact Or.inl hk
  · exact Or.inr (h hk)

def toTop (X Y : OddPow) : (X ⟶ Y) →+ homDegSub X Y (shift X Y) where
  toFun f := ⟨f, fun h => absurd rfl h⟩
  map_zero' := rfl
  map_add' _ _ := rfl

@[instance_reducible]
def decomp (X Y : OddPow) : DirectSum.Decomposition (homDegSub X Y) :=
  DirectSum.Decomposition.ofAddHom _
    ((DirectSum.of (fun k => ↥(homDegSub X Y k)) (shift X Y)).comp (toTop X Y))
    (AddMonoidHom.ext fun x => by simp [toTop])
    (DirectSum.addHom_ext fun i y => by
      obtain ⟨y, hy⟩ := y
      by_cases h : i = shift X Y
      · subst h
        simp only [AddMonoidHom.coe_comp, Function.comp_apply, DirectSum.coeAddMonoidHom_of,
          AddMonoidHom.id_apply]
        rfl
      · have e : (⟨y, hy⟩ : homDegSub X Y i) = 0 := Subtype.ext (hy h)
        rw [e, map_zero, map_zero]
        rfl)

scoped instance : ChainDGCategory ℚ OddPow where
  homDeg := homDegSub
  decomposition := decomp
  d _ _ := 0
  d_mem _ := Submodule.zero_mem _
  d_d _ := rfl
  id_mem X := fun h => absurd (by simp [shift]) h
  comp_mem {X Y Z p q' f g} hf hg := by
    intro h
    rw [q_comp]
    rcases eq_or_zero hf with rfl | hf0
    · rcases eq_or_zero hg with rfl | hg0
      · exact absurd (by simp only [shift]; ring) h
      · rw [hg0, mul_zero]
    · rw [hf0, zero_mul]
  d_comp f _ _ := by
    refine q_inj ?_
    simp only [LinearMap.zero_apply, q_add, q_comp, q_units_smul, q_zero]
    ring

theorem d_eq (X Y : OddPow) (f : X ⟶ Y) : d X Y f = 0 := rfl

def tens (X X' Y Y' : OddPow) :
    (X ⟶ X') →ₗ[ℚ] (Y ⟶ Y') →ₗ[ℚ] ((⟨X.n + Y.n⟩ : OddPow) ⟶ ⟨X'.n + Y'.n⟩) :=
  sgn (shift Y Y' * X.n) • LinearMap.mul ℚ ℚ

theorem q_tens {X X' Y Y' : OddPow} (f : X ⟶ X') (g : Y ⟶ Y') :
    q (tens X X' Y Y' f g) = sgn (shift Y Y' * X.n) * (q f * q g) := rfl

def braid (X Y : OddPow) : (⟨X.n + Y.n⟩ : OddPow) ≅ ⟨Y.n + X.n⟩ where
  hom := ofQ (sgn (X.n * Y.n))
  inv := ofQ (sgn (X.n * Y.n))
  hom_inv_id := sgn_mul_self _
  inv_hom_id := sgn_mul_self _

def assoc (X Y Z : OddPow) :
    (⟨(X.n + Y.n) + Z.n⟩ : OddPow) ≅ ⟨X.n + (Y.n + Z.n)⟩ where
  hom := ofQ 1
  inv := ofQ 1
  hom_inv_id := mul_one (1 : ℚ)
  inv_hom_id := mul_one (1 : ℚ)

theorem mem_zero_of {X Y : OddPow} (f : X ⟶ Y) (h : shift X Y = 0) : f ∈ homDeg X Y 0 :=
  fun h' => absurd h.symm h'

scoped instance : DGSymmetricMonoidalCategory ℚ OddPow where
  tensorObj X Y := ⟨X.n + Y.n⟩
  tensorHom {X X' Y Y'} := tens X X' Y Y'
  tensorHom_mem {X X' Y Y' p q' f g} hf hg := by
    intro h
    rw [q_tens]
    rcases eq_or_zero hf with rfl | hf0
    · rcases eq_or_zero hg with rfl | hg0
      · exact absurd (by simp only [shift]; push_cast; ring) h
      · rw [hg0, mul_zero, mul_zero]
    · rw [hf0, zero_mul, mul_zero]
  d_tensorHom g _ := by
    refine q_inj ?_
    simp only [d_eq, map_zero, LinearMap.zero_apply, q_add, q_units_smul, q_zero]
    ring
  tensorHom_id X Y := by
    refine q_inj ?_
    rw [q_tens, q_id, q_id, q_id, sgn_of_eq_zero (by simp [shift])]
    norm_num
  tensorHom_comp {X X' X'' Y Y' Y'' p q' f} f' g {g'} hf hg' := by
    refine q_inj ?_
    rw [q_comp, q_tens, q_tens, q_units_smul, q_tens, q_comp, q_comp]
    rcases eq_or_zero hf with rfl | hf0
    · rcases eq_or_zero hg' with rfl | hg0
      · have e : sgn (shift Y Y' * X.n) * sgn (shift Y' Y'' * X'.n) =
            sgn (shift X X' * shift Y' Y'') * sgn (shift Y Y'' * X.n) := by
          rw [← sgn_add, ← sgn_add]
          congr 1
          simp only [shift]
          ring
        change _ = sgn _ * _
        linear_combination (q f * q g * q f' * q g') * e
      · rw [hg0]; ring
    · rw [hf0]; ring
  associator X Y Z := assoc X Y Z
  associator_mem X Y Z := ⟨mem_zero_of _ (by simp only [shift]; push_cast; ring), rfl⟩
  associator_naturality {X X' Y Y' Z Z'} f g h := by
    refine q_inj ?_
    rw [q_comp, q_comp, q_tens, q_tens, q_tens, q_tens]
    change _ * 1 = 1 * _
    have e : sgn (shift Z Z' * ((X.n + Y.n : ℕ) : ℤ)) * sgn (shift Y Y' * X.n) =
        sgn (shift (⟨Y.n + Z.n⟩ : OddPow) ⟨Y'.n + Z'.n⟩ * X.n) * sgn (shift Z Z' * Y.n) := by
      rw [← sgn_add, ← sgn_add]
      congr 1
      simp only [shift]
      push_cast
      ring
    linear_combination (q f * q g * q h) * e
  braiding X Y := braid X Y
  braiding_mem X Y := ⟨mem_zero_of _ (by simp only [shift]; push_cast; ring), rfl⟩
  braiding_naturality {X X' Y Y' p q' f g} hf hg := by
    refine q_inj ?_
    rw [q_comp, q_units_smul, q_comp, q_tens, q_tens]
    change _ * sgn (X'.n * Y'.n) = _ * (sgn (X.n * Y.n) * _)
    rcases eq_or_zero hf with rfl | hf0
    · rcases eq_or_zero hg with rfl | hg0
      · have e : sgn (shift Y Y' * X.n) * sgn (X'.n * Y'.n) =
            sgn (shift X X' * shift Y Y') * (sgn (X.n * Y.n) * sgn (shift X X' * Y.n)) := by
          rw [← sgn_add, ← sgn_add, ← sgn_add]
          exact sgn_congr (X.n * shift Y Y') (by simp only [shift]; ring)
        change _ = sgn _ * _
        linear_combination (q f * q g) * e
      · rw [hg0]; ring
    · rw [hf0]; ring
  pentagon W X Y Z := by
    refine q_inj ?_
    rw [q_comp, q_comp, q_comp, q_tens, q_tens, sgn_of_eq_zero (by simp [shift]),
      sgn_of_eq_zero (by simp only [shift]; push_cast; ring)]
    change 1 * ((1 : ℚ) * 1) * (1 * (1 * (1 * 1))) = 1 * 1
    norm_num
  hexagon X Y Z := by
    refine q_inj ?_
    rw [q_comp, q_comp, q_comp, q_comp, q_tens, q_tens, sgn_of_eq_zero (by simp [shift]),
      sgn_of_eq_zero (k := shift (⟨X.n + Z.n⟩ : OddPow) ⟨Z.n + X.n⟩ * Y.n)
        (by simp only [shift]; push_cast; ring)]
    change 1 * (sgn (X.n * ((Y.n + Z.n : ℕ) : ℤ)) * 1) =
      1 * (sgn (X.n * Y.n) * 1) * (1 * (1 * (1 * sgn (X.n * Z.n))))
    have e : sgn (X.n * ((Y.n + Z.n : ℕ) : ℤ)) = sgn (X.n * Y.n) * sgn (X.n * Z.n) := by
      rw [← sgn_add]
      congr 1
      push_cast
      ring
    rw [e]
    ring
  symmetry X Y := by
    refine q_inj ?_
    change sgn (X.n * Y.n) * sgn (Y.n * X.n) = 1
    rw [mul_comm (Y.n : ℤ), sgn_mul_self]

end OddPow

end CategoryTheory.OddLineModel
