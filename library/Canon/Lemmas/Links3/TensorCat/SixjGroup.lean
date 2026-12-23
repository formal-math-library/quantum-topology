/-
The 6j-symbols of a finite group.
-/
import Canon.Published3.TensorCat.SixjSymbols
import Mathlib.Data.Fintype.BigOperators

/-!
# The 6j-symbols of a finite group

A normalised three-cocycle on a finite group gives 6j-symbols with the elements as labels.
-/

universe u w

namespace Published3.SixjSymbols

variable {k : Type u} [Field k] {G : Type w} [Group G] [Fintype G] [DecidableEq G]

/-- The 6j-symbols of a finite group with a normalised three-cocycle `ω`: the label `c` splits in
one way into `a` and `b` if `c = a b`, and not otherwise, and the 6j-symbol of `a`, `b`, `c` is
`ω a b c`. -/
def ofCocycle (ω : G → G → G → kˣ) (h₁ : ∀ a b, ω a 1 b = 1)
    (h : ∀ a b c d, ω (a * b) c d * ω a b (c * d) = ω a b c * ω a (b * c) d * ω b c d) :
    SixjSymbols k G where
  V a b c := PLift (a * b = c)
  one := 1
  unitL a := ⟨mul_one a⟩
  unitR a := ⟨one_mul a⟩
  F a b c _ _ _ := ω a b c
  Finv a b c _ _ _ := ↑(ω a b c)⁻¹
  unitL_unique _ _ := rfl
  unitR_unique _ _ := rfl
  vacuum_right a _ x := (mul_one a).symm.trans x.down
  vacuum_left a _ x := (one_mul a).symm.trans x.down
  F_mul_Finv a b c u := by
    rintro ⟨_, ⟨rfl⟩, ⟨rfl⟩⟩ ⟨_, ⟨rfl⟩, ⟨_⟩⟩
    rw [Fintype.sum_eq_single ⟨b * c, ⟨(mul_assoc a b c).symm⟩, ⟨rfl⟩⟩, if_pos rfl, Units.mul_inv]
    rintro ⟨_, ⟨_⟩, ⟨rfl⟩⟩ hr
    exact absurd rfl hr
  Finv_mul_F a b c u := by
    rintro ⟨_, ⟨rfl⟩, ⟨rfl⟩⟩ ⟨_, ⟨_⟩, ⟨rfl⟩⟩
    rw [Fintype.sum_eq_single ⟨a * b, ⟨rfl⟩, ⟨mul_assoc a b c⟩⟩, if_pos rfl, Units.inv_mul]
    rintro ⟨_, ⟨rfl⟩, ⟨_⟩⟩ hr
    exact absurd rfl hr
  triangle x w _ _ _ := by rw [if_pos (Subsingleton.elim _ _), h₁, Units.val_one]
  pentagon x y z w u p q s t := by
    rintro ⟨rfl⟩ ⟨rfl⟩ ⟨rfl⟩ ⟨_⟩ ⟨rfl⟩ ⟨rfl⟩
    rw [Fintype.sum_subsingleton _ ⟨(mul_assoc (x * y) z w).symm⟩, Fintype.sum_eq_single (y * z),
      Fintype.sum_subsingleton _ ⟨(mul_assoc x y z).symm⟩, Fintype.sum_subsingleton _ ⟨rfl⟩,
      Fintype.sum_subsingleton _ ⟨mul_assoc y z w⟩]
    · exact mod_cast h x y z w
    · intro r hr
      refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun i _ => absurd i.down.symm hr

/-- The 6j-symbols of a finite group with all coefficients equal to one. -/
def ofGroup (k : Type u) [Field k] (G : Type w) [Group G] [Fintype G] [DecidableEq G] :
    SixjSymbols k G :=
  ofCocycle (fun _ _ _ => 1) (fun _ _ => rfl) fun _ _ _ _ => by simp

end Published3.SixjSymbols
