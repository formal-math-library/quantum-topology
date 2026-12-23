/-
Graded vector spaces over the complex numbers in the matrix model: a cocycle for which the
conjugate transpose does not invert the associator.
-/
import Canon.Lemmas.TensorCat.VecG.Adjoint
import Mathlib.Data.ZMod.Basic

/-!
# A cocycle of `ℤ/3` whose associator is not unitary

The coboundary of a 2-cochain is a 3-cocycle. For the 2-cochain on `ℤ/3` with value `2` at
the pair `(1, 2)` and `1` elsewhere, the coboundary takes the value `2` at `(1, 1, 1)` and
the value `1` whenever two of its arguments are trivial. So in `Vec_G^ω` over the complex
numbers, with the conjugate transpose, the unitors are unitary and the associator of the
line of degree `1` with itself is not.

* `TensorCat.VecG.coboundaryCocycle f`: the coboundary of a 2-cochain.
* `TensorCat.VecG.stretchedCocycle`: the cocycle on `ℤ/3`.
* `TensorCat.VecG.adjoint_associator_hom_ne_inv_stretchedCocycle`: the associator is not
  unitary.
-/

universe u v

open CategoryTheory MonoidalCategory

namespace TensorCat

namespace VecG

open groupCohomology

section Coboundary

variable {G : Type v} [Group G] {M : Type u} [CommGroup M]

/-- The coboundary of a 2-cochain `f`, the 3-cocycle
`(a, b, c) ↦ f b c * f a (b c) * (f (a b) c)⁻¹ * (f a b)⁻¹`. -/
def coboundaryCocycle (f : G → G → M) : mulCocycles₃ G M :=
  ⟨fun a b c => f b c * f a (b * c) * (f (a * b) c)⁻¹ * (f a b)⁻¹, by
    refine groupCohomology.mem_mulCocycles₃.2 ?_
    intro a b c d
    simp only [mul_assoc]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel⟩

/-- The values of the coboundary of a 2-cochain. -/
theorem coboundaryCocycle_apply (f : G → G → M) (a b c : G) :
    (coboundaryCocycle f).1 a b c = f b c * f a (b * c) * (f (a * b) c)⁻¹ * (f a b)⁻¹ := rfl

/-- The coboundary of a 2-cochain with `f 1 g = 1` for all `g` has `ω 1 1 g = 1`. -/
theorem coboundaryCocycle_one_one (f : G → G → M) (h : ∀ g, f 1 g = 1) (g : G) :
    (coboundaryCocycle f).1 1 1 g = 1 := by
  simp [coboundaryCocycle_apply, h]

/-- The coboundary of a 2-cochain with `f g 1 = 1` for all `g` has `ω g 1 1 = 1`. -/
theorem coboundaryCocycle_one_one_right (f : G → G → M) (h : ∀ g, f g 1 = 1) (g : G) :
    (coboundaryCocycle f).1 g 1 1 = 1 := by
  simp [coboundaryCocycle_apply, h]

end Coboundary

section Stretched

/-- The 2-cochain on `ℤ/3` with value `2` at the pair `(1, 2)` and `1` elsewhere. -/
noncomputable def stretchedCochain (a b : Multiplicative (ZMod 3)) : ℂˣ :=
  if a.toAdd = 1 ∧ b.toAdd = 2 then Units.mk0 2 two_ne_zero else 1

/-- The 3-cocycle on `ℤ/3` with complex values that is the coboundary of the 2-cochain with
value `2` at `(1, 2)` and `1` elsewhere. -/
noncomputable def stretchedCocycle : mulCocycles₃ (Multiplicative (ZMod 3)) ℂˣ :=
  coboundaryCocycle stretchedCochain

/-- The cocycle takes the value `1` at `(1, 1, g)`. -/
theorem stretchedCocycle_one_one (g : Multiplicative (ZMod 3)) :
    stretchedCocycle.1 1 1 g = 1 :=
  coboundaryCocycle_one_one stretchedCochain
    (fun g => if_neg (fun h : (1 : Multiplicative (ZMod 3)).toAdd = 1 ∧ g.toAdd = 2 =>
      absurd h.1 (by decide))) g

/-- The cocycle takes the value `1` at `(g, 1, 1)`. -/
theorem stretchedCocycle_one_one_right (g : Multiplicative (ZMod 3)) :
    stretchedCocycle.1 g 1 1 = 1 :=
  coboundaryCocycle_one_one_right stretchedCochain
    (fun g => if_neg (fun h : g.toAdd = 1 ∧ (1 : Multiplicative (ZMod 3)).toAdd = 2 =>
      absurd h.2 (by decide))) g

/-- The cocycle takes the value `2` at the triple of generators. -/
theorem stretchedCocycle_gen :
    (stretchedCocycle.1 (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
      (Multiplicative.ofAdd 1) : ℂ) = 2 := by
  have h1 : stretchedCochain (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) = 1 :=
    if_neg (fun h => absurd h.2 (by decide))
  have h2 : stretchedCochain (Multiplicative.ofAdd 1)
      (Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1) = Units.mk0 2 two_ne_zero :=
    if_pos ⟨rfl, by decide⟩
  have h3 : stretchedCochain (Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1)
      (Multiplicative.ofAdd 1) = 1 :=
    if_neg (fun h => absurd h.2 (by decide))
  rw [stretchedCocycle, coboundaryCocycle_apply, h1, h2, h3]
  simp

/-- The unitors of `Vec_G^ω` for the stretched cocycle are unitary. -/
theorem adjoint_leftUnitor_hom_stretchedCocycle (X : VecG ℂ stretchedCocycle) :
    adjoint (λ_ X).hom = (λ_ X).inv :=
  adjoint_leftUnitor_hom_of_norm_eq_one (fun g => by
    rw [stretchedCocycle_one_one, Units.val_one, norm_one]) X

/-- The unitors of `Vec_G^ω` for the stretched cocycle are unitary. -/
theorem adjoint_rightUnitor_hom_stretchedCocycle (X : VecG ℂ stretchedCocycle) :
    adjoint (ρ_ X).hom = (ρ_ X).inv :=
  adjoint_rightUnitor_hom_of_norm_eq_one (fun g => by
    rw [stretchedCocycle_one_one_right, Units.val_one, norm_one]) X

/-- The associator of `Vec_G^ω` for the stretched cocycle is not unitary: on the line of
degree `1` it is the scalar `2`. -/
theorem adjoint_associator_hom_ne_inv_stretchedCocycle :
    adjoint (α_ (single ℂ stretchedCocycle (Multiplicative.ofAdd 1))
        (single ℂ stretchedCocycle (Multiplicative.ofAdd 1))
        (single ℂ stretchedCocycle (Multiplicative.ofAdd 1))).hom ≠
      (α_ (single ℂ stretchedCocycle (Multiplicative.ofAdd 1))
        (single ℂ stretchedCocycle (Multiplicative.ofAdd 1))
        (single ℂ stretchedCocycle (Multiplicative.ofAdd 1))).inv := by
  intro h
  have h1 := norm_eq_one_of_adjoint_associator_hom _ _ _ h
  rw [stretchedCocycle_gen] at h1
  norm_num at h1

end Stretched

end VecG

end TensorCat
