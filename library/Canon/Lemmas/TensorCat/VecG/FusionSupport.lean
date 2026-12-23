import Canon.Lemmas.TensorCat.VecG.Simples

/-!
# The fusion rules of `Vec_G^ω` on the classes of simple objects

The product of the one-dimensional objects of degrees `x` and `y` is the one-dimensional
object of degree `x * y`, so an object isomorphic to the one-dimensional object of a degree
`w ≠ x * y` has no non-zero morphism to the product.

* `TensorCat.VecG.eq_zero_of_iso_single_of_ne`: the statement for objects isomorphic to
  one-dimensional objects.
* `TensorCat.VecG.eq_zero_of_ne_simpleClassEquiv_mul`: the statement for the chosen simple
  objects of the classes: a morphism `X_j ⟶ X_x ⊗ X_y` is zero unless `j` is the class of
  `x * y`.
-/

universe u v

open CategoryTheory MonoidalCategory

namespace TensorCat

namespace VecG

variable {k : Type u} [Field k] {G : Type v} [Group G]
  {ω : groupCohomology.mulCocycles₃ G kˣ}

/-- A morphism from an object isomorphic to the one-dimensional object of degree `w` to the
product of objects isomorphic to the one-dimensional objects of degrees `x` and `y` is zero
unless `w = x * y`. -/
theorem eq_zero_of_iso_single_of_ne {W X Y : VecG k ω} {w x y : G} (εW : W ≅ single k ω w)
    (εX : X ≅ single k ω x) (εY : Y ≅ single k ω y) (h : w ≠ x * y) (f : W ⟶ X ⊗ Y) :
    f = 0 := by
  obtain ⟨t⟩ := nonempty_single_tensor_single_iso (k := k) (ω := ω) x y
  have h0 := single_hom_eq_zero h (εW.inv ≫ f ≫ (εX.hom ⊗ₘ εY.hom) ≫ t.hom)
  have h1 : f = εW.hom ≫ (εW.inv ≫ f ≫ (εX.hom ⊗ₘ εY.hom) ≫ t.hom) ≫ t.inv ≫
      (εX.inv ⊗ₘ εY.inv) := by
    simp
  rw [h1, h0, Limits.zero_comp, Limits.comp_zero]

variable (k ω) in
/-- A morphism from the chosen simple object of a class `j` of `Vec_G^ω` to the product of the
chosen simple objects of the classes of `x` and `y` is zero unless `j` is the class of
`x * y`. -/
theorem eq_zero_of_ne_simpleClassEquiv_mul (x y : G) (j : SimpleClass (VecG k ω))
    (hj : j ≠ simpleClassEquiv k ω (x * y))
    (f : j.out ⟶ (simpleClassEquiv k ω x).out ⊗ (simpleClassEquiv k ω y).out) : f = 0 := by
  obtain ⟨w, rfl⟩ := (simpleClassEquiv k ω).surjective j
  exact eq_zero_of_iso_single_of_ne (nonempty_out_simpleClassEquiv_iso k ω w).some
    (nonempty_out_simpleClassEquiv_iso k ω x).some (nonempty_out_simpleClassEquiv_iso k ω y).some
    (fun hw => hj (congrArg _ hw)) f

end VecG

end TensorCat
