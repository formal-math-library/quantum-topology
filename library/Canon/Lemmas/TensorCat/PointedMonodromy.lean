import Canon.Lemmas.TensorCat.PointedLinear
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Double braidings and sums of the unit in the pointed category of a bicharacter

In the pointed braided category `TensorCat.Pointed b` of a bicharacter `b`, the double
braiding of the objects of degrees `g` and `h` is the scalar `b g h * b h g`, and over a
non-trivial ring the only object that is a direct sum of copies of the unit object is the
unit object itself (the category has no other direct sums).

* `TensorCat.Pointed.doubleBraiding_eq_id_iff`: the double braiding is an identity exactly
  when `b g h * b h g = 1`.
* `TensorCat.Pointed.exists_bicone_unit_iff`: an object is the point of a biproduct bicone of
  copies of the unit object, up to isomorphism, exactly when its degree is zero.
-/

universe v u

namespace TensorCat

namespace Pointed

open CategoryTheory CategoryTheory.Limits MonoidalCategory

variable {G : Type u} {R : Type v} [AddCommGroup G] [CommRing R] {b : Bicharacter G R}

/-- The scalar of a finite sum of morphisms is the sum of the scalars. -/
theorem scalar_sum {x y : Pointed b} {J : Type*} (s : Finset J) (f : J → (x ⟶ y)) :
    scalar (∑ j ∈ s, f j) = ∑ j ∈ s, scalar (f j) :=
  map_sum (⟨⟨scalar, rfl⟩, fun _ _ => rfl⟩ : (x ⟶ y) →+ R) f s

/-- The double braiding of two objects is the identity exactly when the product of the two
values of the bicharacter on their degrees is `1`. -/
theorem doubleBraiding_eq_id_iff (x y : Pointed b) :
    (β_ x y).hom ≫ (β_ y x).hom = 𝟙 (x ⊗ y) ↔
      b.toFun x.deg y.deg * b.toFun y.deg x.deg = 1 := by
  constructor
  · intro h
    have h' := congrArg scalar h
    rw [scalar_comp, scalar_braiding_hom, scalar_braiding_hom, scalar_id] at h'
    exact Units.ext (by rw [Units.val_mul, h', Units.val_one])
  · intro h
    apply hom_ext
    rw [scalar_comp, scalar_braiding_hom, scalar_braiding_hom, scalar_id, ← Units.val_mul, h,
      Units.val_one]

/-- Over a non-trivial ring, an object is isomorphic to a direct sum of finitely many copies
of the unit object, in the sense of a biproduct bicone, exactly when its degree is zero: the
only such direct sum that exists in this category is the one with a single summand. -/
theorem exists_bicone_unit_iff [Nontrivial R] (x : Pointed b) :
    (∃ (n : ℕ) (c : Bicone (fun _ : Fin n => 𝟙_ (Pointed b))),
      Nonempty c.IsBilimit ∧ Nonempty (x ≅ c.pt)) ↔ x.deg = 0 := by
  constructor
  · rintro ⟨n, c, ⟨hc⟩, ⟨e⟩⟩
    by_contra hx
    have h0 : ∀ j, scalar (e.hom ≫ c.π j) = 0 := fun j => scalar_eq_zero _ hx
    have h1 : 𝟙 x = e.hom ≫ (∑ j : Fin n, c.π j ≫ c.ι j) ≫ e.inv := by
      rw [IsBilimit.total hc, Category.id_comp, e.hom_inv_id]
    have h2 := congrArg scalar h1
    rw [Preadditive.sum_comp, Preadditive.comp_sum, scalar_sum, scalar_id] at h2
    have h3 : ∀ j : Fin n, scalar (e.hom ≫ (c.π j ≫ c.ι j) ≫ e.inv) = 0 := by
      intro j
      rw [Category.assoc, ← Category.assoc, scalar_comp, h0 j, zero_mul]
    rw [Finset.sum_eq_zero fun j _ => h3 j] at h2
    exact one_ne_zero h2
  · intro hx
    refine ⟨1, { pt := 𝟙_ _, π := fun _ => 𝟙 _, ι := fun _ => 𝟙 _, ι_π := fun j j' => ?_ },
      ⟨isBilimitOfTotal _ ?_⟩, ⟨isoOfUnit 1 hx⟩⟩
    · rw [Subsingleton.elim j j']
      simp
    · simp

end Pointed

end TensorCat
