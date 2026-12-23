import Canon.Lemmas.TensorCat.PointedSkelPivotal

/-!
# Square roots of the dimensions in the pointed category of a group

In the skeletal pointed category `TensorCat.PointedSkel k A` of a group `A` with a pivotal
structure, the dimension of an object is the scalar of the inverse of its pivotal isomorphism
times the identity of the unit object. So a number whose square times the identity is the
dimension of an object is a square root of that scalar, and it is not zero. For the pivotal
structure of the trivial character every dimension is `1`, and the numbers `1` and `-1` are
square roots of it.

## Main results

* `TensorCat.PointedSkel.dim_eq_smul_id`: the dimension of an object.
* `TensorCat.PointedSkel.sq_smul_id_eq_dim_iff`,
  `TensorCat.PointedSkel.ne_zero_of_sq_smul_id_eq_dim`: square roots of the dimension.
* `TensorCat.PointedSkel.sq_smul_id_eq_dim_charPivotal_one`: square roots of `1` for the
  trivial character.
-/

universe w u

namespace TensorCat.PointedSkel

open CategoryTheory MonoidalCategory PivotalCategoryB

variable {k : Type w} [Field k] {A : Type u} [Group A]

section

variable [PivotalCategoryB (PointedSkel k A)]

/-- The dimension of an object of the pointed category is the scalar of the inverse of its
pivotal isomorphism times the identity of the unit object. -/
theorem dim_eq_smul_id (X : PointedSkel k A) :
    dim X = (pivotalIso X).inv.1 • 𝟙 (𝟙_ (PointedSkel k A)) :=
  hom_ext (by simp [dim, leftTrace])

/-- A number whose square times the identity of the unit object is the dimension of an object
is a square root of the scalar of the inverse of the pivotal isomorphism of the object. -/
theorem sq_smul_id_eq_dim_iff {X : PointedSkel k A} {c : k} :
    c ^ 2 • 𝟙 (𝟙_ (PointedSkel k A)) = dim X ↔ c ^ 2 = (pivotalIso X).inv.1 := by
  rw [dim_eq_smul_id]
  exact ⟨fun h => smul_id_injective k (id_ne_zero _) h, fun h => by rw [h]⟩

/-- A number whose square times the identity of the unit object is the dimension of an object
of the pointed category is not zero. -/
theorem ne_zero_of_sq_smul_id_eq_dim {X : PointedSkel k A} {c : k}
    (h : c ^ 2 • 𝟙 (𝟙_ (PointedSkel k A)) = dim X) : c ≠ 0 := by
  intro h0
  have h1 := sq_smul_id_eq_dim_iff.1 h
  rw [h0, zero_pow two_ne_zero] at h1
  exact iso_hom_val_ne_zero (pivotalIso X).symm h1.symm

end

/-- For the pivotal structure of the trivial character every object of the pointed category
has dimension `1`: a number with square `1` is a square root of the dimension. -/
theorem sq_smul_id_eq_dim_charPivotal_one {c : k} (hc : c ^ 2 = 1) (X : PointedSkel k A) :
    c ^ 2 • 𝟙 (𝟙_ (PointedSkel k A)) =
      @PivotalCategoryB.dim _ _ _ _ (charPivotal (1 : A →* kˣ)) X := by
  refine (@sq_smul_id_eq_dim_iff k _ A _ (charPivotal 1) X c).2 (hc.trans ?_)
  rw [charPivotal_inv_val]
  simp

end TensorCat.PointedSkel
