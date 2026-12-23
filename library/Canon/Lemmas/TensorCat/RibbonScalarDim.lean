import Canon.TensorCat.Modular
import Canon.Lemmas.TensorCat.SimpleClassSum
import Canon.Lemmas.TensorCat.TwistScalar
import Canon.Lemmas.Pivotal.Ribbon

/-!
# Twist and dimension scalars on a system of representatives

The scalars `TensorCat.twistScalar k θ X` and `TensorCat.ribbonScalarDim k θ X` take the same
values on isomorphic objects.  A sum over the isomorphism classes of simple objects of a
function of these two scalars, computed on the chosen representatives, can therefore be
computed on any finite family of simple objects that are pairwise non-isomorphic and contain
an isomorphic copy of every simple object.

## Main results

* `TensorCat.ribbonScalarDim_eq_of_iso`: isomorphic objects have the same dimension.
* `TensorCat.IsTwist.ribbonScalarDim_unit`: the unit object has dimension `1`.
* `TensorCat.finsum_twistScalar_ribbonScalarDim_eq_sum_of_complete`: sums over the classes of
  simple objects, on a system of representatives.
* `TensorCat.IsPremodular.premodularDim_eq`, `TensorCat.premodularDim_of_not_isPremodular`: the
  dimension of a pre-modular category is the sum `TensorCat.premodularDimAux` of the squares of
  the dimensions of the simple objects, and `0` outside pre-modular categories.
* `TensorCat.premodularDimAux_eq_sum_of_complete`: the sum of the squares of the dimensions.
-/

universe w v u

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- Isomorphic objects have the same dimension with respect to `θ`, as scalars. -/
theorem ribbonScalarDim_eq_of_iso (θ : 𝟭 C ≅ 𝟭 C) {X Y : C} (e : X ≅ Y) :
    ribbonScalarDim k θ X = ribbonScalarDim k θ Y := by
  unfold ribbonScalarDim
  rw [ribbonDim_eq_of_iso θ e]

/-- The unit object has dimension `1` with respect to a twist, when it is not zero. -/
theorem IsTwist.ribbonScalarDim_unit {θ : 𝟭 C ≅ 𝟭 C} (h : IsTwist θ) (h1 : 𝟙 (𝟙_ C) ≠ 0) :
    ribbonScalarDim k θ (𝟙_ C) = 1 := by
  unfold ribbonScalarDim
  rw [ribbonDim_unit θ h.app_unit]
  exact endScalar_id k h1

/-- A sum over the classes of simple objects of a function of the twist and the dimension of
the chosen representative does not depend on the representatives: it may be computed on any
simple objects `r a` in the classes `a`. -/
theorem finsum_twistScalar_ribbonScalarDim_eq_of_iso {M : Type*} [AddCommMonoid M]
    (θ : 𝟭 C ≅ 𝟭 C) (F : k → k → M) (r : SimpleClass C → C)
    (hr : ∀ a, Nonempty (r a ≅ a.out)) :
    ∑ᶠ a : SimpleClass C, F (twistScalar k θ a.out) (ribbonScalarDim k θ a.out) =
      ∑ᶠ a : SimpleClass C, F (twistScalar k θ (r a)) (ribbonScalarDim k θ (r a)) := by
  refine finsum_congr fun a => ?_
  obtain ⟨e⟩ := hr a
  rw [twistScalar_eq_of_iso k θ e, ribbonScalarDim_eq_of_iso k θ e]

/-- A sum over the classes of simple objects of a function of the twist and the dimension of
the chosen representative is the sum over a finite system of representatives of the simple
objects: a family of simple objects, pairwise non-isomorphic and containing an isomorphic copy
of every simple object. -/
theorem finsum_twistScalar_ribbonScalarDim_eq_sum_of_complete {M : Type*} [AddCommMonoid M]
    {ι : Type*} [Fintype ι] (S : ι → C) [∀ i, Simple (S i)]
    (hinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hsurj : ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ S i)) (θ : 𝟭 C ≅ 𝟭 C) (F : k → k → M) :
    ∑ᶠ a : SimpleClass C, F (twistScalar k θ a.out) (ribbonScalarDim k θ a.out) =
      ∑ i, F (twistScalar k θ (S i)) (ribbonScalarDim k θ (S i)) :=
  SimpleClass.finsum_out_eq_sum_of_complete S hinj hsurj
    (fun X => F (twistScalar k θ X) (ribbonScalarDim k θ X))
    (fun X Y _ _ ⟨e⟩ => by rw [twistScalar_eq_of_iso k θ e, ribbonScalarDim_eq_of_iso k θ e])

variable {k} in
/-- In a pre-modular category the dimension is the sum of the squares of the dimensions of the
simple objects. -/
theorem IsPremodular.premodularDim_eq {θ : 𝟭 C ≅ 𝟭 C} (h : IsPremodular k θ) :
    premodularDim k θ = premodularDimAux k θ :=
  if_pos h

/-- The dimension is `0` by default when `θ` does not make the category pre-modular. -/
theorem premodularDim_of_not_isPremodular {θ : 𝟭 C ≅ 𝟭 C} (h : ¬ IsPremodular k θ) :
    premodularDim k θ = 0 :=
  if_neg h

/-- The sum of the squares of the dimensions of the simple objects, on a finite system of
representatives. -/
theorem premodularDimAux_eq_sum_of_complete {ι : Type*} [Fintype ι] (S : ι → C)
    [∀ i, Simple (S i)] (hinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hsurj : ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ S i)) (θ : 𝟭 C ≅ 𝟭 C) :
    premodularDimAux k θ = ∑ i, ribbonScalarDim k θ (S i) ^ 2 :=
  finsum_twistScalar_ribbonScalarDim_eq_sum_of_complete k S hinj hsurj θ fun _ d => d ^ 2

end TensorCat
