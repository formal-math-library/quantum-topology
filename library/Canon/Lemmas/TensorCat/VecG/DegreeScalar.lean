import Canon.TensorCat.VecG
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Natural endomorphisms of the identity functor of `Vec_G` from functions on `G`

A function `χ : G → k` gives a natural endomorphism of the identity functor of `Vec_G^ω`, which
multiplies the part of degree `g` of every object by `χ g`. It is a scalar only at the objects
on whose degrees `χ` is constant; the endomorphisms of the unit object, on the other hand, are
scalars. So for `G ≠ 1` not every natural endomorphism of the identity functor is compatible
with the action of `Vec_G^ω` on itself.

* `TensorCat.VecG.degreeScalar χ`: the natural endomorphism of the identity functor.
* `TensorCat.VecG.degreeScalar_app_ne_smul_id`: it is not a scalar at an object with basis
  vectors `i` and `j` such that `χ (deg i) ≠ χ (deg j)`.
* `TensorCat.VecG.exists_eq_smul_id_tensorUnit`: the endomorphisms of the unit object are
  scalars.
* `TensorCat.SignGraded`: the matrix model of the `ℤ/2`-graded complex vector spaces, with the
  object `TensorCat.SignGraded.unitPlusSign`, the sum `𝟙 ⊕ g` of the two simple objects, and the
  natural endomorphism `TensorCat.SignGraded.signScalar` of the identity functor, the sign of
  the degree, which is not a scalar at `𝟙 ⊗ (𝟙 ⊕ g)`; the endomorphisms of `𝟙 ⊗ (𝟙 ⊕ g)` form
  a space of dimension at most `2`.
-/

universe u v

namespace TensorCat

namespace VecG

open CategoryTheory MonoidalCategory

variable {k : Type u} [CommRing k] {G : Type v} [Group G]
  {ω : groupCohomology.mulCocycles₃ G kˣ}

/-- The natural endomorphism of the identity functor of `Vec_G^ω` that multiplies the part of
degree `g` of every object by `χ g`. -/
def degreeScalar (χ : G → k) : 𝟭 (VecG k ω) ⟶ 𝟭 (VecG k ω) where
  app X := mono (Equiv.refl X.ι) (Obj.DegPreserving.refl X) fun i => χ (X.deg i)
  naturality X Y f := by
    apply hom_ext
    intro i j
    change mat (f ≫ mono (Equiv.refl Y.ι) (Obj.DegPreserving.refl Y) fun i => χ (Y.deg i)) i j =
      mat (mono (Equiv.refl X.ι) (Obj.DegPreserving.refl X) (fun i => χ (X.deg i)) ≫ f) i j
    rw [mat_comp_mono, mat_mono_comp]
    by_cases h : X.deg i = Y.deg j
    · simp [h, mul_comm]
    · simp [mat_eq_zero f h]

theorem mat_degreeScalar_app (χ : G → k) (X : VecG k ω) (i j : X.ι) :
    mat ((degreeScalar χ).app X) i j = if i = j then χ (X.deg i) else 0 :=
  rfl

/-- The natural endomorphism `degreeScalar χ` is not a scalar at an object with two basis
vectors on whose degrees `χ` takes different values. -/
theorem degreeScalar_app_ne_smul_id (χ : G → k) (X : VecG k ω) (i j : X.ι)
    (h : χ (X.deg i) ≠ χ (X.deg j)) (t : k) : (degreeScalar χ).app X ≠ t • 𝟙 X := by
  intro h'
  have key (l : X.ι) : χ (X.deg l) = t := by
    have h1 : mat ((degreeScalar χ).app X) l l = mat (t • 𝟙 X) l l := by rw [h']
    rw [mat_degreeScalar_app, if_pos rfl, mat_smul, mat_id, Matrix.smul_apply, Matrix.one_apply,
      if_pos rfl, smul_eq_mul, mul_one] at h1
    exact h1
  exact h ((key i).trans (key j).symm)

/-- Every endomorphism of the unit object of `Vec_G^ω` is a scalar. -/
theorem exists_eq_smul_id_tensorUnit (f : End (𝟙_ (VecG k ω))) :
    ∃ t : k, f = t • 𝟙 (𝟙_ (VecG k ω)) := by
  refine ⟨mat f PUnit.unit PUnit.unit, hom_ext fun i j => ?_⟩
  obtain ⟨⟩ : i = PUnit.unit := rfl
  obtain ⟨⟩ : j = PUnit.unit := rfl
  rw [mat_smul, mat_id, Matrix.smul_apply, Matrix.one_apply, if_pos rfl, smul_eq_mul, mul_one]

end VecG

/-- The matrix model of the category of `ℤ/2`-graded complex vector spaces: `Vec_G` for the
group `ℤˣ = {1, -1}` of signs, with the trivial associator. -/
abbrev SignGraded : Type 1 :=
  VecG ℂ (1 : groupCohomology.mulCocycles₃ ℤˣ ℂˣ)

namespace SignGraded

open CategoryTheory MonoidalCategory

/-- The object `𝟙 ⊕ g` of the `ℤ/2`-graded vector spaces: two basis vectors, the first of degree
`1` and the second of degree `-1`. -/
def unitPlusSign : SignGraded :=
  VecG.Obj.of ℂ 1 (Fin 2) ![1, -1]

/-- The sign of the degree, a natural endomorphism of the identity functor of the `ℤ/2`-graded
vector spaces: the identity on the part of degree `1` and minus the identity on the part of
degree `-1`. -/
def signScalar : 𝟭 SignGraded ⟶ 𝟭 SignGraded :=
  VecG.degreeScalar fun g => ((g : ℤ) : ℂ)

/-- The sign of the degree is not a scalar at the object `𝟙 ⊗ (𝟙 ⊕ g)`. -/
theorem signScalar_app_ne_smul_id (t : ℂ) :
    signScalar.app (𝟙_ SignGraded ⊗ unitPlusSign) ≠ t • 𝟙 (𝟙_ SignGraded ⊗ unitPlusSign) := by
  refine VecG.degreeScalar_app_ne_smul_id _ _ (PUnit.unit, (0 : Fin 2)) (PUnit.unit, (1 : Fin 2))
    ?_ t
  change ((((1 : ℤˣ) * 1 : ℤˣ) : ℤ) : ℂ) ≠ ((((1 : ℤˣ) * (-1) : ℤˣ) : ℤ) : ℂ)
  norm_num

/-- The endomorphisms of `𝟙 ⊗ (𝟙 ⊕ g)` are diagonal matrices: they form a space of dimension at
most `2`. -/
theorem finrank_end_unit_tensor_unitPlusSign_le :
    Module.finrank ℂ (End (𝟙_ SignGraded ⊗ unitPlusSign)) ≤ 2 := by
  let F : End (𝟙_ SignGraded ⊗ unitPlusSign) →ₗ[ℂ] (Fin 2 → ℂ) :=
    { toFun := fun f a => VecG.mat f (PUnit.unit, a) (PUnit.unit, a)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hF : Function.Injective F := by
    intro f g h
    refine VecG.hom_ext ?_
    rintro ⟨⟨⟩, a⟩ ⟨⟨⟩, b⟩
    by_cases hab : a = b
    · subst hab
      exact congrFun h a
    · have hdeg : VecG.Obj.deg (𝟙_ SignGraded ⊗ unitPlusSign) (PUnit.unit, a) ≠
          VecG.Obj.deg (𝟙_ SignGraded ⊗ unitPlusSign) (PUnit.unit, b) := by
        change (1 : ℤˣ) * ![1, -1] a ≠ 1 * ![1, -1] b
        revert a b
        decide
      exact (VecG.mat_eq_zero f hdeg).trans (VecG.mat_eq_zero g hdeg).symm
  calc Module.finrank ℂ (End (𝟙_ SignGraded ⊗ unitPlusSign))
      ≤ Module.finrank ℂ (Fin 2 → ℂ) := LinearMap.finrank_le_finrank_of_injective hF
    _ = 2 := by simp

end SignGraded

end TensorCat
