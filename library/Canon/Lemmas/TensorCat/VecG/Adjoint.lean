/-
Graded vector spaces over the complex numbers in the matrix model: the conjugate transpose,
cocycles with values of absolute value one, and the conjugate transpose of the braiding.
-/
import Canon.Lemmas.TensorCat.VecG.Basic
import Canon.Lemmas.TensorCat.VecG.Braided
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# The conjugate transpose on `Vec_G^ω` over the complex numbers

Over `ℂ` the conjugate transpose of a degree-preserving matrix preserves degrees. It is
conjugate-linear, reverses composition, squares to the identity, is positive, and commutes
with the tensor product of morphisms. When the cocycle takes values of absolute value one
it sends the associator and the unitors to their inverses.

* `TensorCat.VecG.adjoint f`: the conjugate transpose.
* `TensorCat.VecG.IsUnitaryCocycle ω`: the values of `ω` have absolute value one.
* `TensorCat.VecG.adjoint_associator_hom`, `TensorCat.VecG.adjoint_leftUnitor_hom`,
  `TensorCat.VecG.adjoint_rightUnitor_hom`: the structural isomorphisms are unitary.
-/

universe v

open CategoryTheory MonoidalCategory

open scoped ComplexOrder

namespace TensorCat

namespace VecG

variable {G : Type v} [Group G]

section Adjoint

variable {ω : groupCohomology.mulCocycles₃ G ℂˣ}

/-- The adjoint of a morphism: the conjugate transpose of its matrix. -/
def adjoint {X Y : VecG ℂ ω} (f : X ⟶ Y) : Y ⟶ X :=
  ofMat (mat f).conjTranspose (by
    intro j i h
    rw [Matrix.conjTranspose_apply, mat_eq_zero f (Ne.symm h), star_zero])

theorem mat_adjoint {X Y : VecG ℂ ω} (f : X ⟶ Y) : mat (adjoint f) = (mat f).conjTranspose :=
  rfl

theorem mat_adjoint_apply {X Y : VecG ℂ ω} (f : X ⟶ Y) (j : Y.ι) (i : X.ι) :
    mat (adjoint f) j i = star (mat f i j) := rfl

theorem adjoint_add {X Y : VecG ℂ ω} (f g : X ⟶ Y) :
    adjoint (f + g) = adjoint f + adjoint g :=
  mat_injective (Matrix.conjTranspose_add (mat f) (mat g))

theorem adjoint_smul {X Y : VecG ℂ ω} (c : ℂ) (f : X ⟶ Y) :
    adjoint (c • f) = starRingEnd ℂ c • adjoint f :=
  mat_injective (Matrix.conjTranspose_smul c (mat f))

theorem adjoint_comp {X Y Z : VecG ℂ ω} (f : X ⟶ Y) (g : Y ⟶ Z) :
    adjoint (f ≫ g) = adjoint g ≫ adjoint f :=
  mat_injective (Matrix.conjTranspose_mul (mat f) (mat g))

theorem adjoint_adjoint {X Y : VecG ℂ ω} (f : X ⟶ Y) : adjoint (adjoint f) = f :=
  mat_injective (Matrix.conjTranspose_conjTranspose (mat f))

theorem adjoint_id (X : VecG ℂ ω) : adjoint (𝟙 X) = 𝟙 X := by
  apply hom_ext
  intro i j
  rw [mat_adjoint_apply, mat_id_apply, mat_id_apply]
  by_cases h : i = j
  · subst h
    simp
  · simp [h, Ne.symm h]

theorem adjoint_mono {X Y : VecG ℂ ω} (e : X.ι ≃ Y.ι) (he : Obj.DegPreserving X Y e)
    (s : X.ι → ℂ) :
    adjoint (mono e he s) = mono e.symm he.symm (fun j => star (s (e.symm j))) := by
  apply hom_ext
  intro j i
  rw [mat_adjoint_apply, mat_mono_apply, mat_mono_apply]
  by_cases h : e i = j
  · subst h
    simp
  · have h' : e.symm j ≠ i := fun h' => h (by rw [← h', Equiv.apply_symm_apply])
    simp [h, h']

/-- The conjugate transpose is positive: `f† ≫ f = 0` only for `f = 0`. -/
theorem eq_zero_of_adjoint_comp_self {X Y : VecG ℂ ω} (f : X ⟶ Y)
    (h : adjoint f ≫ f = 0) : f = 0 := by
  apply mat_injective
  have h' : (mat f).conjTranspose * mat f = 0 := congrArg mat h
  exact Matrix.conjTranspose_mul_self_eq_zero.1 h'

theorem adjoint_tensorHom {W X Y Z : VecG ℂ ω} (f : W ⟶ X) (g : Y ⟶ Z) :
    adjoint (f ⊗ₘ g) = adjoint f ⊗ₘ adjoint g := by
  apply hom_ext
  intro p q
  rw [mat_adjoint_apply, mat_tensorHom, mat_tensorHom, mat_adjoint_apply, mat_adjoint_apply,
    star_mul']

end Adjoint

/-- A 3-cocycle with complex values of absolute value one. -/
class IsUnitaryCocycle (ω : groupCohomology.mulCocycles₃ G ℂˣ) : Prop where
  norm_eq_one : ∀ a b c : G, ‖(ω.1 a b c : ℂ)‖ = 1

theorem star_val_eq_inv {u : ℂˣ} (h : ‖(u : ℂ)‖ = 1) : star (u : ℂ) = ((u⁻¹ : ℂˣ) : ℂ) := by
  rw [Units.val_inv_eq_inv_val, Complex.inv_eq_conj h]
  rfl

theorem star_inv_val_eq {u : ℂˣ} (h : ‖(u : ℂ)‖ = 1) : star ((u⁻¹ : ℂˣ) : ℂ) = u := by
  rw [← star_val_eq_inv h, star_star]

instance isUnitaryCocycle_one : IsUnitaryCocycle (1 : groupCohomology.mulCocycles₃ G ℂˣ) where
  norm_eq_one _ _ _ := by
    change ‖((1 : ℂˣ) : ℂ)‖ = 1
    rw [Units.val_one, norm_one]

section Unitary

variable {ω : groupCohomology.mulCocycles₃ G ℂˣ}

/-- The associator of `Vec_G^ω` is unitary exactly when the values of `ω` have absolute
value one; this is the direction used for the unitary structure. -/
theorem adjoint_associator_hom [IsUnitaryCocycle ω] (X Y Z : VecG ℂ ω) :
    adjoint (α_ X Y Z).hom = (α_ X Y Z).inv := by
  rw [associator_hom_eq, associator_inv_eq, adjoint_mono]
  exact mono_congr (fun _ => rfl)
    (fun _ => star_val_eq_inv (IsUnitaryCocycle.norm_eq_one _ _ _))

/-- The left unitor is unitary as soon as the values `ω 1 1 g` have absolute value one. -/
theorem adjoint_leftUnitor_hom_of_norm_eq_one (h : ∀ g : G, ‖(ω.1 1 1 g : ℂ)‖ = 1)
    (X : VecG ℂ ω) : adjoint (λ_ X).hom = (λ_ X).inv := by
  rw [leftUnitor_hom_eq, leftUnitor_inv_eq, adjoint_mono]
  exact mono_congr (fun _ => rfl) (fun _ => star_inv_val_eq (h _))

/-- The right unitor is unitary as soon as the values `ω g 1 1` have absolute value one. -/
theorem adjoint_rightUnitor_hom_of_norm_eq_one (h : ∀ g : G, ‖(ω.1 g 1 1 : ℂ)‖ = 1)
    (X : VecG ℂ ω) : adjoint (ρ_ X).hom = (ρ_ X).inv := by
  rw [rightUnitor_hom_eq, rightUnitor_inv_eq, adjoint_mono]
  exact mono_congr (fun _ => rfl) (fun _ => star_val_eq_inv (h _))

/-- The left unitor of `Vec_G^ω` is unitary when the values of `ω` have absolute value
one. -/
theorem adjoint_leftUnitor_hom [IsUnitaryCocycle ω] (X : VecG ℂ ω) :
    adjoint (λ_ X).hom = (λ_ X).inv :=
  adjoint_leftUnitor_hom_of_norm_eq_one (fun _ => IsUnitaryCocycle.norm_eq_one _ _ _) X

/-- The right unitor of `Vec_G^ω` is unitary when the values of `ω` have absolute value
one. -/
theorem adjoint_rightUnitor_hom [IsUnitaryCocycle ω] (X : VecG ℂ ω) :
    adjoint (ρ_ X).hom = (ρ_ X).inv :=
  adjoint_rightUnitor_hom_of_norm_eq_one (fun _ => IsUnitaryCocycle.norm_eq_one _ _ _) X

/-- If the associator of three one-dimensional objects is unitary, the corresponding value
of the cocycle has absolute value one. -/
theorem norm_eq_one_of_adjoint_associator_hom (a b c : G)
    (h : adjoint (α_ (single ℂ ω a) (single ℂ ω b) (single ℂ ω c)).hom =
      (α_ (single ℂ ω a) (single ℂ ω b) (single ℂ ω c)).inv) :
    ‖(ω.1 a b c : ℂ)‖ = 1 := by
  rw [associator_hom_eq, associator_inv_eq, adjoint_mono] at h
  have h1 := congrArg (fun f => mat f (PUnit.unit, (PUnit.unit, PUnit.unit))
    ((PUnit.unit, PUnit.unit), PUnit.unit)) h
  simp only [mat_mono_apply] at h1
  have h2 : star (ω.1 a b c : ℂ) = ((ω.1 a b c)⁻¹ : ℂˣ) := by
    exact (if_pos rfl).symm.trans (h1.trans (if_pos rfl))
  have h3 : star (ω.1 a b c : ℂ) * (ω.1 a b c : ℂ) = 1 := by
    rw [h2, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have h4 : ‖(ω.1 a b c : ℂ)‖ * ‖(ω.1 a b c : ℂ)‖ = 1 := by
    have h5 := congrArg norm h3
    rwa [norm_mul, norm_star, norm_one] at h5
  nlinarith [norm_nonneg (ω.1 a b c : ℂ)]

end Unitary

end VecG

end TensorCat

/-!
## The conjugate transpose of the braiding of `Vec_G^(ω,c)`

When both components of an abelian 3-cocycle `(ω, c)` take complex values of absolute value
one, the braiding of `VecG ℂ (toCocycle ζ)` is unitary: its conjugate transpose is its
inverse.

* `TensorCat.VecG.IsUnitaryAbelianCocycle ζ`: the values of `ω` and `c` have absolute value
  one.
* `TensorCat.VecG.adjoint_braiding_hom`: the braiding is unitary.
-/

open CategoryTheory MonoidalCategory

namespace TensorCat

namespace VecG

open groupCohomology

variable {G : Type v} [CommGroup G]

/-- An abelian 3-cocycle `(ω, c)` with complex values of absolute value one. -/
class IsUnitaryAbelianCocycle (ζ : mulAbelianCocycles₃ G ℂˣ) : Prop where
  norm_assoc_eq_one : ∀ a b c : G, ‖(ζ.1.1 a b c : ℂ)‖ = 1
  norm_braid_eq_one : ∀ a b : G, ‖(ζ.1.2 a b : ℂ)‖ = 1

variable {ζ : mulAbelianCocycles₃ G ℂˣ}

/-- The underlying 3-cocycle of an abelian 3-cocycle with values of absolute value one has
values of absolute value one. -/
instance isUnitaryCocycle_toCocycle [IsUnitaryAbelianCocycle ζ] :
    IsUnitaryCocycle (mulAbelianCocycles₃.toCocycle ζ) where
  norm_eq_one := IsUnitaryAbelianCocycle.norm_assoc_eq_one

/-- The trivial abelian 3-cocycle has values of absolute value one. -/
instance isUnitaryAbelianCocycle_one :
    IsUnitaryAbelianCocycle (1 : mulAbelianCocycles₃ G ℂˣ) where
  norm_assoc_eq_one _ _ _ := by
    change ‖((1 : ℂˣ) : ℂ)‖ = 1
    rw [Units.val_one, norm_one]
  norm_braid_eq_one _ _ := by
    change ‖((1 : ℂˣ) : ℂ)‖ = 1
    rw [Units.val_one, norm_one]

/-- The braiding of an abelian 3-cocycle with values of absolute value one is unitary. -/
theorem adjoint_braiding_hom [IsUnitaryAbelianCocycle ζ]
    (X Y : VecG ℂ (mulAbelianCocycles₃.toCocycle ζ)) :
    adjoint (β_ X Y).hom = (β_ X Y).inv := by
  rw [braiding_hom_eq, braiding_inv_eq, adjoint_mono]
  exact mono_congr (fun _ => rfl)
    (fun _ => star_val_eq_inv (IsUnitaryAbelianCocycle.norm_braid_eq_one _ _))

end VecG

end TensorCat
