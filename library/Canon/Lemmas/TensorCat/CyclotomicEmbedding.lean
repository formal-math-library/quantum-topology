import Canon.Lemmas.SphericalCover.Fusion
import Canon.Lemmas.TensorCat.Cyclotomic
import Canon.Lemmas.TensorCat.GaussSumPositive
import Canon.Lemmas.TensorCat.GlobalDimPositive
import Canon.Lemmas.TensorCat.GlobalDimRibbon
import Canon.Lemmas.TensorCat.ModularGaussSum

/-!
# Embeddings of the maximal cyclotomic subfield and the invariants of a fusion category

For an embedding `ι` of the maximal cyclotomic subfield of an algebraically closed field `k` of
characteristic zero into `ℂ`:

* `TensorCat.exists_pos_map_of_isTotallyPositiveB`: a ring homomorphism from a subfield to `ℂ`
  maps a totally positive element to a positive real number;
* `TensorCat.exists_pos_map_globalDim`: `ι` maps the global dimension of a fusion category to
  a positive real number;
* `TensorCat.IsModular.map_gaussSum_mul_map_gaussSum`: in a modular category the images of the
  two Gauss sums have product the image of the global dimension.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- A ring homomorphism to `ℂ` from a subfield of a field of characteristic zero maps a totally
positive element of the subfield to a positive real number: the image is a root of the minimal
polynomial over `ℚ`. -/
theorem exists_pos_map_of_isTotallyPositiveB {k : Type*} [Field k] [CharZero k] {x : k}
    (hx : IsTotallyPositiveB x) (K : Subfield k) (h : x ∈ K) (ι : K →+* ℂ) :
    ∃ r : ℝ, 0 < r ∧ ι ⟨x, h⟩ = (r : ℂ) := by
  refine hx _ ?_
  have h1 : minpoly ℚ x = minpoly ℚ (⟨x, h⟩ : K) :=
    minpoly.algebraMap_eq (A := ℚ) (B := K) (B' := k) (Subtype.val_injective) (⟨x, h⟩ : K)
  rw [h1]
  have h2 := Polynomial.aeval_algHom_apply ι.toRatAlgHom (⟨x, h⟩ : K) (minpoly ℚ (⟨x, h⟩ : K))
  rw [minpoly.aeval, map_zero] at h2
  exact h2

section Fusion

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] (C : Type u) [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]

/-- The global dimension of a fusion category over an algebraically closed field of
characteristic zero lies in the maximal cyclotomic subfield. -/
theorem globalDim_mem_maxCyclotomic [IsFusion k C] : globalDim k C ∈ maxCyclotomic k := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  exact SphericalCover.globalDim_mem_maxCyclotomic k

/-- An embedding into `ℂ` of the maximal cyclotomic subfield maps the global dimension of a
fusion category over an algebraically closed field of characteristic zero to a positive real
number. -/
theorem exists_pos_map_globalDim [IsFusion k C] (ι : maxCyclotomic k →+* ℂ)
    (h : globalDim k C ∈ maxCyclotomic k) :
    ∃ r : ℝ, 0 < r ∧ ι ⟨globalDim k C, h⟩ = (r : ℂ) :=
  exists_pos_map_of_isTotallyPositiveB (isTotallyPositive_globalDim k C) _ h ι

end Fusion

section Modular

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C}

omit [CharZero k] in
/-- In a modular category the images of the two Gauss sums under an embedding of the maximal
cyclotomic subfield have product the image of the global dimension. -/
theorem IsModular.map_gaussSum_mul_map_gaussSum (h : IsModular k θ)
    (ι : maxCyclotomic k →+* ℂ) (h₁ : gaussSum k θ 1 ∈ maxCyclotomic k)
    (h₂ : gaussSum k θ (-1) ∈ maxCyclotomic k) (h₃ : globalDim k C ∈ maxCyclotomic k) :
    ι ⟨gaussSum k θ 1, h₁⟩ * ι ⟨gaussSum k θ (-1), h₂⟩ = ι ⟨globalDim k C, h₃⟩ := by
  rw [← map_mul]
  congr 1
  exact Subtype.ext (h.globalDim_eq_gaussSum_mul_gaussSum k).symm

end Modular

end TensorCat
