import Canon.Lemmas.TensorCat.Unitarise.SemisimpleCStarSchur
import Canon.TensorCat.Unitary.CStarTensor

/-!
# Semisimple C*-categories in the toolkit

A C*-category satisfies the two positivity laws, and a semisimple one is semisimple and locally
finite abelian, so that the lemmas on semisimple C*-categories of this library apply to it.
-/

universe v u

open CategoryTheory

namespace TensorCat

open DaggerCategory

variable (D : Type u) [Category.{v} D] [Preadditive D] [Linear ℂ D] [DaggerCategory D]

/-- The dagger of a C*-category is proper: the C*-identity forces `f = 0` when `f† ∘ f = 0`. -/
theorem IsCStarCategory.eq_zero_of_dagger_comp_self [IsCStarCategory D] {X Y : D} (f : X ⟶ Y)
    (h : dagger f ≫ f = 0) : f = 0 := by
  obtain ⟨N, hdef, -, -, hstar⟩ := IsCStarCategory.exists_cstarNorm (C := D)
  have h' := hstar Y X (dagger f)
  rw [dagger_dagger, h, map_zero] at h'
  have := hdef Y X (dagger f) (pow_eq_zero_iff two_ne_zero |>.1 h'.symm)
  rw [← dagger_dagger f, this, map_zero]

/-- A C*-category satisfies the two positivity laws. -/
theorem IsCStarCategory.isCStarCat [IsCStarCategory D] : IsCStarCat D :=
  ⟨fun f h => IsCStarCategory.eq_zero_of_dagger_comp_self D f h, IsCStarCategory.cstarPositive⟩

/-- A semisimple C*-category is locally finite abelian. -/
theorem IsSemisimpleCStarCategory.isLocallyFinite [IsSemisimpleCStarCategory D] :
    IsLocallyFinite ℂ D :=
  have := IsSemisimpleCStarCategory.hasFiniteBiproducts (C := D)
  isLocallyFinite_of_scalar_biproducts
    (fun _ _ f h => IsCStarCategory.eq_zero_of_dagger_comp_self D f h)
    IsSemisimpleCStarCategory.exists_simples_biproduct

/-- A semisimple C*-category is semisimple. -/
theorem IsSemisimpleCStarCategory.isSemisimple [IsSemisimpleCStarCategory D] : IsSemisimple D :=
  isSemisimple_of_scalar_biproducts
    (fun _ _ f h => IsCStarCategory.eq_zero_of_dagger_comp_self D f h)
    IsSemisimpleCStarCategory.exists_simples_biproduct

/-- A category that is semisimple, locally finite and satisfies the two positivity laws is a
semisimple C*-category. -/
theorem IsSemisimpleCStarCategory.of_isCStarCat [IsLocallyFinite ℂ D] [IsSemisimple D]
    [IsCStarCat D] : IsSemisimpleCStarCategory D where
  cstarPositive := IsCStarCat.cstarPositive
  exists_cstarNorm := exists_cstarSeminorm
  hasFiniteBiproducts := IsLocallyFinite.hasFiniteBiproducts ℂ D
  exists_simples_biproduct X := by
    obtain ⟨n, S, b, hS, hb, hX⟩ := IsSemisimple.isSemisimpleObject X
    exact ⟨n, S, b, fun i => (have := hS i; bijective_algebraMap_end_of_simple' (S i)), hb, hX⟩

end TensorCat
