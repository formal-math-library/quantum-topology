import Canon.Lemmas.TensorCat.VecG.CStarPositive
import Canon.Lemmas.TensorCat.VecG.Pivotal
import Canon.TensorCat.UnitarySpherical

/-!
# `Vec_G^ω` as a unitary fusion category with its canonical spherical structure

For a finite group and a 3-cocycle with values of absolute value one the conjugate transpose and
the pivotal structure of the duals of graded vector spaces are a unitary fusion category with its
canonical spherical structure.

* `TensorCat.VecG.isUnitarySphericalFusion`: this fact.
-/

universe v

open CategoryTheory MonoidalCategory

namespace TensorCat

namespace VecG

open DaggerCategory

variable {G : Type v} [Group G] [Finite G] {ω : groupCohomology.mulCocycles₃ G ℂˣ}
  [IsUnitaryCocycle ω]

/-- `Vec_G^ω` over the complex numbers is a unitary fusion category with its canonical spherical
structure. -/
theorem isUnitarySphericalFusion : IsUnitarySphericalFusion (VecG ℂ ω) :=
  { cstarPositive := isCStarPositive ω
    leftTrace_eq_rightTrace := fun f => by rw [leftTrace_eq, rightTrace_eq]
    dagger_coevaluation := fun X => by
      rw [pivotalIso_hom_whiskerRight_comp_evaluation]
      apply hom_ext
      intro p u
      change Star.star (if p.1 = p.2 then (1 : ℂ) else 0) = if p.1 = p.2 then (1 : ℂ) else 0
      rw [apply_ite (Star.star : ℂ → ℂ), star_one, star_zero] }

end VecG

end TensorCat
