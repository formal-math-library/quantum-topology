import Canon.Lemmas.FurtherTheory.UnitaryDimension.Examples
import Canon.TensorCat.Witnesses.SignTwist

/-!
# Hilbert spaces as a C*-fusion category

* `FurtherTheory.UnitaryDim.isCStarFusion_fdHilb`, `FurtherTheory.UnitaryDim.FPdim_fdHilb`.
-/

open CategoryTheory MonoidalCategory

namespace FurtherTheory.UnitaryDim

open TensorCat DaggerCategory

section HilbertSpaces

/-- The adjoint makes finite-dimensional Hilbert spaces a C*-fusion category. -/
theorem isCStarFusion_fdHilb :
    letI := FdHilb.adjointDagger
    IsCStarFusion FdHilb := by
  let _ := FdHilb.adjointDagger
  have h := FurtherNotions.isUnitaryFusion_adjointDagger
  exact { h with cstarPositive := fun _ _ f => h.exists_comp_dagger_eq f }

/-- The Frobenius–Perron dimension of a Hilbert space is its dimension. -/
theorem FPdim_fdHilb (X : FdHilb) : FPdim X = Module.finrank ℂ X := by
  have : IsFusion ℂ (FGModuleCat.{0} ℂ) := fgModuleCat_isFusion
  rw [← FrobeniusPerron.FPdim_map_obj ℂ ℂ FdHilb.forget X, FrobeniusPerron.FPdim_fgModuleCat]
  rfl

end HilbertSpaces

end FurtherTheory.UnitaryDim
