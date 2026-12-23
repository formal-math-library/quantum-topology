import Canon.NumberTheory.ModularForms.Lattice

open UpperHalfPlane

namespace NT.Witnesses.NumberTheory.ModularForms.Lattice

/-- `(i, 1)` is an oriented basis of the Gaussian lattice `ℤ i + ℤ`: the lattice `Λ_τ` of
Zagier §1.1 (p. 4) at `τ = i`. -/
theorem gaussian :
    (periodPair UpperHalfPlane.I).IsOrientedBasis (Submodule.span ℤ {Complex.I, 1}) := by
  refine ⟨?_, ?_⟩
  · show Submodule.span ℤ {((UpperHalfPlane.I : ℍ) : ℂ), 1} = _
    rw [UpperHalfPlane.coe_I]
  · show 0 < (((UpperHalfPlane.I : ℍ) : ℂ) / 1).im
    rw [UpperHalfPlane.coe_I, div_one, Complex.I_im]
    exact one_pos

end NT.Witnesses.NumberTheory.ModularForms.Lattice

