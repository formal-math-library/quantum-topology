import Canon.AlgebraicGeometry.Morphisms.GaloisCovering
import Canon.AlgebraicGeometry.Morphisms.GaloisCovering.Sanity
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

open AlgebraicGeometry

namespace NT.Witnesses.AlgebraicGeometry.Morphisms.GaloisCovering

/-- `ℂ` is an algebraic closure of `ℝ`. -/
instance isAlgClosure_real_complex : IsAlgClosure ℝ ℂ :=
  ⟨Complex.isAlgClosed, inferInstance⟩

/-- `ℂ / ℝ` is Galois: `ℂ` is an algebraic closure of `ℝ`, which has characteristic zero. -/
instance isGalois_real_complex : IsGalois ℝ ℂ := ⟨⟩

/-- The group is not trivial: `Gal(ℂ/ℝ)` has order two. -/
theorem card_gal_complex : Nat.card Gal(ℂ/ℝ) = 2 := by
  rw [IsGalois.card_aut_eq_finrank, Complex.finrank_real_complex]

/-- `ℂ` is a Galois `ℝ`-algebra with group `Gal(ℂ/ℝ) = {id, conj}`: `ℝ → ℂ` is faithfully flat
and `ℂ ⊗_ℝ ℂ ≃ ℂ × ℂ`, `a ⊗ b ↦ (a · b, a · b̄)`. -/
theorem isGaloisAlgebra_complex : IsGaloisAlgebra Gal(ℂ/ℝ) ℝ ℂ :=
  (IsGalois.iff_isGaloisAlgebra ℝ ℂ).1 inferInstance

/-- `Spec ℂ → Spec ℝ`, with `Gal(ℂ/ℝ)` acting by `Spec σ`, is a Galois covering with group of
order two. -/
theorem isGaloisCovering_spec_complex :
    IsGaloisCovering (Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ)))
      (specRightAction ℝ ℂ Gal(ℂ/ℝ)) :=
  isGaloisCovering_spec ℝ ℂ

end NT.Witnesses.AlgebraicGeometry.Morphisms.GaloisCovering
